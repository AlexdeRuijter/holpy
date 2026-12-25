"""The proof compiler: statements to proof terms."""

from __future__ import annotations

import ast
import re
import warnings
import copy
import difflib
from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.type import BoolType, RealType
from holpy.kernel.term import Eq, Implies, Not, Or, SVar, Term, Var
from holpy.kernel.thm import Thm
from holpy.logic import logic, matcher
from holpy.logic.conv import rewr_conv, top_conv, try_conv
from holpy.pyproof.normal import normal_pt
from holpy.pyproof import defeq
from holpy.pyproof.classes import closure_lemmas, find_method, mro, pattern
from holpy.pyproof.discharge import DEPTH, _Discharge, _ground
from holpy.pyproof.errors import Gap, PyProofError, PyProofWarning
from holpy.pyproof.bindings import _Bindings
from holpy.pyproof.imports import parse_import
from holpy.pyproof.library import LibraryName
from holpy.pyproof.locals import LocalValue
from holpy.pyproof.rules import as_rule, beta, beta_pt
from holpy.pyproof.matching import _Matching
from holpy.pyproof.rewriting import _Rewriting, congruence
from holpy.pyproof.scoping import _Scoping, split_facts
from holpy.pyproof import session
from holpy.pyproof import eventually
from holpy.pyproof.registries import INTROS, RESOLVERS, TRANS, _REL
from holpy.pyproof.syntax import ORACLES
from holpy.pyproof.terms import _DUNDER, _Terms

#: Resolvers that take hint terms (``by(nlinarith, x - y)``).
HINTED = ("nlinarith", "arith", "auto")


_SPELL = {"==": "=", "<": "<", "<=": "<="}


def transitivity_candidate(shape: Term) -> str | None:
    """A library theorem that states ``shape`` (``a R b ⟶ b S c ⟶ a T c``) up to the names
    of its variables, if there is one."""
    for name, th in theory.thy.get_data("theorems").items():
        try:
            rule = as_rule(ProofTerm.theorem(name), curry=True)
            if len(rule.pats) != 2:
                continue
            inst = matcher.first_order_match(rule.concl, shape.strip_implies()[1])
            for p, q in zip(rule.pats, shape.strip_implies()[0]):
                inst = matcher.first_order_match(p, q, inst)
        except Exception:
            continue
        return name
    return None


class _Compiler(_Terms, _Discharge, _Rewriting, _Matching, _Bindings, _Scoping):
    def __init__(self, tree: ast.FunctionDef, filename: str, keep_going: bool,
                 namespace: dict[str, Any] | None = None):
        self.namespace = namespace  # where sort names in annotations are looked up
        for n, obj in (namespace or {}).items():
            if isinstance(obj, LibraryName) and obj.name != n:
                raise PyProofError(f"{filename}: `{obj.name}` is imported as `{n}`, but a proof "
                                   "is read by the names of the logic: import it under its own "
                                   "name")
        self.name = tree.name
        self.tree = tree
        self.filename = filename
        self.keep_going = keep_going
        self.vars: dict[str, Var] = {}
        self.locals: dict[str, LocalValue] = {}  # names bound to values (gap = x - y)
        self.tyvars: set[str] = set()  # names used as type variables in annotations
        self.names: dict[str, ProofTerm] = {}  # named facts in scope
        self.out_of_scope: dict[str, int] = {}  # name bound in a block that has ended -> its line
        self.weak: dict[str, ProofTerm] = {}  # names kept from a finished block (scoping)
        self.lost: dict[str, str] = {}  # names a finished block could not keep -> why
        self.under_binders: bool | None = None  # see binders_last
        self.binders_left = False
        self.splitting = False  # a step is retried with the parts of the conjunctions
        self.given_names: dict[str, int] = {}  # given(h=...) name -> index in givens
        self.steps = 0
        self.gaps: list[Gap] = []
        self.warnings: list[tuple[int, str]] = []  # (line, message): accepted, but likely a slip
        self.oracles: set[str] = set()
        self.scope_facts: list[ProofTerm] = []  # facts visible to the current step
        self.param_sorts: dict[str, tuple[Any, list[ast.expr]]] = {}  # arg -> (sort, shape)
        self.sorts_by_var: dict[str, Any] = {}  # variable -> SortInst
        self.theory_name: str | None = None  # set by compile_source
        self.ctx_types: dict[str, Any] = {}
        self.local_lemmas: dict[str, ProofTerm] = {}  # cited theorems of the module
        self.cited: dict[str, Any] = {}  # name -> CompiledTheorem
        self.expanding: set[str] = set()  # declared functions being expanded
        self.carriers: set[Any] = set()  # carrier types of the structure being read
        self.operators: dict[str, Any] = {}  # dunder -> (a, b) -> term, inside a structure
        self.struct_defs: dict[str, Any] = {}  # class-level definitions: name -> reader
        self.struct_name = ""
        self.derive_facts: Any = None  # hook: facts derived from the givens
        self.aliases: dict[str, str] = {}  # python name of an axiom/theorem -> kernel name
        self.uses: list[str] = []  # facts/lemmas the premise search used
        self.auto_steps: list[tuple[int, str]] = []  # (line, solver) of each by(auto) step
        self.oracle_steps: list[tuple[int, str]] = []  # (line, oracle) of each oracle step
        self.resolver_steps: list[tuple[int, str, ProofTerm]] = []  # (line, by(head), proof)
        self.block_names: dict[str, ProofTerm] = {}  # names a block introduced
        self.ih_ctx: dict[str, Any] | None = None  # inside an inductive match case
        self.match_index = -1  # position of the statement being run in its block
        self.theorem_goal: Term | None = None
        self.pre_givens: list[Term] = []  # invariants of sort-typed parameters

    def statement(self) -> tuple[list[Term], Term, list[ast.stmt]]:
        """Leading ``given(...)``* then exactly one ``show(...)``; return the rest."""
        body = list(self.tree.body)
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
            body = body[1:]  # docstring
        givens: list[Term] = []
        givens.extend(self.pre_givens)  # invariants of sort-typed parameters come first

        def in_scope() -> None:  # facts visible while reading the next term
            self.scope_facts = [ProofTerm.assume(g) for g in givens]

        for name, prop in self.signature_hypotheses():  # `*, h: P` in the signature
            in_scope()
            self.given_names[name] = len(givens)
            givens.append(self.no_open_empty(self.term(prop), prop))
        i = 0
        while i < len(body) and (self._is(body[i], "given") or self.is_given(body[i])
                                 or self.is_local_def(body[i])):
            in_scope()
            if self.is_local_def(body[i]):  # a local name the statement may use
                self.define_local(body[i])
                i += 1
                continue
            call = self._call(body[i])
            if call is None:  # `h = given(P)`, `h1, h2 = given(P, Q)`
                call = self.name_givens(body[i], len(givens))
            for a in call.args:
                givens.append(self.no_open_empty(self.term(a), a))
                in_scope()
            for kw in call.keywords:
                if kw.arg is None:
                    raise PyProofError(f"{self.loc(call)}: given(**...) is not supported")
                self.given_names[kw.arg] = len(givens)
                givens.append(self.no_open_empty(self.term(kw.value), kw.value))
                in_scope()
            i += 1
        returns = self.tree.returns
        if returns is not None:  # the conclusion is the signature's `-> P`
            if i < len(body) and self._is(body[i], "show"):
                raise PyProofError(f"{self.loc(body[i])}: the conclusion is stated twice: by "
                                   f"`-> {ast.unparse(returns)}` in the signature and by "
                                   "show(...); keep one")
            in_scope()
            goal = self.no_open_empty(self.term(returns), returns)
            self.show_node = returns
            rest = body[i:]
        else:
            if i >= len(body) or not self._is(body[i], "show"):
                raise PyProofError(f"{self.loc(body[i] if i < len(body) else self.tree)}: "
                                   "expected `given(...)` statements followed by one "
                                   "`show(...)` at the start of the theorem (or the conclusion "
                                   "as `-> P` in the signature)")
            call = self._call(body[i])
            assert call is not None
            if len(call.args) != 1:
                raise PyProofError(f"{self.loc(call)}: show(...) takes one claim")
            in_scope()
            goal = self.no_open_empty(self.term(call.args[0]), call.args[0])
            self.show_node = call.args[0]
            rest = body[i + 1:]
        self.hyp_terms = {n: givens[k] for n, k in self.given_names.items()}
        self.param_vars = [self.vars[a.arg] for a in self.tree.args.args]
        for st in rest:
            if self._is(st, "given") or self._is(st, "show") or self.is_given(st):
                raise PyProofError(f"{self.loc(st)}: given/show are only allowed at the start "
                                   "of the theorem")
        return givens, goal, rest

    @staticmethod
    def _call(st: ast.stmt) -> ast.Call | None:
        if (isinstance(st, ast.Expr) and isinstance(st.value, ast.Call)
                and isinstance(st.value.func, ast.Name)):
            return st.value
        return None

    def _is(self, st: ast.stmt, fname: str) -> bool:
        call = self._call(st)
        return call is not None and call.func.id == fname  # type: ignore[union-attr]

    @staticmethod
    def is_given(st: ast.stmt) -> bool:
        """``h = given(P)``: hypotheses named by assignment."""
        return (isinstance(st, ast.Assign) and isinstance(st.value, ast.Call)
                and isinstance(st.value.func, ast.Name) and st.value.func.id == "given")

    def name_givens(self, st: ast.stmt, first: int) -> ast.Call:
        """Name the hypotheses of ``h1, h2 = given(P, Q)`` (the first has index ``first``)."""
        assert isinstance(st, ast.Assign) and isinstance(st.value, ast.Call)
        call, target = st.value, st.targets[0]
        targets = target.elts if isinstance(target, ast.Tuple) else [target]
        names = [t.id for t in targets if isinstance(t, ast.Name)]
        if (len(st.targets) != 1 or len(names) != len(targets) or call.keywords
                or len(names) != len(call.args)):
            raise PyProofError(f"{self.loc(st)}: `{ast.unparse(st)}`: write one name per "
                               "hypothesis, `h = given(P)` or `h1, h2 = given(P, Q)`; this has "
                               f"{len(targets)} name(s) for {len(call.args)} hypothes"
                               f"{'is' if len(call.args) == 1 else 'es'}"
                               + (" and names some with `name=` as well" if call.keywords else ""))
        for k, n in enumerate(names):
            if n in self.given_names:
                raise PyProofError(f"{self.loc(st)}: two hypotheses are named `{n}`")
            if n != "_":
                self.given_names[n] = first + k
        return call

    @staticmethod
    def _is_ellipsis(rest: list[ast.stmt]) -> bool:
        return (len(rest) == 1 and isinstance(rest[0], ast.Expr)
                and isinstance(rest[0].value, ast.Constant) and rest[0].value.value is ...)

    def has_no_proof(self, rest: list[ast.stmt]) -> bool:
        """Whether the body is ``...`` or one ``by(axiom)`` step."""
        return self._is_ellipsis(rest) or (len(rest) == 1 and self.is_axiom_step(rest[0]))

    def run(self, givens: list[Term], goal: Term, rest: list[ast.stmt]) -> ProofTerm:
        if self._is_ellipsis(rest):
            # a statement without proof: fully elaborated, one gap of kind "unproved"
            prop = Implies(*givens, goal)
            self.gaps.append(Gap(rest[0].lineno, prop, "statement without proof",
                                 kind="unproved"))
            return ProofTerm.sorry(Thm(prop))
        if len(rest) == 1 and self.is_axiom_step(rest[0]):  # the whole statement is an axiom
            claim = self.no_open_empty(self.term(rest[0].test), rest[0])
            if claim != goal:
                raise PyProofError(f"{self.loc(rest[0])}: the claim of by(axiom) must be the "
                                   f"statement shown: {goal}, not {claim}")
            prop = Implies(*givens, goal)
            self.gaps.append(Gap(rest[0].lineno, prop, "axiom", kind="axiom"))
            return ProofTerm.sorry(Thm(prop))
        facts = [ProofTerm.assume(g) for g in givens]
        if self.derive_facts is not None:  # e.g. the ancestors of a structure hypothesis
            facts = facts + self.derive_facts(facts)
        self.names = {n: facts[k] for n, k in self.given_names.items()}
        self.theorem_goal = goal
        if rest and self._is(rest[0], "decreasing"):
            concl, scope = self.run_measure(rest[0], rest[1:], facts, givens, goal)
        else:
            concl, scope = self.block(rest, facts, assumed=list(givens), goal=goal)
        if concl is not None and concl.prop != goal:  # the proved statement may be an intro away
            closed, tried = self.intro(goal, scope)
        else:
            closed, tried = None, []
        if closed is not None:
            concl = closed
        if (concl is not None and concl.prop != goal and concl.prop.is_equals()
                and goal.is_equals() and concl.prop.arg1 == goal.arg
                and concl.prop.arg == goal.arg1):
            concl = concl.symmetric()  # proved `a = b` where `b = a` is claimed
        if concl is None or concl.prop != goal:
            got = "nothing" if concl is None else str(concl.prop)
            last = rest[-1] if rest else self.tree
            src = ast.unparse(self.show_node) if getattr(self, "show_node", None) else str(goal)
            raise PyProofError(f"{self.loc(last)}: the proof of {self.name} ends without "
                               f"showing its claim\n    claimed: {goal}"
                               + (f"   (`{src}`)" if src != str(goal) else "") + "\n"
                               f"    shown:   {got}\n  end the proof with a step or `return` "
                               "that states the claim" + self.intro_note(tried)
                               + (self.order_hint(goal, [concl]) if concl is not None else ""))
        pt = concl
        for g in reversed(givens):
            pt = pt.implies_intr(g)
        if pt.hyps:
            raise PyProofError(
                f"{self.loc(self.tree)}: theorem {self.name!r} depends on hypotheses that "
                f"are not given(...): {', '.join(map(str, pt.hyps))}")
        return pt

    def block(self, body: list[ast.stmt], facts: list[ProofTerm], assumed: list[Term],
              goal: Term | None = None) -> tuple[ProofTerm | None, list[ProofTerm]]:
        """Run statements; return the last established fact and the facts in scope."""
        facts = list(facts)
        last: ProofTerm | None = None
        outer_names = dict(self.names)  # names introduced in this block stay inside it
        outer_locals = dict(self.locals)
        outer_weak = dict(self.weak)
        for idx, st in enumerate(body):
            if isinstance(st, ast.For) and not st.orelse:
                xs, bounds = self.fix_many(st.target, st.iter)
                for x in xs:
                    if any(h.occurs_var(x) for f in facts for h in f.hyps):
                        raise PyProofError(f"{self.loc(st)}: variable {x.name!r} is already "
                                           "free in a hypothesis in scope; pick a fresh name")
                saved = {x.name: self.vars.get(x.name) for x in xs}
                self.forget_weak(*saved)
                self.vars.update({x.name: x for x in xs})
                try:
                    base = facts + [ProofTerm.assume(b) for b in bounds]
                    inner, inner_facts = self.block(st.body, base, assumed + bounds)
                    inner_names = self.block_names
                finally:
                    for name, old in saved.items():
                        if old is None:
                            del self.vars[name]
                        else:
                            self.vars[name] = old
                if inner is None:
                    raise PyProofError(f"{self.loc(st)}: `for` block establishes nothing; end "
                                       "it with an assert")
                # every claim of the body is exported, generalised; names are kept
                renamed: dict[int, list[str]] = {}  # two names may stand for one fact
                for n, pt in inner_names.items():
                    renamed.setdefault(id(pt), []).append(n)

                def generalise(g: ProofTerm, bounds: list[Term] = bounds, xs: list[Var] = xs
                               ) -> ProofTerm:
                    for b in reversed(bounds):
                        g = g.implies_intr(b)
                    for x in reversed(xs):
                        g = g.forall_intr(x)
                    return g
                direct = {id(g0) for g0 in inner_facts[len(base):]}
                for n, pt in inner_names.items():
                    if id(pt) not in direct:  # kept from a block inside this one
                        self.keep(n, generalise(pt))
                for g0 in inner_facts[len(base):]:
                    g = generalise(g0)
                    facts.append(g)
                    last = g
                    for n in renamed.get(id(g0), []):
                        self.names[n] = g
            elif isinstance(st, ast.If) and st.orelse:
                handed = self.tail_name([st])
                last = self.cases(st, facts, assumed, goal if idx == len(body) - 1 else None)
                facts.append(last)
                if handed is not None and self.hands_back(st, handed):
                    self.names[handed] = last  # both branches end by binding this name
            elif self.is_unpacking(st):
                self.scope_facts = facts
                facts += self.unpack(st, facts)
                last = facts[-1]
            elif self.is_local_def(st):
                self.define_local(st)
                if idx == len(body) - 1:
                    raise PyProofError(f"{self.loc(st)}: the block ends by naming a value, which "
                                       "proves nothing; end it with a step")
            elif isinstance(st, ast.Assign) and self.not_a_step(st) is not None:
                raise PyProofError(self.not_a_step(st))
            elif (isinstance(st, ast.Assign) and self.is_chain_call(st.value)
                  and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)):
                self.scope_facts = facts
                last = self.stated_fact(st, st.value, facts)
                if st.targets[0].id != "_":
                    self.names[st.targets[0].id] = last
                facts.append(last)
            elif (isinstance(st, ast.Assign) and self.is_self_call(st.value)
                  and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)):
                last = self.self_fact(st.value, facts)
                self.names[st.targets[0].id] = last
                facts.append(last)
            elif (isinstance(st, ast.Assign) and len(st.targets) == 1
                  and self.needs_statement(st) is not None):
                raise PyProofError(self.needs_statement(st))
            elif (isinstance(st, ast.Assign) and self.is_instance_call(st.value)
                  and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)):
                last = self.infer(st, st.value, facts)
                self.names[st.targets[0].id] = last
                facts.append(last)
            elif isinstance(st, ast.Assign):
                last = self.choose(st, body[idx + 1:], facts, assumed, goal)
                facts.append(last)
                break  # the rest of the block was the proof under the chosen witness
            elif isinstance(st, ast.If) and not st.orelse:
                P = self.term(st.test)
                inner, _ = self.block(st.body, facts + [ProofTerm.assume(P)], assumed + [P])
                if inner is None:
                    raise PyProofError(f"{self.loc(st)}: `if {ast.unparse(st.test)}:` block "
                                       "establishes nothing; end it with an assert")
                last = inner.implies_intr(P)
                facts.append(last)
                for n, pt in self.block_names.items():
                    self.keep(n, pt.implies_intr(P))
                handed = self.tail_name(st.body)
                if handed is not None and self.hands_back(st, handed):
                    self.names[handed] = last  # outside the block the name is `P ⟶ fact`
            elif isinstance(st, ast.Match):
                if idx != len(body) - 1:
                    raise PyProofError(f"{self.loc(st)}: match must be the last statement of "
                                       "its block (its cases prove the claim of the block)")
                self.match_index = idx
                last = self.match_cases(st, facts, assumed, goal, None)
                facts.append(last)
            elif isinstance(st, ast.Assert):
                self.scope_facts = facts
                last = self.step(st, facts, assumed)
                facts.append(last)
            elif isinstance(st, ast.AnnAssign):  # k: P = reason
                self.scope_facts = facts
                last = self.binding(st, facts, assumed)
                facts.append(last)
            elif isinstance(st, ast.Return):
                if idx != len(body) - 1:
                    raise PyProofError(f"{self.loc(body[idx + 1])}: nothing can follow "
                                       "`return`: it ends the proof of the statement shown")
                self.scope_facts = facts
                last = self.returned(st, goal, facts, assumed)
                facts.append(last)
            else:
                raise PyProofError(f"{self.loc(st)}: unsupported statement "
                                   f"`{ast.unparse(st).splitlines()[0]}`")
        self.block_names = {n: pt for n, pt in self.names.items()
                            if outer_names.get(n) is not pt}
        for n in self.block_names:
            if n not in outer_names and not n.startswith("_") and body:
                self.out_of_scope[n] = body[0].lineno
        self.names = outer_names
        self.locals = outer_locals
        self.weak = outer_weak
        return last, facts

    def branch(self, st: ast.stmt, hyp: Term, body: list[ast.stmt], facts: list[ProofTerm],
               assumed: list[Term], goal: Term | None = None) -> ProofTerm:
        inner, _ = self.block(body, facts + [ProofTerm.assume(hyp)], assumed + [hyp],
                              goal=goal)
        if inner is None:
            raise PyProofError(f"{self.loc(st)}: the branch under {hyp} establishes nothing; "
                               "end it with an assert")
        return inner

    @staticmethod
    def is_ellipsis(body: list[ast.stmt]) -> bool:
        return (len(body) == 1 and isinstance(body[0], ast.Expr)
                and isinstance(body[0].value, ast.Constant) and body[0].value.value is ...)

    def branches(self, st: ast.If, one: tuple[Term, list[ast.stmt], ast.stmt],
                 two: tuple[Term, list[ast.stmt], ast.stmt], facts: list[ProofTerm],
                 assumed: list[Term], goal: Term | None = None
                 ) -> tuple[ProofTerm, ProofTerm]:
        """Both branches of a case split. A branch whose body is ``...`` is unproved: it
        owes the claim the other branch ends with, recorded as a gap."""
        open_ = [self.is_ellipsis(b[1]) for b in (one, two)]
        if all(open_):
            raise PyProofError(f"{self.loc(st)}: both branches are `...`, so nothing says "
                               "what they prove; prove one of them, or leave the whole "
                               "proof as `...`")
        done: list[ProofTerm | None] = []
        names: list[dict[str, ProofTerm]] = []
        for o, b in zip(open_, (one, two)):
            done.append(None if o else self.branch(b[2], b[0], b[1], facts, assumed, goal))
            names.append({} if o else self.block_names)
        self.branch_names = names
        claim = next(d for d in done if d is not None).prop
        for k, b in enumerate((one, two)):
            if done[k] is None:
                hyp, body = b[0], b[1]
                self.gaps.append(Gap(body[0].lineno, Implies(hyp, claim),
                                     "branch without proof", kind="unproved"))
                done[k] = ProofTerm.sorry(Thm(claim, tuple(dict.fromkeys(assumed + [hyp]))))
        return done[0], done[1]  # type: ignore[return-value]

    def cases(self, st: ast.If, facts: list[ProofTerm], assumed: list[Term],
              goal: Term | None = None) -> ProofTerm:
        """``if A: .. else: ..`` (excluded middle on A) or ``if A: .. elif B: ..`` (needs
        the fact ``A | B``). Every branch must end with the same claim."""
        P = self.term(st.test)
        if self.needs_disjunction(st):
            other = st.orelse[0]
            Q = self.term(other.test)
            disj = Or(P, Q)
            fact = next((f for f in facts if f.prop == disj), None)
            if fact is None:
                scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
                raise PyProofError(f"{self.loc(st)}: `if/elif` needs the fact {disj} in scope"
                                   f"\n  facts in scope:\n{scope}")
            b1, b2 = self.branches(st, (P, st.body, st), (Q, other.body, other),
                                   facts, assumed, goal)
            thm, hyps = "disjE", (fact, P, Q)
        else:
            Q = Not(P)
            b1, b2 = self.branches(st, (P, st.body, st), (Q, st.orelse, st.orelse[0]),
                                   facts, assumed, goal)
            thm, hyps = "classical_cases", (None, P, Q)
        if b1.prop != b2.prop:
            raise PyProofError(f"{self.loc(st)}: the branches end with different claims: "
                               f"{b1.prop} and {b2.prop}")

        def join(p1: ProofTerm, p2: ProofTerm) -> ProofTerm:
            imps = (p1.implies_intr(hyps[1]), p2.implies_intr(hyps[2]))
            return logic.apply_theorem(thm, *(imps if hyps[0] is None else (hyps[0], *imps)))
        if goal is None:  # names bound in a branch: under its condition, or joined
            in1, in2 = self.branch_names
            for n in dict.fromkeys([*in1, *in2]):
                if n not in in2:
                    self.keep(n, in1[n].implies_intr(P))
                elif n not in in1:
                    self.keep(n, in2[n].implies_intr(Q))
                elif in1[n].prop == in2[n].prop:
                    self.keep(n, join(in1[n], in2[n]))
                else:
                    self.lost[n] = (f"the branches of the `if` on line {st.lineno} bind it to "
                                    f"different statements, {in1[n].prop} and {in2[n].prop}")
        return join(b1, b2)

    @staticmethod
    def is_elif(st: ast.If) -> bool:
        """``elif B:``, as opposed to ``else:`` holding a nested ``if B:``. Python's AST
        has the same shape for both; an ``elif`` starts in the column of its ``if``."""
        return (len(st.orelse) == 1 and isinstance(st.orelse[0], ast.If)
                and st.orelse[0].col_offset == st.col_offset)

    def needs_disjunction(self, st: ast.If) -> bool:
        """``if A: .. elif B: ..`` without ``else``: the cases of a fact ``A | B``. With an
        ``else`` a chain of any length is the nested ``if A: .. else: if B: .. else: ..``."""
        if not self.is_elif(st):
            return False
        end, n = st.orelse[0], 2
        while self.is_elif(end):
            end, n = end.orelse[0], n + 1
        if end.orelse:
            return False
        if n > 2:
            raise PyProofError(f"{self.loc(end)}: an `if/elif` with {n} branches ends with "
                               "`else:`, which takes what is left; only `if A: .. elif B: ..` "
                               "goes without, for a fact `A | B`")
        return True

    def is_instance_call(self, e: ast.expr) -> bool:
        """``other(u, v)`` or ``L.name(u, v)``: an instance of a theorem, not ``choose``."""
        return (isinstance(e, ast.Call) and not self.is_inv(e)
                and not (isinstance(e.func, ast.Name)
                         and (e.func.id in ("choose", self.name) or e.func.id in self.vars)))

    def instance_fact(self, st: ast.stmt, call: ast.Call, facts: list[ProofTerm],
                      where: str | None = None) -> ProofTerm:
        """``pm = other(u, v)``: the theorem at these arguments, a named fact. Its premises
        are discharged from the facts in scope, as for a self-call (without the induction
        check)."""
        where = where or f"{self.loc(st)}: `{ast.unparse(st)}`"
        call, given = self.hyp_kwargs(st, call, facts, where)
        _, pt = self.reason_pt(st, call, where)
        shown = pt.prop
        expected = self.hyp_expected(call)
        while pt.prop.is_implies():
            prem = pt.prop.arg1
            if prem.get_svars():
                raise PyProofError(f"{where}\n  the premise {prem} is not fixed by the "
                                   "arguments; give the missing ones (by keyword if needed)")
            got = self.given_or_found(call, prem, given, expected, facts, where)
            if got is None:
                raise PyProofError(f"{where}\n  the instance\n    {shown}\n  needs {prem}, "
                                   "which is not provable from the facts in scope")
            pt = pt.implies_elim(got)
        self.all_given_fit(call, given, expected, where)
        if pt.prop.get_svars():
            raise PyProofError(f"{where}\n  the instance {pt.prop} still has unknowns "
                               f"{', '.join(str(v) for v in pt.prop.get_svars())}; give "
                               "them as arguments")
        return pt

    def warn(self, st: ast.AST, message: str) -> None:
        """Record a warning on the line of ``st`` and issue it as a Python warning there:
        the proof is accepted, but something in it is likely a slip."""
        line = getattr(st, "lineno", 0)
        self.warnings.append((line, message))
        warnings.warn_explicit(message, PyProofWarning, self.filename, line)

    def warn_unused(self, st: ast.AST, lemma: str, cited: list[ProofTerm],
                    used: list[ProofTerm]) -> None:
        """Warn when facts cited for ``lemma`` are not among the premises it was applied to
        (``L.lemma(h, h2)`` where only ``h`` is a premise): they are ignored."""
        props = [beta(p.prop) for p in used]
        props += [c for p in list(props) if p.is_conj() for c in p.strip_conj()]
        extra = []
        for f in cited:
            p = beta(f.prop)
            parts = p.strip_conj() if p.is_conj() else [p]
            if all(q in props for q in parts):
                for q in parts:
                    props.remove(q)
            else:
                extra.append(str(f.prop))
        if extra:
            self.warn(st, f"{lemma} does not use {'this fact' if len(extra) == 1 else 'these facts'}"
                          f" given to it, so {'it is' if len(extra) == 1 else 'they are'} "
                          f"ignored: {'; '.join(extra)}")

    def named_facts_note(self) -> str:
        names = [n for n in self.names if not n.startswith("_")]
        return f"\n  named facts in scope: {', '.join(sorted(names)) or '(none)'}"

    def not_a_step(self, st: ast.Assign) -> str | None:
        """Why the assignment ``st`` is not a step, when that is clear from its form: a
        reason whose statement is left out (``k = auto``, ``k = by(...)``), unpacking, or
        ``choose`` of something that is not a named fact."""
        v, where = st.value, f"{self.loc(st)}: `{ast.unparse(st)}`"
        if self.is_given(st):
            return (f"{self.loc(st)}: given/show are only allowed at the start of the theorem; "
                    "to assume something inside a proof write `if P:`")
        is_choose = (isinstance(v, ast.Call) and isinstance(v.func, ast.Name)
                     and v.func.id == "choose")
        if is_choose and len(st.targets) == 1 and isinstance(st.targets[0], ast.Tuple):
            if len(st.targets[0].elts) != 2 or not all(isinstance(t, ast.Name)
                                                       for t in st.targets[0].elts):
                return (f"{where}\n  choose gives two things, the value and the fact about it: "
                        "`k, hk = choose(h)`; for a second value choose again, from hk")
        elif len(st.targets) != 1 or not isinstance(st.targets[0], ast.Name):
            return (f"{where}\n  a step binds one name; `a, b = h` takes a conjunction apart, "
                    "where `h` is a named fact or a lemma applied to facts, `L.lemma(h1)`"
                    + self.named_facts_note())
        k = ast.unparse(st.targets[0])
        reason = None
        if isinstance(v, ast.Name) and (v.id in RESOLVERS or v.id in ("auto", "sorry")):
            reason = v.id
        elif (isinstance(v, ast.Call) and isinstance(v.func, ast.Name)
              and v.func.id == "by"):
            reason = ast.unparse(v)
        if reason is not None:
            return (f"{where}\n  `{reason}` proves a statement, but none is written here; "
                    f"write it: `{k}: <statement> = {reason}`\n  (only a lemma applied to "
                    f"facts, `{k} = L.lemma(h)`, can leave the statement out)")
        if (is_choose and len(v.args) == 1 and isinstance(v.args[0], ast.Name)
                and v.args[0].id not in self.names):
            return (f"{where}\n  `{v.args[0].id}` is not a named fact; choose takes the "
                    f"name of an existential fact{self.named_facts_note()}")
        return None

    def choose(self, st: ast.Assign, rest: list[ast.stmt], facts: list[ProofTerm],
               assumed: list[Term], goal: Term | None = None) -> ProofTerm:
        """``k = choose(h)`` for a fact ``h: ∃x. B x``: the rest of the block is proved
        for a fresh ``k`` with ``B k`` as a fact, and must not mention ``k`` in its claim.
        ``k, hk = choose(h)`` also names the fact ``B k``. ``h`` is a named fact or anything
        that states its own fact, such as ``L.lemma(h1, h2)``."""
        v = st.value
        why = self.not_a_step(st)
        if why is not None or not (
                isinstance(v, ast.Call) and isinstance(v.func, ast.Name)
                and v.func.id == "choose" and len(v.args) == 1 and not v.keywords
                and self.states_fact(v.args[0])):
            raise PyProofError(why or (
                f"{self.loc(st)}: `{ast.unparse(st)}` is not a step\n  a step is "
                "`k: <statement> = reason`, `k = L.lemma(facts)`, or `k = choose(h)` for an "
                f"existential fact h{self.named_facts_note()}"))
        target = st.targets[0]
        names = [t.id for t in (target.elts if isinstance(target, ast.Tuple) else [target])
                 if isinstance(t, ast.Name)]
        h = self.stated_fact(st, v.args[0], facts)
        if not h.prop.is_exists() and eventually.is_ev(h.prop):
            h = eventually.unpack(h)  # "from some N on": ∃N. ∀n. N ≤ n ⟶ P n
        if not h.prop.is_exists():
            raise PyProofError(f"{self.loc(st)}: choose({ast.unparse(v.args[0])}): {h.prop} is not an "
                               "existential")
        k = self.variable(st, names[0], h.prop.arg.var_T)
        if any(t.occurs_var(k) for f in facts for t in f.hyps):
            raise PyProofError(f"{self.loc(st)}: {k.name!r} is already free in a hypothesis "
                               "in scope; pick a fresh name")
        Bk = h.prop.arg.subst_bound(k)
        saved = self.vars.get(k.name)
        self.forget_weak(k.name)
        self.vars[k.name] = k
        about_k = ProofTerm.assume(Bk)
        hidden = self.names.get(names[-1])
        if len(names) == 2 and names[1] != "_":
            self.names[names[1]] = about_k
        try:
            inner, _ = self.block(rest, facts + [about_k], assumed + [Bk], goal=goal)
        finally:
            if saved is None:
                del self.vars[k.name]
            else:
                self.vars[k.name] = saved
        if inner is None:
            raise PyProofError(f"{self.loc(st)}: nothing is established after choose(...)")
        if inner.prop.occurs_var(k):
            raise PyProofError(f"{self.loc(st)}: the claim {inner.prop} mentions the chosen "
                               f"{k.name!r}, which only exists inside the block")

        def outside(pt: ProofTerm) -> ProofTerm:
            return logic.apply_theorem("exE", h, pt.implies_intr(Bk).forall_intr(k))
        last = outside(inner)
        if len(names) == 2 and names[1] != "_":  # the fact about k ends with the block, like k
            del self.names[names[1]]
            if hidden is not None:
                self.names[names[1]] = hidden
        only = (f"it is about `{k.name}`, which `choose` on line {st.lineno} gives only for the "
                "rest of that block; state what follows from it without "
                f"`{k.name}`, or as `any(...)`")
        if goal is None:
            self.lost.update({n: only for n in names[1:]})
            for n, pt in self.block_names.items():
                if pt.prop.occurs_var(k):
                    self.lost[n] = only
                else:
                    self.keep(n, last if pt is inner else outside(pt) if Bk in pt.hyps else pt)
        return last

    def exists_intro(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                     witness: ast.expr, where: str, reasons: list[ast.expr]) -> ProofTerm:
        """``by(witness=t)``: ``∃x. B x`` from ``B t``, a fact in scope or an instance of one;
        ``by(reason, witness=t)`` proves ``B t`` by ``reason``."""
        if not claim.is_exists():
            raise PyProofError(f"{where}\n  witness=... needs an existential claim")
        T = claim.arg.var_T
        t = self.term_at(witness, T)
        if t.get_type() != T:
            raise PyProofError(f"{where}\n  the witness `{ast.unparse(witness)}` has type "
                               f"{t.get_type()}, the claim quantifies over {T}")
        body = claim.arg.subst_bound(t)
        if reasons:
            got = self.justify(st, beta(body), facts, reasons)
            return logic.apply_theorem("exI", beta_pt(got), concl=claim)
        for f in facts:  # the macro takes the instance beta-normal (a lambda witness has redexes)
            if beta(f.prop) == beta(body):
                return logic.apply_theorem("exI", beta_pt(f), concl=claim)
        got = self.discharge(body, facts, DEPTH, [])
        if got is not None:
            return logic.apply_theorem("exI", beta_pt(got), concl=claim)
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        raise PyProofError(f"{where}\n  witness {t}: the fact {body} is not in scope\n"
                           f"  facts in scope:\n{scope}")

    def step(self, st: ast.Assert, facts: list[ProofTerm], assumed: list[Term],
             claim: Term | None = None) -> ProofTerm:
        self.steps += 1
        self.step_line = st.lineno  # for premises the search proves on this step's behalf
        t = st.test
        if claim is not None:  # `return reason`: the statement is the block's goal
            pass
        elif isinstance(t, ast.Compare) and len(t.ops) > 1:  # a R1 b R2 c claims a R c
            claim = self.chain_claim(t)
        else:
            claim = self.no_open_empty(self.term(t), st)
        if self.is_axiom_step(st):
            raise PyProofError(f"{self.loc(st)}: an axiom is a whole statement, not a step of a "
                               "proof: use by(sorry) for a proof you owe, by(hol_light(...)) "
                               "for a statement another prover has proved; by(axiom) is only "
                               "the single step of a theorem that is given/show/assert")
        if self.is_sorry(st):  # a deliberate gap, in every mode
            self.gaps.append(Gap(st.lineno, claim, "by(sorry)", kind="sorry"))
            pt = ProofTerm.sorry(Thm(claim, tuple(dict.fromkeys(assumed))))
            self.label(st, pt)
            return pt
        reason = parse_import(st.msg)
        if reason is not None:  # taken from another prover: a gap of its own kind, never proved
            self.gaps.append(Gap(st.lineno, claim, f"by({reason.source}({reason.name!r}))",
                                 kind="import", info=reason.info()))
            pt = ProofTerm.sorry(Thm(claim, tuple(dict.fromkeys(assumed))))
            self.label(st, pt)
            return pt
        before = dict(self.names)
        try:
            if isinstance(st.msg, ast.Call):  # facts given to a lemma or solver: L.x(h), auto(h)
                st = ast.copy_location(ast.Assert(
                    test=t, msg=self.by_call(st, st.msg, facts, self.is_chain(t))), st)
            if self.is_chain(t):
                self.chain_assumed = assumed
                pt = self.chain(st, t)
            else:
                pt = self.justify(st, claim, facts)
            self.label(st, pt)
            return pt
        except Exception as err:
            if not isinstance(err, PyProofError):  # nothing from the kernel or a solver escapes
                err = PyProofError(f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`\n"
                                   f"  internal error: {type(err).__name__}: {err}")
            if not self.keep_going:
                raise err
            self.gaps.append(Gap(st.lineno, claim, str(err)))
            hyps = tuple(dict.fromkeys(assumed))
            return ProofTerm.sorry(Thm(claim, hyps))
        finally:
            self.drop_hidden(before)

    @staticmethod
    def is_axiom_step(st: ast.stmt) -> bool:
        m = getattr(st, "msg", None)
        return (isinstance(st, ast.Assert) and isinstance(m, ast.Call)
                and isinstance(m.func, ast.Name) and m.func.id == "by"
                and len(m.args) == 1 and isinstance(m.args[0], ast.Name)
                and m.args[0].id == "axiom")

    @staticmethod
    def is_sorry(st: ast.Assert) -> bool:
        m = st.msg
        return (isinstance(m, ast.Call) and isinstance(m.func, ast.Name) and m.func.id == "by"
                and len(m.args) == 1 and isinstance(m.args[0], ast.Name)
                and m.args[0].id == "sorry")

    def label(self, st: ast.Assert, pt: ProofTerm) -> None:
        """Register ``by(..., name="h")`` so later steps can cite the fact as ``h``."""
        msg = st.msg
        if isinstance(msg, ast.Call):
            for kw in msg.keywords:
                if kw.arg == "name" and isinstance(kw.value, ast.Constant):
                    self.names[str(kw.value.value)] = pt

    def instantiate(self, f: ProofTerm, claim: Term, facts: list[ProofTerm]
                    ) -> ProofTerm | None:
        """Instantiate the ∀ fact ``f`` (any number of ``∀``, any number of conditions) to
        get ``claim``: the bound variables are matched against the claim's conclusion, and
        each condition ``B t`` must itself be a fact."""
        if not f.prop.is_forall():
            return None
        body, svs = f.prop, []
        while body.is_forall():
            svs.append(SVar(body.arg.var_name, body.arg.var_T))
            body = body.arg.subst_bound(svs[-1])
        _, concl = body.strip_implies()
        try:
            inst = matcher.first_order_match(concl, claim)
        except matcher.MatchException:
            return None
        if any(v.name not in inst for v in svs):
            return None
        pt = f
        for v in svs:
            pt = pt.forall_elim(inst[v.name])
        while pt.prop.is_implies():
            g = next((g for g in facts if g.prop == pt.prop.arg1), None)
            if g is None:
                return None
            pt = pt.implies_elim(g)
        return pt if pt.prop == claim else None

    def lemma_name(self, e: ast.expr) -> str | None:
        """Lemma named by ``L.x``, ``lemmas.x`` or a bare name that is no variable."""
        if isinstance(e, ast.Attribute) and isinstance(e.value, ast.Name):
            joined = f"{e.value.id}_{e.attr}"  # `MaxPlus.twice` is the theorem MaxPlus_twice
            if e.value.id not in ("L", "lemmas") and (
                    joined in self.aliases or theory.thy.has_theorem(joined)):
                return joined
            return e.attr
        if isinstance(e, ast.Name) and e.id not in self.vars and e.id not in self.locals:
            return e.id
        return None

    def theorem_pt(self, name: str) -> ProofTerm:
        """A library theorem, or a cited theorem of this module (generalised over its
        parameters)."""
        pt = self.local_lemmas.get(name) or normal_pt(ProofTerm.theorem(name))
        if session.ACTIVE is not None and name in session.ACTIVE.extra.get("suc_equations", ()):
            # a recursive definition's equation is stored in the library's form
            # (`f (Suc m) = ...`); proofs write `m + 1`, so cite it in that form
            conv = top_conv(try_conv(rewr_conv("add_1_right", sym=True)))
            pt = pt.on_prop(conv)
        return pt

    def cite(self, st: ast.stmt, name: str, lazy: Any, where: str) -> None:
        """Make the module theorem ``name`` (a ``@theorem`` object) usable as a lemma."""
        if name in self.cited:
            return
        if lazy.theory_name not in (None, self.theory_name, session.ACTIVE and session.ACTIVE.base):
            raise PyProofError(f"{where}\n  {name} is stated in theory {lazy.theory_name!r}, "
                               f"this proof is in {self.theory_name!r}")
        try:
            ct = lazy.compile(keep_going=self.keep_going)
        except PyProofError as err:
            raise PyProofError(f"{where}\n  the cited theorem {name} does not compile:\n"
                               f"  {err}") from None
        finally:  # compiling it reset the parsing context
            session.use_context(self.theory_name, self.ctx_types)
        self.cited[name] = ct
        if session.ACTIVE is not None:  # registered in the theory: cited by name, like a library theorem
            return
        pt = ct.pt
        for v in reversed(ct.params):
            pt = pt.forall_intr(v)
        self.local_lemmas[name] = pt

    def lemma(self, st: ast.stmt, e: ast.expr, where: str) -> str:
        name = self.lemma_name(e)
        if name == self.name and not (isinstance(e, ast.Attribute)
                                      and isinstance(e.value, ast.Name) and e.value.id == "L"):
            raise PyProofError(f"{self.loc(st)}: a theorem cannot cite itself by name; the "
                               "induction hypothesis is a self-call on a variable bound by a "
                               f"`match` pattern: `ih = {self.name}(...)`")
        if name in self.aliases:  # a member of the structure being read: its kernel name
            kname = self.aliases[name]
            res = session.ACTIVE.by_name.get(kname) if session.ACTIVE is not None else None
            if hasattr(res, "conditional") and kname not in self.cited:
                self.cited[kname] = res  # a conditional member makes this theorem conditional
            return kname
        if name in self.local_lemmas or name in self.cited:
            return name
        if name is not None and self.namespace is not None:
            obj = self.namespace.get(name)
            from holpy.pyproof.api import LazyTheorem  # circular at import time
            if isinstance(obj, LazyTheorem):
                if session.IN_PLACE and theory.thy.has_theorem(name):
                    return name  # a re-proof cites the stored theorem, which comes before it
                self.cite(st, name, obj, where)
                return name
        if name is None:
            raise PyProofError(f"{self.loc(st)}: expected a lemma name in by(...), "
                               f"got `{ast.unparse(e)}`")
        if name in ORACLES and name not in RESOLVERS:
            raise PyProofError(f"{self.loc(st)}: oracle {name!r} has no resolver registered "
                               "(import holpy.pyproof to register by(z3))")
        try:
            theory.get_theorem(name)
            mine = session.ACTIVE is not None and (
                name in session.ACTIVE.by_name
                or (re.sub(r"_def(_\d+)?$", "", name) in session.ACTIVE.by_name
                     and re.search(r"_def(_\d+)?$", name) is not None))
            if isinstance(e, ast.Name) and not mine:
                raise PyProofError(
                    f"{where}\n  `{name}` is a theorem of the library: cite library facts as "
                    f"`L.{name}`; bare names are for theorems and structure members of this "
                    "module")
        except PyProofError:
            raise
        except Exception:
            raise PyProofError(f"{where}\n  {self.unknown_reason(name, isinstance(e, ast.Attribute))}") from None
        res = session.ACTIVE.by_name.get(name) if session.ACTIVE is not None else None
        if hasattr(res, "conditional") and name not in self.cited:
            self.cited[name] = res  # a member of this module (a structure's or an
            # instance's theorem): conditional if it is, so this theorem is too
        return name

    def ended(self, name: str) -> str:
        """Why a name that a finished block bound cannot be used, or an empty string."""
        if name in self.lost:
            return self.lost[name]
        if name in self.out_of_scope:
            return (f"it was bound in the block that starts at line {self.out_of_scope[name]}, "
                    "which has ended")
        return ""

    def unknown_reason(self, name: str, library: bool = False) -> str:
        """Why ``name`` names nothing that can be cited, and what it may have meant
        (``library``: it was written ``L.name``)."""
        if name == "_":
            return ("`_` marks a step that is not cited later, so it cannot be cited; give "
                    "the step a name")
        if self.ended(name):
            return f"`{name}` is not in scope here: {self.ended(name)}"
        facts = [n for n in self.names if not n.startswith("_")]
        near_facts = difflib.get_close_matches(name, facts, n=2)
        near_tactics = difflib.get_close_matches(name, list(RESOLVERS) + ["auto", "sorry"], n=2)
        near = difflib.get_close_matches(name, list(theory.thy.get_data("theorems")), n=3)
        thy = f" in theory {self.theory_name!r}" if getattr(self, "theory_name", None) else ""
        if library:
            out = f"`L.{name}`: no lemma `{name}`{thy}"
            return out + (f"\n  nearest lemmas: {', '.join(f'L.{n}' for n in near)}"
                          if near else "")
        out = f"`{name}` is neither a lemma{thy.replace(' in ', ' of ')}, a tactic, nor a named fact in scope"
        if near_facts:
            out += f"\n  did you mean the fact {' or '.join(f'`{n}`' for n in near_facts)}?"
        if near_tactics:
            out += f"\n  did you mean the tactic {' or '.join(f'`{n}`' for n in near_tactics)}?"
        if near:
            out += f"\n  nearest lemmas: {', '.join(f'L.{n}' for n in near)}"
        if not near_facts:
            out += self.named_facts_note()
        return out

    def hint_term(self, a: ast.expr) -> Term | None:
        """A real term given to by(nlinarith/arith/auto) as a hint (``x - y``, ``power(x, 2)``,
        a real variable), or None. A hint ``t`` adds the fact ``0 <= t * t``."""
        if isinstance(a, ast.Name):
            ok = (a.id in self.vars or a.id in self.locals) and a.id not in self.names
        elif isinstance(a, ast.BinOp):
            ok = isinstance(a.op, (ast.Add, ast.Sub, ast.Mult, ast.Div))
        elif isinstance(a, ast.UnaryOp):
            ok = isinstance(a.op, ast.USub)
        elif isinstance(a, ast.Call) and isinstance(a.func, ast.Name):
            ok = (a.func.id not in self.vars and theory.thy.has_term_sig(a.func.id)
                  and not theory.thy.has_theorem(a.func.id))
        else:
            ok = False
        if not ok:
            return None
        try:
            t = self.term(a)
        except PyProofError:
            return None
        return t if t.get_type() == RealType else None

    def is_inline_fact(self, a: ast.expr) -> bool:
        """A reason written as a proposition, ``by(all(h(x) == f(g(x)) for x in real))``."""
        head = a.func if isinstance(a, ast.Call) else a
        if isinstance(head, ast.Name) and self.is_local(head.id):  # a local name for a proposition
            try:
                return self.term(a).get_type() == BoolType
            except PyProofError:
                return False
        return (isinstance(a, (ast.Compare, ast.BoolOp))
                or (isinstance(a, ast.UnaryOp) and isinstance(a.op, (ast.Not, ast.Invert)))
                or (isinstance(a, ast.BinOp) and isinstance(a.op, (ast.BitOr, ast.BitAnd)))
                or (isinstance(a, ast.Call) and isinstance(a.func, ast.Name)
                    and a.func.id in ("all", "any", "implies") and a.func.id not in self.vars))

    def inline_fact(self, st: ast.Assert, a: ast.expr, facts: list[ProofTerm], where: str
                    ) -> ProofTerm:
        """The fact in scope that the proposition ``a`` states (no name needed)."""
        prop = self.term(a)
        for f in facts:
            if f.prop == prop:
                return f
        for f in facts:  # the same up to ~A / A --> false and eta
            got = defeq.convert(f, prop)
            if got is not None:
                return got
        shown = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        raise PyProofError(f"{where}\n  the reason `{ast.unparse(a)}` is not a fact in scope; "
                           f"it reads as `{prop}`\n  facts in scope:\n{shown}")

    def rewrite_link(self, st: ast.Assert, lhs: Term, rhs: Term, rs: list[ast.expr],
                     k: int, where: str) -> ProofTerm:
        """Prove ``lhs == rhs`` by rewriting ``lhs`` with each reason (lemma or equation
        fact) in turn."""
        return self.binders_last(lambda: self._rewrite_link(st, lhs, rhs, rs, k, where))

    def _rewrite_link(self, st: ast.Assert, lhs: Term, rhs: Term, rs: list[ast.expr],
                      k: int, where: str) -> ProofTerm:
        if any(isinstance(r, ast.Name) and r.id in RESOLVERS for r in rs):
            # a solver closes the link as a step of its own: `by(auto)`, `by(ring)`, ...
            return self.justify(st, Eq(lhs, rhs), list(self.scope_facts), rs)
        eqs: list[tuple[str, ProofTerm]] = []
        for r in rs:
            if self.is_inv(r):
                eqs += [(str(f.prop), f) for f in self.inv_facts(st, r, self.scope_facts, where)]
            elif self.is_inline_fact(r):
                f = self.inline_fact(st, r, list(self.scope_facts), where)
                eqs.append((str(f.prop), f))
            else:
                eqs.append(self.reason_pt(st, r, where))
        try:
            return self.rewrite_with(lhs, rhs, eqs, where, f"link {k}")
        except PyProofError as err:
            # not a rewrite: the link as a step of its own, as an assert would prove it
            # (`by(L.le_antisym, h1, h2)` for `a == b` with h1: a <= b, h2: b <= a)
            try:
                return self.justify(st, Eq(lhs, rhs), list(self.scope_facts), rs)
            except PyProofError:
                raise err from None

    def combine(self, acc: ProofTerm, rel1: str, link: ProofTerm, rel2: str, k: int,
                where: str) -> tuple[ProofTerm, str]:
        """Chain ``a rel1 b`` with ``b rel2 c``: equalities substitute, orders use the
        transitivity lemma registered for the type in :data:`TRANS`."""
        if rel1 == "==" and rel2 == "==":
            return acc.transitive(link), "=="
        if rel1 == "==":  # a = b, b R c: rewrite a to b in `b R c`
            R = link.prop.fun.fun
            eq = ProofTerm.reflexive(R).combination(acc).combination(
                ProofTerm.reflexive(link.prop.arg))
            return eq.symmetric().equal_elim(link), rel2
        if rel2 == "==":  # a R b, b = c
            R = acc.prop.fun.fun
            eq = ProofTerm.reflexive(R(acc.prop.fun.arg)).combination(link)
            return eq.equal_elim(acc), rel1
        T = str(acc.prop.fun.arg.get_type())
        lemma = TRANS.get((T, rel1, rel2))
        if lemma is None:
            a, b, c = (Var(n, acc.prop.fun.arg.get_type()) for n in ("a", "b", "c"))
            rel = "<" if "<" in (rel1, rel2) else "<="
            shape = Implies(self.relation(rel1, a, b), self.relation(rel2, b, c),
                            self.relation(rel, a, c))
            fit = transitivity_candidate(shape)
            how = (f"the library lemma {fit} fits: register it in the module with\n"
                   f"    register_transitivity({T!r}, {rel1!r}, {rel2!r}, {fit!r})"
                   if fit is not None else
                   f"prove `{shape}` as a lemma and register it in the module with\n"
                   f"    register_transitivity({T!r}, {rel1!r}, {rel2!r}, \"<lemma name>\")")
            raise PyProofError(f"{where}\n  link {k}: no transitivity lemma registered for "
                               f"`{rel1}` then `{rel2}` on {T}, so the links cannot be "
                               f"combined; {how}\n  (from holpy.pyproof import register_transitivity)")
        rule = as_rule(self.theorem_pt(lemma), curry=True)
        try:
            if len(rule.pats) != 2:
                raise ValueError(f"expected two premises, it has {len(rule.pats)}")
            inst = matcher.first_order_match(rule.pats[0], acc.prop)
            inst = matcher.first_order_match(rule.pats[1], link.prop, inst)
            pt = rule.apply(inst, [acc, link])
        except Exception as err:
            raise PyProofError(f"{where}\n  link {k}: transitivity lemma {lemma} does not "
                               f"combine `{acc.prop}` and `{link.prop}`: {err}") from None
        return pt, "<" if "<" in (rel1, rel2) else "<="

    def chain(self, st: ast.Assert, cmp: ast.Compare) -> ProofTerm:
        """``a == b <= c < d`` with one reason per link: ``by(r1, r2, r3)``.

        An ``==`` link rewrites with its reason(s): lemmas or equation facts, a tuple
        applies each in turn. An order link is a step in its own right: its reason is
        ``by``-style arguments (``L.lemma``, cited facts, ``auto``), with premises found
        among the facts in scope. Links are chained by equality substitution or the
        transitivity lemma registered for the pair of relations.
        """
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        self.chain_claim(cmp)  # validates the operators
        terms = self.chain_terms(cmp)
        reasons = self.reasons(st)
        if len(reasons) != len(terms) - 1:
            links = "\n".join(
                f"    link {k + 1}: `{ast.unparse(cmp.comparators[k - 1] if k else cmp.left)}`"
                f" = `{ast.unparse(cmp.comparators[k])}`"
                f"  by {ast.unparse(reasons[k]) if k < len(reasons) else '(no reason given)'}"
                for k in range(min(len(terms) - 1, len(cmp.comparators))))
            raise PyProofError(f"{where}\n  a chain with {len(terms) - 1} links needs one "
                               f"reason per link in by(...), but by(...) has {len(reasons)}:"
                               f"\n{links}")
        facts = list(self.scope_facts)
        pt: ProofTerm | None = None
        rel = "=="
        for k, (lhs, rhs, op, rs) in enumerate(zip(terms, terms[1:], cmp.ops, reasons),
                                               start=1):
            lrel = _REL[type(op)]
            try:
                if len(rs) == 1 and isinstance(rs[0], ast.Name) and rs[0].id == "sorry":
                    gap = self.relation(lrel, lhs, rhs)  # a deliberate gap in this link only
                    self.gaps.append(Gap(st.lineno, gap, f"by(sorry) on link {k}",
                                         kind="sorry"))
                    link = ProofTerm.sorry(Thm(gap, tuple(dict.fromkeys(
                        getattr(self, "chain_assumed", [])))))
                elif lrel == "==":
                    link = self.rewrite_link(st, lhs, rhs, rs, k, where)
                else:
                    link = self.justify(st, self.relation(lrel, lhs, rhs), facts, rs)
            except PyProofError as err:  # name the link that failed and what was tried for it
                text = str(err)
                pairs = getattr(cmp, "links", None)
                at = f"{self.loc(pairs[k - 1])}: {where.split(': ', 1)[1]}" if pairs else where
                head = (f"{at}\n  failing link {k}: `{lhs} {_SPELL[lrel]} {rhs}` "
                        f"with by({', '.join(ast.unparse(r) for r in rs)})")
                detail = text.split("\n", 1)[1] if text.startswith(where) and "\n" in text \
                    else text
                raise PyProofError(f"{head}\n{detail}") from None
            pt, rel = (link, lrel) if pt is None else self.combine(pt, rel, link, lrel, k,
                                                                    where)
        assert pt is not None
        return pt

    def reasons(self, st: ast.Assert) -> list[list[ast.expr]]:
        msg = st.msg
        if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                and msg.func.id == "by"):
            raise PyProofError(f"{self.loc(st)}: a chain needs by(reason, ...)")
        return [list(a.elts) if isinstance(a, ast.Tuple) else [a] for a in msg.args]

    def auto_with_lemmas(self, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                         facts: list[ProofTerm], lemmas: list[ast.expr], where: str) -> ProofTerm:
        """``by(auto, L.a, L.b)``: ``by(auto)`` with instances of the lemmas added as facts.
        The instances are found by matching the lemmas' atoms against those of the claim and
        the facts (:func:`holpy.pyproof.taut.instances`, bounded)."""
        from holpy.pyproof import taut

        extra: list[ProofTerm] = []
        for e in lemmas:
            name = self.lemma(st, e, where)
            got = taut.instances(self.theorem_pt(name), claim, cited or facts)
            if not got:
                raise PyProofError(f"{where}\n  by(auto, ...): no instance of {name} fits the "
                                   f"claim or the facts\n  {name}: {self.theorem_pt(name).prop}")
            self.uses.append(f"{claim}: {name} as " + "; ".join(str(g.prop) for g in got))
            extra.extend(got)
        pt = RESOLVERS["auto"].fn(self, st, claim, cited + extra if cited else [], facts + extra)
        if pt.prop != claim:
            raise PyProofError(f"{where}\n  auto proved {pt.prop} instead")
        return pt

    def justify(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                args: list[ast.expr] | None = None) -> ProofTerm:
        """Prove ``claim`` from ``by(...)`` of ``st``, or from ``args`` (one chain link). A step
        that fails is tried once more with the parts of the conjunctions in scope as facts;
        not for a solver, which takes conjunctions apart itself. Last, equations are used
        under binders too."""
        return self.binders_last(lambda: self._justify_split(st, claim, facts, args))

    def _justify_split(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                       args: list[ast.expr] | None) -> ProofTerm:
        try:
            return self._justify(st, claim, facts, args)
        except PyProofError as err:
            if err.final:  # the reason says something else: no search makes it right
                raise
            reasons = args if args is not None else getattr(st.msg, "args", [])
            if self.splitting or any(isinstance(n, ast.Name) and n.id in RESOLVERS
                                     for a in reasons for n in ast.walk(a)):
                raise
            cited = [self.names[n.id] for a in reasons for n in ast.walk(a)
                     if isinstance(n, ast.Name) and n.id in self.names]
            parts = split_facts(facts)
            if not parts and not split_facts(cited):
                raise
            self.splitting = True
            try:
                return self._justify(st, claim, facts + parts, args)
            except Exception:
                pass
            finally:
                self.splitting = False
            raise  # the error of the step as it was written

    def _justify(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                 args: list[ast.expr] | None = None) -> ProofTerm:
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        msg = st.msg
        if args is None and isinstance(msg, ast.Call):
            bad = [kw for kw in msg.keywords if kw.arg not in ("name", "witness")]
            if bad and isinstance(msg.func, ast.Name) and msg.func.id == "by":
                raise PyProofError(
                    f"{where}\n  by() has no keyword `{bad[0].arg or '**'}` (its keywords are "
                    "`name=` and `witness=`); a fact is cited as a positional argument: "
                    f"`by(..., {ast.unparse(bad[0].value)})`")
            for kw in msg.keywords:
                if kw.arg == "witness":
                    return self.exists_intro(st, claim, facts, kw.value, where, list(msg.args))
        if args is not None:
            by_args = args
        elif msg is None:
            for f in facts:
                if f.prop == claim:
                    return f
            got = self.from_false(claim, facts)  # ex falso: False in scope proves any claim
            if got is not None:
                self.uses.append(f"{claim} from False in scope")
                return got
            via, tried = self.intro(claim, facts)
            if via is not None:
                return via
            for f in facts:  # the same up to ~A / A --> false and eta
                got = defeq.convert(f, claim)
                if got is not None:
                    return got
            raise PyProofError(f"{where}\n  no `by(...)` given and the claim is not a fact in "
                               f"scope.\n  claim: {claim}\n  facts in scope:\n{scope}"
                               + self.intro_note(tried) + self.order_hint(claim, facts))
        else:
            if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                    and msg.func.id == "by"):
                raise PyProofError(f"{self.loc(st)}: the justification must look like by(...)")
            by_args = list(msg.args)
        if len(by_args) == 1 and isinstance(by_args[0], ast.Tuple):
            by_args = list(by_args[0].elts)  # by((L.x, L.y)) is by(L.x, L.y)
        cited: list[ProofTerm] = []
        lemma_args = []
        hints: list[Term] = []
        for a in by_args:
            if isinstance(a, ast.Name) and a.id in self.names:
                cited.append(self.names[a.id])
            elif self.is_self_call(a):
                cited.append(self.self_fact(a, facts))
            elif self.is_inv(a):
                cited.extend(self.inv_facts(st, a, facts, where))
            elif self.is_inline_fact(a):
                cited.append(self.inline_fact(st, a, facts, where))
            elif (hint := self.hint_term(a)) is not None:
                hints.append(hint)
            else:
                lemma_args.append(a)
        if self.splitting:
            cited += split_facts(cited)
        if hints and not (lemma_args and self.lemma_name(lemma_args[0]) in HINTED):
            raise PyProofError(
                f"{where}\n  `{hints[0]}` is a hint term (it adds 0 <= t * t), which only "
                f"{', '.join(f'by({h})' for h in HINTED)} take")
        n_eq = 0  # leading equations rewrite the claim; the rest closes it
        while n_eq < len(lemma_args) and (
                n_eq < len(lemma_args) - 1 or not self.matches_claim(st, lemma_args[n_eq], claim,
                                                                      where)):
            if not self.is_equation(st, lemma_args[n_eq], where):
                break
            n_eq += 1
        if n_eq and claim.is_equals() and n_eq == len(lemma_args) and not cited:
            eqs = [self.reason_pt(st, e, where) for e in lemma_args]
            try:
                return self.rewrite_with(claim.arg1, claim.arg, eqs, where, "the claim")
            except PyProofError:
                if len(lemma_args) != 1 or as_rule(eqs[0][1], curry=True).concl.arg1 \
                        .get_type() != BoolType:
                    raise
                n_eq = 0  # a single iff (a definition) may instead be used on the claim itself
        if n_eq:
            rest = lemma_args[n_eq:] + [a for a in by_args if a not in lemma_args]
            return self.close_rewritten(st, claim, facts, lemma_args[:n_eq], rest, where)
        if len(lemma_args) > 1 and self.lemma_name(lemma_args[0]) == "auto":
            return self.auto_with_lemmas(st, claim, cited, facts, lemma_args[1:], where)
        if len(lemma_args) > 1:
            raise PyProofError(f"{self.loc(st)}: by(...) takes at most one lemma besides facts")
        if not lemma_args:  # only facts: the claim is one of them, or an instance of a ∀ fact
            for f in cited:
                got = f if f.prop == claim else self.instantiate(f, claim, facts)
                if got is not None:
                    if got is not f:
                        self.uses.append(f"{claim} by fact {f.prop}")
                    return got
            if claim.is_equals():  # an equation is accepted either way round
                flipped = Eq(claim.rhs, claim.lhs)
                for f in cited:
                    got = f if f.prop == flipped else self.instantiate(f, flipped, facts)
                    if got is not None:
                        self.uses.append(f"{claim} by fact {f.prop}, reversed")
                        return got.symmetric()
            for f in cited:  # a conditional fact A ⟶ C: its conditions are searched
                rule = as_rule(f)
                if not rule.pats:
                    continue
                try:
                    inst = matcher.first_order_match(rule.concl, claim)
                except matcher.MatchException:
                    continue
                others = [beta_pt(g) for g in cited + facts if g is not f]
                found = self.find_premises(rule.pats, others, inst, 0,
                                           {"depth": -1, "pat": None})
                if found is not None:
                    got = beta_pt(rule.apply(found[1], found[0]))
                    if got.prop == claim:
                        self.uses.append(f"{claim} by fact {f.prop}")
                        return got
            if claim.is_conj() and cited:  # a conjunction of cited facts
                got = self.discharge(claim, list(cited), DEPTH, [])
                if got is not None:
                    return got
            got = self.by_cited_equations(claim, cited, facts)
            if got is not None:
                return got
            for f in cited:  # the same up to ~A / A --> false and eta
                got = defeq.convert(f, claim)
                if got is not None:
                    self.uses.append(f"{claim} by fact {f.prop}, up to ~/eta")
                    return got
            rewriting = (", and rewriting with the equations among them does not give it"
                         if any(as_rule(f).concl.is_equals() for f in cited) else "")
            note = next(filter(None, (self.binder_note(claim, f) for f in cited)), "")
            raise PyProofError(f"{where}\n  none of the cited facts "
                               f"({', '.join(str(f.prop) for f in cited) or 'none'}) is the "
                               f"claim, a ∀ instance of it, or a conditional fact whose "
                               f"conditions hold{rewriting}{note}\n  facts in scope:\n{scope}"
                               + self.order_hint(claim, facts))
        if self.is_induct_call(lemma_args[0]):
            return self.by_induct(st, claim, cited, facts, lemma_args[0], where)
        head = self.lemma_name(lemma_args[0])
        if head in RESOLVERS:
            res = RESOLVERS[head]
            self.hints = hints
            try:
                pt = res.fn(self, st, claim, cited, facts)
            finally:
                self.hints = []
            if pt.prop != claim:
                raise PyProofError(f"{where}\n  {head} proved {pt.prop} instead")
            if res.oracle:
                self.oracles.add(head)
                self.oracle_steps.append((st.lineno, head))
            else:
                self.resolver_steps.append((st.lineno, head, pt))
            return pt
        if isinstance(lemma_args[0], ast.Call):  # an instance: L.x(u, v)
            lemma, base = self.reason_pt(st, lemma_args[0], where)
        else:
            lemma = self.lemma(st, lemma_args[0], where)
            base = self.theorem_pt(lemma)
        if not lemma_args[1:] and not cited and beta(base.prop) == beta(claim):
            return beta_pt(base)  # the instance states the claim as it is (a ∀ claim too)
        facts = cited + [f for f in facts if all(f is not c for c in cited)]  # cited first
        for curry in (False, True):  # a conjunctive premise: as a fact, else as two premises
            rule = as_rule(base, curry)
            try:
                inst = matcher.first_order_match(rule.concl, claim)
            except matcher.MatchException:
                via = self.use_iff(rule, claim, facts)
                if via is not None:
                    return via
                eqs = [(str(f.prop), f) for f in cited if f.prop.is_equals()]
                if eqs and not lemma_args[1:]:  # by(eq_fact, L.x): rewrite the claim, then L.x
                    try:
                        link = self.rewrite_with(claim, None, eqs, where, "rewriting the claim")
                        inner = self.justify(st, link.prop.arg, facts, [lemma_args[0]])
                        return link.symmetric().equal_elim(inner)
                    except PyProofError:
                        pass
                raise PyProofError(f"{where}\n  tried {lemma}: {rule.pt.prop}\n  its conclusion "
                                   f"{rule.concl} does not match the claim {claim}") from None
            fail: dict[str, Any] = {"depth": -1, "pat": None}
            found = self.find_premises(rule.pats, [beta_pt(f) for f in facts], inst, 0, fail)
            if found is not None or not any(p.is_conj() for p in
                                            as_rule(base).pats):
                break
        if found is None and cited:  # the cited facts may fit, but give another statement
            try:
                gives = self.forward(base, [beta_pt(f) for f in cited], [])
            except Exception:
                gives = None
            if gives is not None and not gives.prop.get_svars() and gives.prop != claim:
                wrong = PyProofError(
                    f"{where}\n  {lemma} applied to the facts given does not state the claim"
                    f"\n    claim: {claim}\n    gives: {gives.prop}\n  lemma: {lemma}: "
                    f"{base.prop}")
                wrong.final = True
                raise wrong
        if found is None:
            raise PyProofError(f"{where}\n  tried {lemma}: {rule.pt.prop}\n  no fact in scope "
                               f"matches premise {fail['depth'] + 1} of {len(rule.pats)}: "
                               f"{fail['pat']}{self.search_note(fail)}\n  facts in scope:\n{scope}")
        if not self.splitting:
            self.warn_unused(st, lemma, cited, found[0])
        pt = beta_pt(rule.apply(found[1], found[0]))
        if pt.prop != claim:
            raise PyProofError(f"{where}\n  {lemma} gives {pt.prop} instead")
        return pt

    @staticmethod
    def _flat(t: Term) -> tuple[frozenset[tuple[str, str]], frozenset[Term], Term]:
        """Binders, conditions and conclusion of ``∀x y. A ⟶ B ⟶ C``, nesting forgotten."""
        binders: set[tuple[str, str]] = set()
        conds: set[Term] = set()
        while True:
            if t.is_forall():
                v, t = t.arg.dest_abs(None)
                binders.add((v.name, str(v.T)))
            elif t.is_implies():
                conds.add(t.arg1)
                t = t.arg
            else:
                return frozenset(binders), frozenset(conds), t

    def by_cited_equations(self, claim: Term, cited: list[ProofTerm], facts: list[ProofTerm]
                           ) -> ProofTerm | None:
        """``by(e, h)`` with an equation fact ``e: a = b`` among the cited facts: ``e``
        turns one side of an equation claim into the other (``f(a) == f(b)`` by ``a == b``);
        or it rewrites the claim (each equation in the direction that applies) and the result
        is a cited fact or a fact in scope; or ``e`` rewrites a cited fact into the claim; or
        both meet in the same rewritten form."""
        eqs = [(str(f.prop), f) for f in cited if as_rule(f, curry=True).concl.is_equals()]
        if not eqs:
            return None
        others = [f for f in cited if all(f is not e for _, e in eqs)]
        if claim.is_equals() and not others:
            try:
                return self.rewrite_with(claim.lhs, claim.rhs, eqs, "", "")
            except PyProofError:
                pass
            for k, (_, h) in enumerate(eqs):  # one of them is the equation the claim becomes
                if len(eqs) < 2:
                    break
                try:
                    link = self.rewrite_with(claim, None, eqs[:k] + eqs[k + 1:], "", "")
                except PyProofError:
                    continue
                for f in (h, beta_pt(h).symmetric() if h.prop.is_equals() else h):
                    if beta(f.prop) == beta(link.rhs):
                        return link.symmetric().equal_elim(beta_pt(f))
            for k, (_, h) in enumerate(eqs):  # or the others rewrite it into the claim
                got = self.rewrite_facts(claim, [h], eqs[:k] + eqs[k + 1:]) if eqs[1:] else None
                if got is not None:
                    return got
        got = congruence(claim, cited)
        if got is not None:
            return got
        pool = others + [f for f in facts if all(f is not g for g in cited)]
        try:
            link = self.rewrite_with(claim, None, eqs, "", "")  # claim = claim'
        except PyProofError:
            link = None
        if link is not None:
            for f in pool:
                if beta(f.prop) == beta(link.rhs):
                    self.uses.append(f"{claim} by fact {f.prop}, rewritten with "
                                     f"{', '.join(n for n, _ in eqs)}")
                    return link.symmetric().equal_elim(beta_pt(f))
        got = self.rewrite_facts(claim, others, eqs)
        if got is not None:
            return got
        if link is not None:  # both rewritten to the same form
            for f in others:
                try:
                    flink = self.rewrite_with(f.prop, None, eqs, "", "")
                except PyProofError:
                    continue
                if beta(flink.rhs) == beta(link.rhs):
                    return link.symmetric().equal_elim(beta_pt(flink.equal_elim(f)))
        return None

    def intro(self, claim: Term, facts: list[ProofTerm], depth: int = 0
              ) -> tuple[ProofTerm | None, list[str]]:
        """Prove ``claim`` from facts with a registered introduction lemma (see
        :func:`register_intro`). Returns the proof (or ``None``) and the forms tried."""
        tried: list[str] = []
        got = eventually.intro(claim, facts)
        if got is not None:
            return got, tried
        for name in INTROS:
            if not theory.thy.has_theorem(name):
                continue
            rule = as_rule(self.theorem_pt(name))
            form = f"{name}: {rule.pt.prop}"  # listed only if it applies to the claim's form
            if not rule.pats:
                via = self.use_iff(rule, claim, facts)
                if via is not None:
                    return via, tried
                try:
                    if rule.concl.is_equals():
                        matcher.first_order_match(rule.concl.lhs, claim)
                        tried.append(form)
                except matcher.MatchException:
                    pass
                continue
            try:
                inst = matcher.first_order_match(rule.concl, claim)
            except matcher.MatchException:
                continue
            tried.append(form)
            leaves: list[ProofTerm] = []
            for pat in rule.pats:
                for f in facts:
                    try:
                        inst = matcher.first_order_match(pat, f.prop, inst)
                    except matcher.MatchException:
                        continue
                    leaves.append(f)
                    break
                else:  # a premise that is not a fact: itself an introduction (depth 2)
                    goal = beta(pat.subst(inst))
                    sub = self.intro(goal, facts, depth + 1)[0] if depth < 1 and \
                        not goal.get_svars() else None
                    if sub is None:
                        break
                    leaves.append(sub)
            else:
                try:
                    return rule.apply(inst, leaves), tried
                except Exception:
                    continue
        return None, tried

    def intro_note(self, tried: list[str]) -> str:
        return ("\n  introduction forms tried (register_intro): " + "; ".join(tried)
                if tried else "")

    def order_hint(self, claim: Term, facts: list[ProofTerm]) -> str:
        """If a fact equals ``claim`` up to the order of binders and conditions (nested
        ``for`` loops versus ``product``), say so."""
        try:
            key = self._flat(claim)
            for f in facts:
                if f.prop != claim and self._flat(f.prop) == key:
                    return (f"\n  `{f.prop}` differs only in quantifier order from the claim; "
                            "nested `for` gives ∀i. i<m ⟶ ∀j. j<n ⟶ P, flat "
                            "`for i, j in product(D, E)` gives ∀i j. i<m ⟶ j<n ⟶ P")
        except Exception:
            pass
        return ""

    def use_iff(self, rule: Any, claim: Term, facts: list[ProofTerm]) -> ProofTerm | None:
        """A lemma ``A ⟷ B`` (no premises) proves ``B`` from the fact ``A`` and vice versa."""
        if not (rule.concl.is_equals() and not rule.pats
                and rule.concl.arg1.get_type() == BoolType):
            return None
        for flip, side, other in ((False, rule.concl.arg, rule.concl.arg1),
                                  (True, rule.concl.arg1, rule.concl.arg)):
            try:
                inst = matcher.first_order_match(side, claim)
            except matcher.MatchException:
                continue
            need = beta(other.subst(inst))
            if need.get_svars():  # operands the claim does not fix: bind them from the facts
                for f in facts:
                    try:
                        inst2 = matcher.first_order_match(need, f.prop, copy.deepcopy(inst))
                    except matcher.MatchException:
                        continue
                    inst = inst2
                    need = beta(other.subst(inst))
                    if not need.get_svars():
                        break
            if need.get_svars() or any(v.name not in inst for v in rule.bound):
                continue
            src = self.discharge(need, list(facts), DEPTH, [])
            if src is None:
                continue
            eq = beta_pt(rule.apply(inst, []))
            return (eq.symmetric() if flip else eq).equal_elim(src)
        return None

    def matches_claim(self, st: ast.stmt, e: ast.expr, claim: Term, where: str) -> bool:
        """Is ``e`` an equation lemma whose conclusion matches the claim itself?"""
        try:
            _, pt = self.reason_pt(st, e, where)
            matcher.first_order_match(as_rule(pt, curry=True).concl, claim)
            return True
        except Exception:
            return False

    @staticmethod
    def search_note(fail: dict[str, Any]) -> str:
        t = fail.get("trace") or []
        return ("\n  search for it, to the first dead end:\n    " + "\n    ".join(t[-8:])) if t else ""

    @staticmethod
    def is_inv(a: ast.expr) -> bool:
        return isinstance(a, ast.Call) and isinstance(a.func, ast.Name) and a.func.id == "inv"

    def inv_facts(self, st: ast.stmt, a: ast.Call, facts: list[ProofTerm], where: str
                  ) -> list[ProofTerm]:
        """``inv(x)``: the invariant facts of the sorted value ``x`` (all along its MRO);
        ``inv(x, Seq)``: only those of the sort ``Seq``. For a compound value such as
        ``xs + ys`` they are derived from the operands' invariants with the closure lemma
        its operator declares (kernel-checked)."""
        if not 1 <= len(a.args) <= 2:
            raise PyProofError(f"{where}\n  inv(x) or inv(x, Sort) takes one or two arguments")
        t, s_ = self.read(a.args[0])
        if s_ is None:
            raise PyProofError(f"{where}\n  inv({ast.unparse(a.args[0])}): the value has no "
                               "sort, so it has no invariant")
        only = None
        if len(a.args) == 2:
            only, _ = pattern(a.args[1], self.namespace)
            if only is None or only not in mro(s_.cls):
                raise PyProofError(f"{where}\n  {ast.unparse(a.args[1])} is not a sort of "
                                   f"`{ast.unparse(a.args[0])}` ({s_}); sorts: "
                                   f"{', '.join(c.__name__ for c in mro(s_.cls))}")
        out = []
        for c_, inv in self.invariants_of(s_.cls, t, s_.shape):
            if only is not None and c_ is not only:
                continue
            fact = next((f for f in facts if f.prop == inv), None)
            if fact is None:
                fact = self.derive_invariant(st, a.args[0], inv, facts, where)
            out.append(fact)
        return out

    def derive_invariant(self, st: ast.stmt, e: ast.expr, inv: Term, facts: list[ProofTerm],
                         where: str) -> ProofTerm:
        """Invariant ``inv`` of the compound value ``e`` from its operands' invariants:
        rewrite with the operator's closure lemma, then with the operands' equations."""
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        if not (isinstance(e, ast.BinOp) and type(e.op) in _DUNDER):
            raise PyProofError(f"{where}\n  the invariant `{inv}` of `{ast.unparse(e)}` is not "
                               f"a fact in scope\n  facts in scope:\n{scope}")
        op = _DUNDER[type(e.op)]
        _, ls = self.read(e.left)
        found = find_method(ls.cls, op) if ls is not None else None
        lemma_names = closure_lemmas(found[1]) if found else []
        if not lemma_names:
            raise PyProofError(f"{where}\n  no closure lemma declared for "
                               f"{found[0].__name__ if found else '?'}.{op}; add "
                               f"@closure(L.<lemma>) to it\n  needed: {inv}")
        if not inv.is_equals():
            raise PyProofError(f"{where}\n  only equation invariants can be derived, "
                               f"`{inv}` is not one")
        eqs = [(n, ProofTerm.theorem(n)) for n in lemma_names]
        operand_facts = []
        for x in (e.left, e.right):  # operands' invariants first; compound ones derived
            _, sx = self.read(x)
            if sx is None:
                continue
            for _c, iv in self.invariants_of(sx.cls, self.term(x), sx.shape):
                f = next((g for g in facts if g.prop == iv), None)
                if f is None and isinstance(x, ast.BinOp):
                    f = self.derive_invariant(st, x, iv, facts, where)
                if f is not None and f.prop.is_equals():
                    operand_facts.append((str(f.prop), f))
        link = self.rewrite_with(inv.arg1, None, eqs + operand_facts, where, "invariant")
        if link.rhs != inv.arg:  # the shapes may differ by arithmetic: m + (n + m) vs m + n + m
            norm = ProofTerm("nat_norm", args=Eq(link.rhs, inv.arg))
            try:
                norm.check(rpt=ProofReport())
            except Exception:
                raise PyProofError(f"{where}\n  invariant: rewriting gives {link.rhs}, "
                                   f"not {inv.arg}") from None
            link = link.transitive(norm)
        return link

    def find_premises(self, pats: list[Term], facts: list[ProofTerm], inst: Any,
                      depth: int, fail: dict[str, Any]
                      ) -> tuple[list[ProofTerm], Any] | None:
        """Backtracking search: match each premise against some fact in scope.

        ``fail`` records the deepest premise that no fact matched, as instantiated so far.
        """
        if not pats:
            return [], inst
        pat = beta(pats[0].subst(inst))  # earlier matches may have put lambdas in
        for f in facts:
            try:
                inst2 = matcher.first_order_match(pat, beta(f.prop), inst)
            except matcher.MatchException:
                continue
            rest = self.find_premises(pats[1:], facts, inst2, depth + 1, fail)
            if rest is not None:
                return [f] + rest[0], rest[1]
        if _ground(pat):  # no unknowns left: search for a proof of the premise
            trace: list[str] = []
            # a lemma's premises: whole facts first, their parts when the step is retried
            d = self._discharge(pat, facts, DEPTH, trace)
            if d is not None:
                rest = self.find_premises(pats[1:], facts, inst, depth + 1, fail)
                if rest is not None:
                    return [d] + rest[0], rest[1]
            elif depth >= fail["depth"]:
                fail["trace"] = trace
        if depth > fail["depth"]:
            fail["depth"], fail["pat"] = depth, pat
        return None
