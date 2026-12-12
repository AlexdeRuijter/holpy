"""The proof compiler: statements to proof terms."""

from __future__ import annotations

import ast
import difflib
from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import (Not, Or, Term, Var)
from holpy.kernel.thm import Thm
from holpy.logic import conv, logic, matcher
from holpy.logic.pyproof.errors import Gap, PyProofError
from holpy.logic.pyproof.registries import RESOLVERS, TRANS, _REL
from holpy.logic.pyproof.syntax import ORACLES
from holpy.logic.pyproof.terms import _Terms


class _Compiler(_Terms):
    def __init__(self, tree: ast.FunctionDef, filename: str, keep_going: bool):
        self.name = tree.name
        self.tree = tree
        self.filename = filename
        self.keep_going = keep_going
        self.vars: dict[str, Var] = {}
        self.tyvars: set[str] = set()  # names used as type variables in annotations
        self.names: dict[str, ProofTerm] = {}  # named facts in scope
        self.given_names: dict[str, int] = {}  # given(h=...) name -> index in givens
        self.steps = 0
        self.gaps: list[Gap] = []
        self.oracles: set[str] = set()
        self.scope_facts: list[ProofTerm] = []  # facts visible to the current step
        self.param_sorts: dict[str, tuple[Any, list[ast.expr]]] = {}  # arg -> (sort, shape)
        self.sorts_by_var: dict[str, Any] = {}  # variable -> SortInst
        self._sorts: dict[int, Any] = {}  # operator-result expression id -> SortInst | None
        self.pre_givens: list[tuple[str, Term]] = []  # invariants of sort-typed parameters

    def statement(self) -> tuple[list[Term], Term, list[ast.stmt]]:
        """Leading ``given(...)``* then exactly one ``show(...)``; return the rest."""
        body = list(self.tree.body)
        if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
            body = body[1:]  # docstring
        givens: list[Term] = []
        for name, inv in self.pre_givens:  # invariants of sort-typed parameters come first
            self.given_names[name] = len(givens)
            givens.append(inv)

        def in_scope() -> None:  # facts visible while reading the next term
            self.scope_facts = [ProofTerm.assume(g) for g in givens]

        i = 0
        while i < len(body) and self._is(body[i], "given"):
            call = self._call(body[i])
            assert call is not None
            in_scope()
            for a in call.args:
                givens.append(self.term(a))
                in_scope()
            for kw in call.keywords:
                if kw.arg is None:
                    raise PyProofError(f"{self.loc(call)}: given(**...) is not supported")
                self.given_names[kw.arg] = len(givens)
                givens.append(self.term(kw.value))
                in_scope()
            i += 1
        if i >= len(body) or not self._is(body[i], "show"):
            raise PyProofError(f"{self.loc(body[i] if i < len(body) else self.tree)}: "
                               "expected `given(...)` statements followed by one `show(...)` "
                               "at the start of the theorem")
        call = self._call(body[i])
        assert call is not None
        if len(call.args) != 1:
            raise PyProofError(f"{self.loc(call)}: show(...) takes one claim")
        in_scope()
        goal = self.term(call.args[0])
        rest = body[i + 1:]
        for st in rest:
            if self._is(st, "given") or self._is(st, "show"):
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

    def run(self, givens: list[Term], goal: Term, rest: list[ast.stmt]) -> ProofTerm:
        facts = [ProofTerm.assume(g) for g in givens]
        self.names = {n: facts[k] for n, k in self.given_names.items()}
        concl, _ = self.block(rest, facts, assumed=list(givens))
        if concl is None or concl.prop != goal:
            got = "nothing" if concl is None else str(concl.prop)
            raise PyProofError(f"{self.loc(self.tree)}: theorem {self.name!r}: the proof ends "
                               f"with {got}, but show(...) claims {goal}")
        pt = concl
        for g in reversed(givens):
            pt = pt.implies_intr(g)
        if pt.hyps:
            raise PyProofError(
                f"{self.loc(self.tree)}: theorem {self.name!r} depends on hypotheses that "
                f"are not given(...): {', '.join(map(str, pt.hyps))}")
        return pt

    def block(self, body: list[ast.stmt], facts: list[ProofTerm], assumed: list[Term]
              ) -> tuple[ProofTerm | None, list[ProofTerm]]:
        """Run statements; return the last established fact and the facts in scope."""
        facts = list(facts)
        last: ProofTerm | None = None
        outer_names = dict(self.names)  # names introduced in this block stay inside it
        for idx, st in enumerate(body):
            if isinstance(st, ast.For) and not st.orelse:
                x, bound = self.fix(st.target, st.iter)
                if any(h.occurs_var(x) for f in facts for h in f.hyps):
                    raise PyProofError(f"{self.loc(st)}: variable {x.name!r} is already free "
                                       "in a hypothesis in scope; pick a fresh name")
                saved = self.vars.get(x.name)
                self.vars[x.name] = x
                try:
                    if bound is None:
                        inner, _ = self.block(st.body, facts, assumed)
                    else:
                        inner, _ = self.block(st.body, facts + [ProofTerm.assume(bound)],
                                              assumed + [bound])
                finally:
                    if saved is None:
                        del self.vars[x.name]
                    else:
                        self.vars[x.name] = saved
                if inner is None:
                    raise PyProofError(f"{self.loc(st)}: `for` block establishes nothing; end "
                                       "it with an assert")
                if bound is not None:
                    inner = inner.implies_intr(bound)
                last = inner.forall_intr(x)
                facts.append(last)
            elif isinstance(st, ast.If) and st.orelse:
                last = self.cases(st, facts, assumed)
                facts.append(last)
            elif isinstance(st, ast.Assign):
                last = self.choose(st, body[idx + 1:], facts, assumed)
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
            elif isinstance(st, ast.Assert):
                self.scope_facts = facts
                last = self.step(st, facts, assumed)
                facts.append(last)
            else:
                raise PyProofError(f"{self.loc(st)}: unsupported statement "
                                   f"`{ast.unparse(st).splitlines()[0]}`")
        self.names = outer_names
        return last, facts

    def branch(self, st: ast.stmt, hyp: Term, body: list[ast.stmt], facts: list[ProofTerm],
               assumed: list[Term]) -> ProofTerm:
        inner, _ = self.block(body, facts + [ProofTerm.assume(hyp)], assumed + [hyp])
        if inner is None:
            raise PyProofError(f"{self.loc(st)}: the branch under {hyp} establishes nothing; "
                               "end it with an assert")
        return inner

    def cases(self, st: ast.If, facts: list[ProofTerm], assumed: list[Term]) -> ProofTerm:
        """``if A: .. else: ..`` (excluded middle on A) or ``if A: .. elif B: ..`` (needs
        the fact ``A | B``). Every branch must end with the same claim."""
        P = self.term(st.test)
        if len(st.orelse) == 1 and isinstance(st.orelse[0], ast.If):
            other = st.orelse[0]
            if other.orelse:
                raise PyProofError(f"{self.loc(other)}: only `if/elif` (two branches, from a "
                                   "fact `A | B`) or `if/else` are supported")
            Q = self.term(other.test)
            disj = Or(P, Q)
            fact = next((f for f in facts if f.prop == disj), None)
            if fact is None:
                scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
                raise PyProofError(f"{self.loc(st)}: `if/elif` needs the fact {disj} in scope"
                                   f"\n  facts in scope:\n{scope}")
            b1 = self.branch(st, P, st.body, facts, assumed)
            b2 = self.branch(other, Q, other.body, facts, assumed)
            thm, hyps = "disjE", (fact, P, Q)
        else:
            Q = Not(P)
            b1 = self.branch(st, P, st.body, facts, assumed)
            b2 = self.branch(st.orelse[0], Q, st.orelse, facts, assumed)
            thm, hyps = "classical_cases", (None, P, Q)
        if b1.prop != b2.prop:
            raise PyProofError(f"{self.loc(st)}: the branches end with different claims: "
                               f"{b1.prop} and {b2.prop}")
        imps = (b1.implies_intr(hyps[1]), b2.implies_intr(hyps[2]))
        return logic.apply_theorem(thm, *(imps if hyps[0] is None else (hyps[0], *imps)))

    def choose(self, st: ast.Assign, rest: list[ast.stmt], facts: list[ProofTerm],
               assumed: list[Term]) -> ProofTerm:
        """``k = choose(h)`` for a fact ``h: ∃x. B x``: the rest of the block is proved
        for a fresh ``k`` with ``B k`` as a fact, and must not mention ``k`` in its claim."""
        v = st.value
        if not (len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)
                and isinstance(v, ast.Call) and isinstance(v.func, ast.Name)
                and v.func.id == "choose" and len(v.args) == 1
                and isinstance(v.args[0], ast.Name) and v.args[0].id in self.names):
            raise PyProofError(f"{self.loc(st)}: the only assignment is `k = choose(h)` for a "
                               "named fact h")
        h = self.names[v.args[0].id]
        if not h.prop.is_exists():
            raise PyProofError(f"{self.loc(st)}: choose({v.args[0].id}): {h.prop} is not an "
                               "existential")
        k = Var(st.targets[0].id, h.prop.arg.var_T)
        if any(t.occurs_var(k) for f in facts for t in f.hyps):
            raise PyProofError(f"{self.loc(st)}: {k.name!r} is already free in a hypothesis "
                               "in scope; pick a fresh name")
        Bk = h.prop.arg.subst_bound(k)
        saved = self.vars.get(k.name)
        self.vars[k.name] = k
        try:
            inner, _ = self.block(rest, facts + [ProofTerm.assume(Bk)], assumed + [Bk])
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
        second = inner.implies_intr(Bk).forall_intr(k)
        return logic.apply_theorem("exE", h, second)

    def exists_intro(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                     witness: ast.expr, where: str) -> ProofTerm:
        """``by(witness=t)``: from the fact ``B t`` in scope, ``∃x. B x``."""
        if not claim.is_exists():
            raise PyProofError(f"{where}\n  witness=... needs an existential claim")
        t = self.term(witness)
        body = claim.arg.subst_bound(t)
        for f in facts:
            if f.prop == body:
                return logic.apply_theorem("exI", f, concl=claim)
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        raise PyProofError(f"{where}\n  witness {t}: the fact {body} is not in scope\n"
                           f"  facts in scope:\n{scope}")

    def step(self, st: ast.Assert, facts: list[ProofTerm], assumed: list[Term]) -> ProofTerm:
        self.steps += 1
        t = st.test
        if isinstance(t, ast.Compare) and len(t.ops) > 1:  # a R1 b R2 c claims a R c
            claim = self.chain_claim(t)
        else:
            claim = self.term(t)
        try:
            if isinstance(t, ast.Compare) and len(t.ops) > 1:
                pt = self.chain(st, t)
            else:
                pt = self.justify(st, claim, facts)
            self.label(st, pt)
            return pt
        except PyProofError as err:
            if not self.keep_going:
                raise
            self.gaps.append(Gap(st.lineno, claim, str(err)))
            hyps = tuple(dict.fromkeys(assumed))
            return ProofTerm.sorry(Thm(claim, hyps))

    def label(self, st: ast.Assert, pt: ProofTerm) -> None:
        """Register ``by(..., name="h")`` so later steps can cite the fact as ``h``."""
        msg = st.msg
        if isinstance(msg, ast.Call):
            for kw in msg.keywords:
                if kw.arg == "name" and isinstance(kw.value, ast.Constant):
                    self.names[str(kw.value.value)] = pt

    def instantiate(self, f: ProofTerm, claim: Term, facts: list[ProofTerm]
                    ) -> ProofTerm | None:
        """Instantiate the ∀ fact ``f`` at some subterm of ``claim`` to get ``claim``.

        A condition ``B t ⟶ claim`` (as in ``∀i. i < n ⟶ P i``) is discharged by a fact.
        """
        if not f.prop.is_forall():
            return None
        T = f.prop.arg.var_T
        todo = [claim]
        while todo:
            t = todo.pop()
            if t.is_comb():
                todo += [t.fun, t.arg]
            elif t.is_abs():
                todo.append(t.body)
            try:
                ok = t.get_type() == T
            except Exception:
                ok = False
            if ok and not t.is_abs():
                cand = f.forall_elim(t)
                if cand.prop == claim:
                    return cand
                if cand.prop.is_implies() and cand.prop.arg == claim:
                    for g in facts:
                        if g.prop == cand.prop.arg1:
                            return cand.implies_elim(g)
        return None

    def lemma_name(self, e: ast.expr) -> str | None:
        """Lemma named by ``L.x``, ``lemmas.x`` or a bare name that is no variable."""
        if isinstance(e, ast.Attribute) and isinstance(e.value, ast.Name):
            return e.attr
        if isinstance(e, ast.Name) and e.id not in self.vars:
            return e.id
        return None

    def lemma(self, st: ast.stmt, e: ast.expr, where: str) -> str:
        name = self.lemma_name(e)
        if name is None:
            raise PyProofError(f"{self.loc(st)}: expected a lemma name in by(...), "
                               f"got `{ast.unparse(e)}`")
        if name in ORACLES and name not in RESOLVERS:
            raise PyProofError(f"{self.loc(st)}: oracle {name!r} is named explicitly but "
                               "oracle steps are not implemented in this prototype")
        try:
            theory.get_theorem(name)
        except Exception:
            names = list(theory.thy.get_data("theorems"))
            near = difflib.get_close_matches(name, names, n=3)
            raise PyProofError(f"{where}\n  unknown lemma {name!r}; nearest: "
                               f"{', '.join(near) or '(none)'}") from None
        return name

    def rewrite_link(self, st: ast.Assert, lhs: Term, rhs: Term, rs: list[ast.expr],
                     k: int, where: str) -> ProofTerm:
        """Prove ``lhs == rhs`` by rewriting ``lhs`` with each reason (lemma or equation
        fact) in turn."""
        link = ProofTerm.reflexive(lhs)
        for r in rs:
            if isinstance(r, ast.Name) and r.id in self.names:
                eq, name = self.names[r.id], r.id
            else:
                name = self.lemma(st, r, where)
                eq = ProofTerm.theorem(name)
            cv = conv.then_conv(conv.top_sweep_conv(conv.rewr_conv(eq)), conv.beta_norm_conv())
            try:
                link = link.transitive(cv.get_proof_term(link.rhs))
            except Exception:
                raise PyProofError(f"{where}\n  link {k}: {name} does not rewrite "
                                   f"{link.rhs}") from None
        if link.rhs != rhs:
            raise PyProofError(f"{where}\n  link {k}: rewriting {lhs} with "
                               f"{', '.join(ast.unparse(r) for r in rs)} gives {link.rhs}, "
                               f"not {rhs}")
        return link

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
            raise PyProofError(f"{where}\n  link {k}: no transitivity lemma registered for "
                               f"`{rel1}` then `{rel2}` on {T}; see register_transitivity")
        pt = logic.apply_theorem(lemma, acc, link)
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
        terms = [self.term(x) for x in [cmp.left, *cmp.comparators]]
        reasons = self.reasons(st)
        if len(reasons) != len(terms) - 1:
            raise PyProofError(f"{where}\n  {len(terms) - 1} links but {len(reasons)} reasons "
                               "in by(...)")
        facts = list(self.scope_facts)
        pt: ProofTerm | None = None
        rel = "=="
        for k, (lhs, rhs, op, rs) in enumerate(zip(terms, terms[1:], cmp.ops, reasons),
                                               start=1):
            lrel = _REL[type(op)]
            if lrel == "==":
                link = self.rewrite_link(st, lhs, rhs, rs, k, where)
            else:
                link = self.justify(st, self.relation(lrel, lhs, rhs), facts, rs)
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

    def justify(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                args: list[ast.expr] | None = None) -> ProofTerm:
        """Prove ``claim`` from ``by(...)`` of ``st``, or from ``args`` (one chain link)."""
        where = f"{self.loc(st)}: cannot show `{ast.unparse(st.test)}`"
        scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
        msg = st.msg
        if args is None and isinstance(msg, ast.Call):
            for kw in msg.keywords:
                if kw.arg == "witness":
                    return self.exists_intro(st, claim, facts, kw.value, where)
        if args is not None:
            by_args = args
        elif msg is None:
            for f in facts:
                if f.prop == claim:
                    return f
            raise PyProofError(f"{where}\n  no `by(...)` given and the claim is not a fact in "
                               f"scope.\n  claim: {claim}\n  facts in scope:\n{scope}")
        else:
            if not (isinstance(msg, ast.Call) and isinstance(msg.func, ast.Name)
                    and msg.func.id == "by"):
                raise PyProofError(f"{self.loc(st)}: the justification must look like by(...)")
            by_args = list(msg.args)
        cited = [self.names[a.id] for a in by_args
                 if isinstance(a, ast.Name) and a.id in self.names]
        lemma_args = [a for a in by_args
                      if not (isinstance(a, ast.Name) and a.id in self.names)]
        if len(lemma_args) > 1:
            raise PyProofError(f"{self.loc(st)}: by(...) takes at most one lemma besides facts")
        if not lemma_args:  # only facts: the claim is one of them, or an instance of a ∀ fact
            for f in cited:
                got = f if f.prop == claim else self.instantiate(f, claim, facts)
                if got is not None:
                    return got
            raise PyProofError(f"{where}\n  none of the cited facts "
                               f"({', '.join(str(f.prop) for f in cited) or 'none'}) is the "
                               f"claim or a ∀ instance of it\n  facts in scope:\n{scope}")
        head = self.lemma_name(lemma_args[0])
        if head in RESOLVERS:
            res = RESOLVERS[head]
            pt = res.fn(self, st, claim, cited, facts)
            if pt.prop != claim:
                raise PyProofError(f"{where}\n  {head} proved {pt.prop} instead")
            if res.oracle:
                self.oracles.add(head)
            return pt
        lemma = self.lemma(st, lemma_args[0], where)
        facts = cited + [f for f in facts if all(f is not c for c in cited)]  # cited first
        th = theory.get_theorem(lemma)
        premises, concl = th.prop.strip_implies()
        try:
            inst = matcher.first_order_match(concl, claim)
        except matcher.MatchException:
            raise PyProofError(f"{where}\n  tried {lemma}: {th.prop}\n  its conclusion "
                               f"{concl} does not match the claim {claim}") from None
        fail: dict[str, Any] = {"depth": -1, "pat": None}
        chosen = self.find_premises(premises, facts, inst, 0, fail)
        if chosen is None:
            raise PyProofError(f"{where}\n  tried {lemma}: {th.prop}\n  no fact in scope "
                               f"matches premise {fail['depth'] + 1} of {len(premises)}: "
                               f"{fail['pat']}\n  facts in scope:\n{scope}")
        pt = logic.apply_theorem(lemma, *chosen, concl=claim)
        if pt.prop != claim:
            raise PyProofError(f"{where}\n  {lemma} gives {pt.prop} instead")
        return pt

    def find_premises(self, pats: list[Term], facts: list[ProofTerm], inst: Any,
                      depth: int, fail: dict[str, Any]) -> list[ProofTerm] | None:
        """Backtracking search: match each premise against some fact in scope.

        ``fail`` records the deepest premise that no fact matched, as instantiated so far.
        """
        if not pats:
            return []
        for f in facts:
            try:
                inst2 = matcher.first_order_match(pats[0], f.prop, inst)
            except matcher.MatchException:
                continue
            rest = self.find_premises(pats[1:], facts, inst2, depth + 1, fail)
            if rest is not None:
                return [f] + rest
        if depth > fail["depth"]:
            fail["depth"], fail["pat"] = depth, pats[0].subst(inst)
        return None
