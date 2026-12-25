"""Steps written as bindings: ``k: P = reason``, ``k = L.lemma(h)`` and ``return reason``.

A proof step is a fact with a name, a statement and a reason, the way a local variable
has a name, a type and a value::

    lt: x < y = L.real_lt_le(ne)     # name: statement = reason
    lt = L.real_lt_le(ne)            # statement left out: the lemma applied to ne gives it
    pos: 0 < e / 2                   # reason left out: found among the facts in scope
    return L.iffI(fwd, back)         # the statement being shown, by this reason

Each form is read into the ``assert P, by(...)`` step it abbreviates, so the search, the
solvers and the error messages are the ones an ``assert`` gets. A reason is ``by(...)`` as
after an ``assert``, or what would stand inside it: a lemma, a solver (``auto``), a named
fact, a tuple of them, or a lemma applied to arguments.

Arguments of a lemma are of two kinds, as in ``L.lemma(u, v, h1, h2)``: *values* fill
its variables in order (``L.le_add(m, n)``), *facts* are its premises (a named fact, a
call of the theorem being proved, another lemma applied to facts, or a proposition that is
a fact in scope). A proposition is taken as a premise only when every positional argument
is a fact; otherwise it is a value (``L.disjI1(x < y, x == y)`` fills ``A`` and ``B``).
Premises that are not given are searched among the facts in scope.
"""

from __future__ import annotations

import ast
import copy
from itertools import combinations, permutations
from typing import Any, Iterator

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Inst, Term
from holpy.kernel.type import BoolType
from holpy.logic import matcher
from holpy.pyproof import session
from holpy.pyproof.discharge import DEPTH
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import RESOLVERS
from holpy.pyproof.rules import as_rule, beta, beta_pt
from holpy.pyproof.scoping import split_facts

#: Callables that are part of the reason syntax, never lemmas applied to arguments.
_NOT_LEMMAS = {"by", "chain", "inv", "induct", "choose", "all", "any", "implies"}


class _Bindings:
    """Mixin of the compiler: the binding forms of a step."""

    names: dict[str, ProofTerm]
    vars: dict[str, Any]
    name: str
    _hidden = 0

    # --- recognising the forms ---------------------------------------------------------

    def is_lemma_call(self, e: ast.expr) -> bool:
        """``L.x(...)``, ``Struct.x(...)`` or ``thm(...)`` for a theorem ``thm``: a lemma
        applied to arguments (not a term such as ``f(x)``)."""
        if not isinstance(e, ast.Call) or self.is_self_call(e):  # type: ignore[attr-defined]
            return False
        f = e.func
        if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name):
            if f.value.id in ("L", "lemmas"):
                return True
            name = self.lemma_name(f)  # type: ignore[attr-defined]
            return name is not None and self._is_theorem(name)
        if isinstance(f, ast.Name):
            if (f.id in _NOT_LEMMAS or f.id in self.vars or f.id in RESOLVERS
                    or f.id in self.locals):  # type: ignore[attr-defined]
                return False
            return self._is_theorem(f.id)
        return False

    def _is_theorem(self, name: str) -> bool:
        if name in self.aliases or name in self.local_lemmas or name in self.cited:  # type: ignore[attr-defined]
            return True
        ns = self.namespace  # type: ignore[attr-defined]
        if ns is not None:
            from holpy.pyproof.api import LazyTheorem  # circular at import time
            if isinstance(ns.get(name), LazyTheorem):
                return True
        return theory.thy.has_theorem(name) and not theory.thy.has_term_sig(name)

    def needs_statement(self, st: ast.Assign) -> str | None:
        """``k = auto``, ``k = L.lemma``, ``k = by(...)``: a reason without a statement.
        Only a theorem applied to arguments determines its own statement."""
        v = st.value
        is_by = (isinstance(v, ast.Call) and isinstance(v.func, ast.Name)
                 and (v.func.id == "by" or v.func.id in RESOLVERS))
        if isinstance(v, ast.Call) and not is_by:
            return None
        if not (is_by or isinstance(v, (ast.Tuple, ast.Attribute))
                or (isinstance(v, ast.Name) and (v.id in RESOLVERS or v.id in self.names
                                                 or self._is_theorem(v.id)))):
            return None
        k = ast.unparse(st.targets[0])
        return (f"{self.loc(st)}: `{ast.unparse(st)}` gives a reason but no statement; "  # type: ignore[attr-defined]
                f"write `{k}: <statement> = {ast.unparse(v)}`. The statement can be left "
                f"out only for a theorem applied to facts, `{k} = L.lemma(h1, h2)`, which "
                "says what it concludes")

    def is_fact_arg(self, a: ast.expr) -> bool:
        """An argument that can only be a premise."""
        return ((isinstance(a, ast.Name) and a.id in self.names)
                or self.is_self_call(a) or self.is_lemma_call(a)  # type: ignore[attr-defined]
                or self.is_fact_instance(a) or self.is_chain_call(a))

    # --- chain((a <= b, r1), (... == c, r2)) ---------------------------------------------

    def is_chain_call(self, a: ast.expr) -> bool:
        """``chain(...)`` with pairs, or with no other meaning of the name ``chain``."""
        if not (isinstance(a, ast.Call) and isinstance(a.func, ast.Name) and a.func.id == "chain"):
            return False
        return any(isinstance(p, ast.Tuple) for p in a.args) or not (
            "chain" in self.vars or "chain" in self.names
            or "chain" in self.locals  # type: ignore[attr-defined]
            or theory.thy.has_term_sig("chain"))

    def chain_step(self, call: ast.Call) -> ast.Assert:
        """``chain((a <= b, r1), (... == c, r2))`` as the step ``assert a <= b == c, by(r1, r2)``;
        ``...`` is the right side of the pair before it."""
        def bad(node: ast.AST, why: str) -> PyProofError:
            return PyProofError(f"{self.loc(node)}: `{ast.unparse(node)}`: {why}")  # type: ignore[attr-defined]
        if not call.args or call.keywords:
            raise bad(call, "chain takes pairs, `chain((a <= b, reason), (... == c, reason))`")
        left: ast.expr | None = None
        ops: list[ast.cmpop] = []
        rights: list[ast.expr] = []
        reasons: list[ast.expr] = []
        for pair in call.args:
            if not (isinstance(pair, ast.Tuple) and len(pair.elts) == 2):
                raise bad(pair, "each step of a chain is a pair, `(... == c, reason)`; several "
                                "reasons for one step go in a tuple, `(... == c, (L.x, L.y))`")
            claim, reason = pair.elts
            if not (isinstance(claim, ast.Compare) and len(claim.ops) == 1):
                raise bad(claim, "a step of a chain is one comparison, `a <= b` or `... <= b`")
            dots = isinstance(claim.left, ast.Constant) and claim.left.value is ...
            if left is None:
                if dots:
                    raise bad(claim, "`...` stands for the right side of the step before, and "
                                     "this is the first step")
                left = claim.left
            elif not dots and ast.dump(claim.left) != ast.dump(rights[-1]):
                raise bad(claim, "a step continues from the right side of the step before, "
                                 f"`{ast.unparse(rights[-1])}`; write `...` for it")
            ops.append(claim.ops[0])
            rights.append(claim.comparators[0])
            if (isinstance(reason, ast.Call) and isinstance(reason.func, ast.Name)
                    and reason.func.id == "by"):
                if reason.keywords or not reason.args:
                    raise bad(reason, "in a chain give the reason itself: a lemma, a fact, a solver")
                reason = reason.args[0] if len(reason.args) == 1 else ast.copy_location(
                    ast.Tuple(elts=reason.args, ctx=ast.Load()), reason)
            reasons.append(reason)
        assert left is not None
        test = ast.copy_location(ast.Compare(left=left, ops=ops, comparators=rights), call)
        test.links = list(call.args)  # type: ignore[attr-defined]  # errors point at the pair
        by = ast.copy_location(ast.Call(func=ast.Name(id="by", ctx=ast.Load()), args=reasons,
                                        keywords=[]), call)
        return ast.copy_location(ast.Assert(test=test, msg=by), call)

    def chain_fact(self, call: ast.Call, facts: list[ProofTerm]) -> ProofTerm:
        assumed = list(dict.fromkeys(h for f in facts for h in f.hyps))
        return self.step(self.chain_step(call), facts, assumed)  # type: ignore[attr-defined]

    def is_fact_instance(self, a: ast.expr) -> bool:
        """``near(n)`` for a named fact ``near: ∀n. ...``."""
        return (isinstance(a, ast.Call) and isinstance(a.func, ast.Name)
                and a.func.id in self.names and not a.keywords)

    def states_fact(self, a: ast.expr) -> bool:
        """Does the reason ``a`` say by itself which fact it gives?"""
        return self.is_fact_arg(a) or self.is_inline_fact(a)  # type: ignore[attr-defined]

    def stated_fact(self, st: ast.stmt, a: ast.expr, facts: list[ProofTerm]) -> ProofTerm:
        """The fact given by a reason that states it: a named fact, ``near(n)``, ``L.x(h)``, a
        self-call, or a proposition that is a fact in scope."""
        if isinstance(a, ast.Name) and a.id in self.names:
            return self.names[a.id]
        if self.is_chain_call(a):
            return self.chain_fact(a, facts)  # type: ignore[arg-type]
        if self.is_self_call(a):  # type: ignore[attr-defined]
            return self.self_fact(a, facts)  # type: ignore[attr-defined]
        if self.is_lemma_call(a) or self.is_fact_instance(a):
            return self.infer(st, a, facts)
        where = f"{self.loc(st)}: `{ast.unparse(a)}`"  # type: ignore[attr-defined]
        return self.inline_fact(st, a, facts, where)  # type: ignore[attr-defined]

    def split_args(self, call: ast.Call, facts: list[ProofTerm]
                   ) -> tuple[ast.expr, list[ast.expr]]:
        """``L.x(u, h, v)`` as (``L.x(u, v)`` or ``L.x``, [``h``]): values and premises."""
        def in_scope(a: ast.expr) -> bool:
            if not self.is_inline_fact(a):  # type: ignore[attr-defined]
                return False
            try:
                prop = self.term(a)  # type: ignore[attr-defined]
            except PyProofError:
                return False
            return any(f.prop == prop for f in facts)
        where = f"{self.loc(call)}: `{ast.unparse(call)}`"  # type: ignore[attr-defined]
        call, given = self.hyp_kwargs(call, call, facts, where)
        expected = self.hyp_expected(call) if given else {}
        for name, entry in given.items():  # thm(u, h=fact): the fact must state h at u
            if name in expected and beta(entry[0].prop) != expected[name]:
                raise PyProofError(self.misfit(call, name, expected[name], entry, where))
        only_facts = all(self.is_fact_arg(a) or in_scope(a) for a in call.args) and (
            bool(call.args) or not given)
        prem = [a for a in call.args if self.is_fact_arg(a) or only_facts]
        prem += [self.hide(entry[0], call) for entry in given.values()]
        vals = [a for a in call.args if not (self.is_fact_arg(a) or only_facts)]
        if not vals and not call.keywords:
            return call.func, prem
        inst = copy.copy(call)
        inst.args = vals
        return inst, prem

    # --- reasons -----------------------------------------------------------------------

    def hide(self, pt: ProofTerm, at: ast.expr) -> ast.Name:
        """A name for the fact of a nested lemma call, for the step that uses it."""
        _Bindings._hidden += 1
        n = f"<{ast.unparse(at)}>#{_Bindings._hidden}"
        self.names[n] = pt
        return ast.copy_location(ast.Name(id=n, ctx=ast.Load()), at)

    def premise_exprs(self, st: ast.stmt, prem: list[ast.expr], facts: list[ProofTerm]
                      ) -> list[ast.expr]:
        """Premises as ``by(...)`` arguments: a nested lemma call is proved first."""
        return [self.hide(self.stated_fact(st, a, facts), a)
                if self.is_lemma_call(a) or self.is_chain_call(a) or self.is_fact_instance(a)
                else a for a in prem]

    def is_solver_call(self, a: ast.expr) -> bool:
        """``linarith(h1, h2)``: a solver and the facts it is to use."""
        return (isinstance(a, ast.Call) and isinstance(a.func, ast.Name)
                and a.func.id in RESOLVERS and a.func.id not in self.vars
                and a.func.id not in self.locals)  # type: ignore[attr-defined]

    def flat_reason(self, st: ast.stmt, a: ast.expr, facts: list[ProofTerm]) -> list[ast.expr]:
        """One reason as the ``by(...)`` arguments it stands for: ``L.x(h)`` is the lemma with
        its premise cited, ``linarith(h)`` the solver with its facts."""
        if self.is_solver_call(a):
            assert isinstance(a, ast.Call)
            if a.keywords:
                raise PyProofError(f"{self.loc(st)}: `{ast.unparse(a)}`: a solver takes facts, "  # type: ignore[attr-defined]
                                   "by position")
            return self.solver_args(st, [a.func, *a.args], facts)
        if self.is_chain_call(a):
            return self.premise_exprs(st, [a], facts)
        if self.is_lemma_call(a) and not self.rewrites(st, a):
            head, prem = self.split_args(a, facts)  # type: ignore[arg-type]
            return [head, *self.premise_exprs(st, prem, facts)]
        return [a]

    def solver_args(self, st: ast.stmt, args: list[ast.expr], facts: list[ProofTerm]
                    ) -> list[ast.expr]:
        """``[linarith, near(n), L.x(h)]``: after a solver, applied facts and lemmas are
        facts of their own, proved first."""
        if not (args and isinstance(args[0], ast.Name) and args[0].id in RESOLVERS):
            return args
        for a in args[1:]:  # a misspelt fact, before the solver sees a stray lemma
            if (isinstance(a, ast.Name) and a.id not in self.names and a.id not in self.vars
                    and a.id not in self.locals and a.id not in RESOLVERS  # type: ignore[attr-defined]
                    and not self._is_theorem(a.id)
                    and not theory.thy.has_term_sig(a.id)):
                raise PyProofError(f"{self.loc(st)}: {self.unknown_reason(a.id)}")  # type: ignore[attr-defined]
        return args[:1] + self.premise_exprs(st, args[1:], facts)

    def by_call(self, st: ast.stmt, value: ast.expr | None, facts: list[ProofTerm],
                chain: bool = False) -> ast.expr | None:
        """The reason ``value`` as the ``by(...)`` call an assert would carry. In a chain
        each argument is the reason of one link and stays one argument."""
        if value is None:
            return None
        if (isinstance(value, ast.Call) and isinstance(value.func, ast.Name)
                and value.func.id == "by"):
            args: list[ast.expr] = []
            if chain:
                for a in value.args:
                    link = self.solver_args(st, list(a.elts), facts) if isinstance(
                        a, ast.Tuple) else self.flat_reason(st, a, facts)
                    args.append(link[0] if len(link) == 1 else ast.copy_location(
                        ast.Tuple(elts=link, ctx=ast.Load()), a))
            else:
                given = self.solver_args(st, list(value.args), facts)
                for a in given:
                    args += self.flat_reason(st, a, facts)
            out = copy.copy(value)
            out.args = args
            return out
        if isinstance(value, ast.Tuple):
            args = list(value.elts)
        elif self.is_lemma_call(value):
            head, prem = self.split_args(value, facts)  # type: ignore[arg-type]
            args = [head, *self.premise_exprs(st, prem, facts)]
            if not prem:  # thm(u, v) alone: find its named hypotheses now, so that a
                args += self.found_hyps(value, facts)  # missing one is reported by name
        else:
            args = self.flat_reason(st, value, facts)
        return ast.copy_location(
            ast.Call(func=ast.Name(id="by", ctx=ast.Load()), args=args, keywords=[]), value)

    def rewrites(self, st: ast.stmt, e: ast.expr) -> bool:
        """Is the lemma call an equation used for rewriting (``L.add_comm(a, b)``)? Those
        keep their values and are not split into lemma and premises."""
        return not any(self.is_fact_arg(a) for a in e.args)  # type: ignore[attr-defined]

    @staticmethod
    def is_chain(test: ast.expr) -> bool:
        return isinstance(test, ast.Compare) and len(test.ops) > 1

    def as_assert(self, st: ast.stmt, test: ast.expr, value: ast.expr | None,
                  facts: list[ProofTerm]) -> ast.Assert:
        node = ast.Assert(test=test, msg=self.by_call(st, value, facts, self.is_chain(test)))
        return ast.copy_location(node, st)

    def binding(self, st: ast.AnnAssign, facts: list[ProofTerm], assumed: list[Term]
                ) -> ProofTerm:
        """``k: P = reason`` (``k: P`` when ``P`` follows from the facts in scope)."""
        if not isinstance(st.target, ast.Name):
            raise PyProofError(f"{self.loc(st)}: a step is `name: statement = reason`; "  # type: ignore[attr-defined]
                               f"`{ast.unparse(st.target)}` is not a name")
        before = dict(self.names)
        try:
            pt = self.step(self.as_assert(st, st.annotation, st.value, facts),  # type: ignore[attr-defined]
                           facts, assumed)
        finally:
            self.drop_hidden(before)
        if st.target.id != "_":
            self.names[st.target.id] = pt
        return pt

    def drop_hidden(self, before: dict[str, ProofTerm]) -> None:
        for n in [n for n in self.names if n.startswith("<") and n not in before]:
            del self.names[n]

    def returned(self, st: ast.Return, goal: Term | None, facts: list[ProofTerm],
                 assumed: list[Term]) -> ProofTerm:
        """``return reason``: the statement this block has to show, by ``reason``."""
        if goal is None:
            raise PyProofError(
                f"{self.loc(st)}: `return` gives the proof of the statement being shown, so "  # type: ignore[attr-defined]
                "it ends the theorem, a `match` case, or a branch of an `if/else` that ends "
                "one. Inside `if A:` or `for`, end the block with a step instead: its last "
                "fact is what the block hands back")
        v = st.value
        if isinstance(v, ast.Name) and v.id in self.names and self.names[v.id].prop == goal:
            return self.names[v.id]
        node = getattr(self, "show_node", None)  # errors quote show(...) as written
        text = ast.unparse(node) if goal is self.theorem_goal and node is not None else str(goal)  # type: ignore[attr-defined]
        shown = ast.copy_location(ast.Name(id=text, ctx=ast.Load()), st)
        before = dict(self.names)
        try:
            node = self.as_assert(st, shown, v, facts)
            return self.step(node, facts, assumed, claim=goal)  # type: ignore[attr-defined]
        finally:
            self.drop_hidden(before)

    # --- the statement left out --------------------------------------------------------

    def infer(self, st: ast.stmt, call: ast.expr, facts: list[ProofTerm]) -> ProofTerm:
        """``L.lemma(h1, h2)``: the lemma applied to these facts; what it concludes is the
        statement. Without facts among the arguments it is the instance ``L.lemma(u, v)``
        with its premises discharged from the facts in scope."""
        assert isinstance(call, ast.Call)
        where = f"{self.loc(st)}: `{ast.unparse(call)}`"  # type: ignore[attr-defined]
        head, prem = self.split_args(call, facts)
        if not prem:
            return self.instance_fact(st, call, facts, where)  # type: ignore[attr-defined]
        cited = [self.stated_fact(st, a, facts) for a in prem]
        _, base = self.reason_pt(st, head, where)  # type: ignore[attr-defined]
        given = [beta_pt(f) for f in cited]
        pt = self.forward(base, given, [beta_pt(f) for f in facts])
        if pt is None and (parts := split_facts(facts)):
            pt = self.forward(base, given, [beta_pt(f) for f in facts + parts])
        hint = (f"\n  write the statement: `name: <statement> = {ast.unparse(call)}`")
        if pt is None:
            shown = "\n".join(f"    - {f.prop}" for f in cited)
            raise PyProofError(f"{where}\n  the lemma\n    {base.prop}\n  does not apply to "
                               f"the facts given:\n{shown}\n  (each fact given must be one "
                               "of its premises, and together they must fix the premises "
                               "left to the search among the facts in scope)"
                               + hint)
        if pt.prop.get_svars():
            unknown = ", ".join(str(v) for v in pt.prop.get_svars())
            raise PyProofError(f"{where}\n  the facts given do not fix {unknown} in what the "
                               f"lemma concludes:\n    {pt.prop}" + hint)
        return pt

    def forward(self, base: ProofTerm, cited: list[ProofTerm], facts: list[ProofTerm]
                ) -> ProofTerm | None:
        """Apply ``base`` to the cited facts as premises; the rest come from ``facts``."""
        for curry in (False, True):
            rule = as_rule(base, curry)
            if (not rule.pats and len(cited) == 1 and rule.concl.is_equals()
                    and rule.concl.arg1.get_type() == BoolType):
                for flip, side in ((False, rule.concl.arg1), (True, rule.concl.arg)):
                    try:  # A ⟷ B with the fact A gives B, and with B gives A
                        inst = matcher.first_order_match(side, cited[0].prop)
                    except matcher.MatchException:
                        continue
                    if any(v.name not in inst for v in rule.bound):
                        continue
                    eq = beta_pt(rule.apply(inst, []))
                    return (eq.symmetric() if flip else eq).equal_elim(cited[0])
            n = len(rule.pats)
            if len(cited) > n:
                continue
            for slots in self._slots(n, len(cited)):
                try:
                    inst = Inst()
                    for f, k in zip(cited, slots):
                        inst = matcher.first_order_match(beta(rule.pats[k].subst(inst)),
                                                         f.prop, inst)
                except matcher.MatchException:
                    continue
                rest = [k for k in range(n) if k not in slots]
                if any(beta(rule.pats[k].subst(inst)).get_svars() for k in rest):
                    continue  # the facts given must fix the premises that are searched
                fail: dict[str, Any] = {"depth": -1, "pat": None}
                found = self.find_premises([rule.pats[k] for k in rest], facts, inst, 0, fail)  # type: ignore[attr-defined]
                if found is None:
                    continue
                leaves: list[Any] = [None] * n
                for f, k in zip(cited, slots):
                    leaves[k] = f
                for f, k in zip(found[0], rest):
                    leaves[k] = f
                try:
                    return beta_pt(rule.apply(found[1], leaves))
                except Exception:
                    continue
        return None

    # --- hypotheses in the signature, and facts passed for them -------------------------

    def signature_hypotheses(self) -> list[tuple[str, ast.expr]]:
        """``def f(x: real, *, h: x <= y = auto)``: the parameters after ``*`` are the
        named hypotheses, in order. A call may pass a fact for one, ``f(u, h=fact)``, or
        leave it out; the default ``auto`` only says so and may be omitted."""
        a = self.tree.args  # type: ignore[attr-defined]
        out = []
        for arg, default in zip(a.kwonlyargs, a.kw_defaults):
            if arg.annotation is None:
                raise PyProofError(f"{self.loc(arg)}: the hypothesis {arg.arg!r} needs its "  # type: ignore[attr-defined]
                                   f"statement: `{arg.arg}: <statement>`")
            if default is not None and not (isinstance(default, ast.Name)
                                            and default.id == "auto"):
                raise PyProofError(f"{self.loc(arg)}: the default of a hypothesis can only be "  # type: ignore[attr-defined]
                                   "`auto` (a call that leaves it out has it found among the "
                                   f"facts in scope), not `{ast.unparse(default)}`")
            out.append((arg.arg, arg.annotation))
        return out

    def callee_hyps(self, st: ast.AST, call: ast.Call) -> tuple[dict[str, Term], list[Any]]:
        """The named hypotheses of the theorem being called, and its parameters."""
        if self.is_self_call(call):  # type: ignore[attr-defined]
            return getattr(self, "hyp_terms", {}), getattr(self, "param_vars", [])
        name = self.lemma_name(call.func)  # type: ignore[attr-defined]
        if name is None or not self._is_theorem(name):
            return {}, []
        try:
            name = self.lemma(st, call.func, f"{self.loc(call)}: `{ast.unparse(call)}`")  # type: ignore[attr-defined]
        except PyProofError:
            return {}, []
        ct = self.cited.get(name)  # type: ignore[attr-defined]
        if ct is None and session.ACTIVE is not None:
            ct = session.ACTIVE.by_name.get(name)
        return dict(getattr(ct, "hyps", None) or {}), list(getattr(ct, "params", None) or [])

    def hyp_kwargs(self, st: ast.AST, call: ast.Call, facts: list[ProofTerm], where: str
                   ) -> tuple[ast.Call, dict[str, list[Any]]]:
        """Split ``thm(u, v, h=fact)``: the call without the facts given for named
        hypotheses, and those facts by hypothesis name."""
        hyps, _ = self.callee_hyps(st, call)
        given: dict[str, list[Any]] = {}
        rest = []
        for kw in call.keywords:
            if kw.arg not in hyps:
                rest.append(kw)
                continue
            v = kw.value
            if isinstance(v, ast.Name) and v.id in self.names:
                pt = self.names[v.id]
            elif self.is_self_call(v):  # type: ignore[attr-defined]
                pt = self.self_fact(v, facts)  # type: ignore[attr-defined]
            elif self.is_lemma_call(v) or self.is_fact_instance(v):
                pt = self.infer(st, v, facts)  # type: ignore[arg-type]
            elif self.is_inline_fact(v):  # type: ignore[attr-defined]
                pt = self.inline_fact(st, v, facts, where)  # type: ignore[attr-defined]
            else:
                raise PyProofError(f"{where}\n  `{kw.arg}=` passes a fact for the hypothesis "
                                   f"`{kw.arg}`: {hyps[kw.arg]}\n  `{ast.unparse(v)}` is not a "
                                   f"fact (named facts in scope: {self.fact_names()})")
            given[kw.arg] = [pt, ast.unparse(v), False]
        if not given:
            return call, given
        plain = ast.copy_location(ast.Call(func=call.func, args=call.args, keywords=rest), call)
        return plain, given

    def found_hyps(self, call: ast.Call, facts: list[ProofTerm]) -> list[ast.expr]:
        _, params = self.callee_hyps(call, call)
        if not params or len(call.args) + len(call.keywords) != len(params):
            return []
        where = f"{self.loc(call)}: `{ast.unparse(call)}`"  # type: ignore[attr-defined]
        expected = self.hyp_expected(call)
        out: list[ast.expr] = []
        for want in expected.values():
            got = self.given_or_found(call, want, {}, expected, facts, where)
            if got is not None:
                out.append(self.hide(got, call))
        return out

    def fact_names(self) -> list[str]:
        return sorted(n for n in self.names if not n.startswith("<"))

    def hyp_expected(self, call: ast.Call) -> dict[str, Term]:
        """Each named hypothesis of the called theorem at the call's values."""
        hyps, params = self.callee_hyps(call, call)
        if not hyps:
            return {}
        names = [p.name for p in params]
        vals: dict[str, Term] = {}
        pairs = list(zip(names, call.args)) + [(kw.arg, kw.value) for kw in call.keywords
                                              if kw.arg in names]
        for n, e in pairs:
            if self.is_fact_arg(e):
                continue
            try:
                vals[n] = self.term(e)  # type: ignore[attr-defined]
            except Exception:
                continue
        inst = Inst()
        inst.var_inst = vals
        out = {}
        for n, t in hyps.items():
            try:
                out[n] = beta(t.subst(inst))
            except Exception:
                continue
        return out

    def given_or_found(self, call: ast.Call, prem: Term, given: dict[str, list[Any]],
                       expected: dict[str, Term], facts: list[ProofTerm], where: str
                       ) -> ProofTerm | None:
        """A premise of the called theorem: the fact given for it, else the search among
        the facts in scope. The two ways to fail are told apart."""
        want = beta(prem)
        for entry in given.values():
            if beta(entry[0].prop) == want:
                entry[2] = True
                return entry[0]
        name = next((n for n, t in expected.items() if t == want), None)
        if name is not None and name in given:
            raise PyProofError(self.misfit(call, name, want, given[name], where))
        got = self.discharge(prem, list(facts), DEPTH, [])  # type: ignore[attr-defined]
        if got is None and name is not None:
            scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
            fn = ast.unparse(call.func)
            tail = (f"  facts in scope:\n{scope}\n  prove it first, or pass the fact that "
                    f"states it: `{fn}(..., {name}=<fact>)`")
            if self.is_self_call(call):  # type: ignore[attr-defined]
                raise PyProofError(
                    f"{where}\n  the induction hypothesis needs {want}\n  that is the "
                    f"hypothesis `{name}` of {fn}, which was not given and could not be found "
                    f"among the facts in scope\n{tail}")
            raise PyProofError(
                f"{where}\n  the hypothesis `{name}` of {fn} was not given, and it could not "
                f"be found among the facts in scope\n    needed: {want}\n{tail}")
        return got

    @staticmethod
    def misfit(call: ast.Call, name: str, want: Term | None, entry: list[Any], where: str
               ) -> str:
        fn = ast.unparse(call.func)
        need = f"\n    needed: {want}" if want is not None else ""
        return (f"{where}\n  the fact given for the hypothesis `{name}` of {fn} does not state "
                f"it{need}\n    given:  {entry[0].prop}   (`{name}={entry[1]}`)\n  nothing "
                "else was tried: a fact that is passed is the one that is used")

    def all_given_fit(self, call: ast.Call, given: dict[str, list[Any]],
                      expected: dict[str, Term], where: str) -> None:
        """A fact given for a hypothesis that no premise used must still state it."""
        for name, entry in given.items():
            if entry[2]:
                continue
            want = expected.get(name)
            if want is None or beta(entry[0].prop) != want:
                raise PyProofError(self.misfit(call, name, want, entry, where))

    @staticmethod
    def _slots(n: int, k: int) -> Iterator[tuple[int, ...]]:
        """Which premises the ``k`` given facts fill: in order first, then any order."""
        seen = set()
        for c in combinations(range(n), k):
            seen.add(c)
            yield c
        if n <= 6:
            for p in permutations(range(n), k):
                if p not in seen:
                    yield p

    def hands_back(self, st: ast.If, name: str) -> bool:
        """A block's last name is kept after the block, except that a plain assignment
        (the 0.2.0 forms ``ih = thm(k)``, ``pm = L.x(u)``) does not replace a fact of that
        name from outside the block: sources written for 0.2.0 mean what they meant."""
        if name not in self.names or self.is_weak(name):  # type: ignore[attr-defined]
            return True
        tails = [st.body[-1]] + ([st.orelse[-1]] if st.orelse else [])
        while any(isinstance(t, ast.If) for t in tails):
            tails = [u for t in tails for u in (
                [t.body[-1]] + ([t.orelse[-1]] if t.orelse else [])
                if isinstance(t, ast.If) else [t])]
        return all(isinstance(t, ast.AnnAssign) for t in tails)

    @staticmethod
    def tail_name(body: list[ast.stmt]) -> str | None:
        """The name the last step of a block binds: the block hands that fact back."""
        if not body:
            return None
        st = body[-1]
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
            return None if st.target.id == "_" else st.target.id
        if (isinstance(st, ast.Assign) and len(st.targets) == 1
                and isinstance(st.targets[0], ast.Name)):
            return st.targets[0].id
        if isinstance(st, ast.Assert) and isinstance(st.msg, ast.Call):
            for kw in st.msg.keywords:  # assert P, by(..., name="k") names its fact too
                if kw.arg == "name" and isinstance(kw.value, ast.Constant):
                    return str(kw.value.value)
        if isinstance(st, ast.If) and st.orelse and not (
                len(st.orelse) == 1 and isinstance(st.orelse[0], ast.If)
                and st.orelse[0].col_offset == st.col_offset
                and not st.orelse[0].orelse):  # not `if A: .. elif B: ..`
            a, b = _Bindings.tail_name(st.body), _Bindings.tail_name(st.orelse)
            return a if a == b else None
        return None
