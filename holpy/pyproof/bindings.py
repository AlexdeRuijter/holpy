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
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import RESOLVERS
from holpy.pyproof.rules import as_rule, beta, beta_pt

#: Callables that are part of the reason syntax, never lemmas applied to arguments.
_NOT_LEMMAS = {"by", "inv", "induct", "choose", "all", "any", "implies"}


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
            if f.id in _NOT_LEMMAS or f.id in self.vars or f.id in RESOLVERS:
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
                or self.is_self_call(a) or self.is_lemma_call(a))  # type: ignore[attr-defined]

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
        only_facts = all(self.is_fact_arg(a) or in_scope(a) for a in call.args)
        prem = [a for a in call.args if self.is_fact_arg(a) or only_facts]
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
        return [self.hide(self.infer(st, a, facts), a) if self.is_lemma_call(a) else a
                for a in prem]

    def by_call(self, st: ast.stmt, value: ast.expr | None, facts: list[ProofTerm]
                ) -> ast.expr | None:
        """The reason ``value`` as the ``by(...)`` call an assert would carry."""
        if value is None:
            return None
        if (isinstance(value, ast.Call) and isinstance(value.func, ast.Name)
                and value.func.id == "by"):
            args: list[ast.expr] = []
            for a in value.args:  # by(L.x(h)): the lemma with its premise cited
                if self.is_lemma_call(a) and not self.rewrites(st, a):
                    head, prem = self.split_args(a, facts)  # type: ignore[arg-type]
                    args += [head, *self.premise_exprs(st, prem, facts)]
                else:
                    args.append(a)
            out = copy.copy(value)
            out.args = args
            return out
        if isinstance(value, ast.Tuple):
            args = list(value.elts)
        elif self.is_lemma_call(value):
            head, prem = self.split_args(value, facts)  # type: ignore[arg-type]
            args = [head, *self.premise_exprs(st, prem, facts)]
        else:
            args = [value]
        return ast.copy_location(
            ast.Call(func=ast.Name(id="by", ctx=ast.Load()), args=args, keywords=[]), value)

    def rewrites(self, st: ast.stmt, e: ast.expr) -> bool:
        """Is the lemma call an equation used for rewriting (``L.add_comm(a, b)``)? Those
        keep their values and are not split into lemma and premises."""
        return not any(self.is_fact_arg(a) for a in e.args)  # type: ignore[attr-defined]

    def as_assert(self, st: ast.stmt, test: ast.expr, value: ast.expr | None,
                  facts: list[ProofTerm]) -> ast.Assert:
        node = ast.Assert(test=test, msg=self.by_call(st, value, facts))
        return ast.copy_location(node, st)

    def binding(self, st: ast.AnnAssign, facts: list[ProofTerm], assumed: list[Term]
                ) -> ProofTerm:
        """``k: P = reason`` (``k: P`` when ``P`` follows from the facts in scope)."""
        if not isinstance(st.target, ast.Name):
            raise PyProofError(f"{self.loc(st)}: a step is `name: statement = reason`; "  # type: ignore[attr-defined]
                               f"`{ast.unparse(st.target)}` is not a name")
        if st.target.id in self.vars:
            raise PyProofError(f"{self.loc(st)}: `{st.target.id}` is a variable of the "  # type: ignore[attr-defined]
                               "theorem, so it cannot name a step; pick another name")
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
        cited = []
        for a in prem:
            if self.is_lemma_call(a):
                cited.append(self.infer(st, a, facts))
            elif isinstance(a, ast.Name):
                cited.append(self.names[a.id])
            elif self.is_self_call(a):  # type: ignore[attr-defined]
                cited.append(self.self_fact(a, facts))  # type: ignore[attr-defined]
            else:
                cited.append(self.inline_fact(st, a, facts, where))  # type: ignore[attr-defined]
        _, base = self.reason_pt(st, head, where)  # type: ignore[attr-defined]
        pt = self.forward(base, [beta_pt(f) for f in cited], [beta_pt(f) for f in facts])
        hint = (f"\n  write the statement: `name: <statement> = {ast.unparse(call)}`")
        if pt is None:
            given = "\n".join(f"    - {f.prop}" for f in cited)
            raise PyProofError(f"{where}\n  the lemma\n    {base.prop}\n  does not apply to "
                               f"the facts given:\n{given}\n  (each fact given must be one "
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
        if name not in self.names:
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
                len(st.orelse) == 1 and isinstance(st.orelse[0], ast.If)):
            a, b = _Bindings.tail_name(st.body), _Bindings.tail_name(st.orelse)
            return a if a == b else None
        return None
