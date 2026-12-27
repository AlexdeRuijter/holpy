"""Rewriting with equations: lemmas, named facts, instances ``L.x(a, b)``.

An equation rewrites at any subterm, in either direction (the one that reaches the other
side of a chain link is kept); a *conditional* equation (``~(u = ereal_bot) ⟶ ...``)
discharges its conditions with the premise search (:mod:`discharge`). A step ``by(eq1,
..., r)`` on a claim that is not an equation rewrites the claim with the equations, then
closes the result with ``r`` (or a fact in scope).
"""

from __future__ import annotations

import ast
from collections.abc import Iterator
from typing import Any, Callable

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Inst, SVar, Term
from holpy.kernel import theory
from holpy.logic import conv, logic, matcher
from holpy.pyproof.discharge import DEPTH
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import RESOLVERS
from holpy.pyproof.rules import as_rule, beta, beta_pt
from holpy.util.name import get_variant_name


def subterms(t: Term) -> Iterator[Term]:
    """Subterms without loose bound variables, outermost and leftmost first."""
    yield t
    if t.is_comb():
        yield from subterms(t.fun)
        yield from subterms(t.arg)


def numeral_defs(T: Any) -> dict[Term, str]:
    """Library theorems ``n = t`` stating what a numeral ``n`` of type ``T`` is (such as
    ``ereal_one_def: 1 = ereal_real 0``), by numeral."""
    key = (id(theory.thy), str(T), len(theory.thy.get_data("theorems")))
    if key not in _NUMERAL_DEFS:
        found: dict[Term, str] = {}
        for name, th in theory.thy.get_data("theorems").items():
            p = th.prop
            if (name.endswith("_def") and p.is_equals() and p.arg1.is_number()
                    and p.arg1.get_type() == T and not p.arg.is_number()):
                found.setdefault(p.arg1, name)
        _NUMERAL_DEFS[key] = found
    return _NUMERAL_DEFS[key]


_NUMERAL_DEFS: dict[Any, dict[Term, str]] = {}


def numeral_hint(*terms: Term) -> str:
    """A note naming the definition of each numeral in ``terms`` that has one: lemma
    patterns match the defined form, not the numeral."""
    notes = []
    for t in terms:
        for sub in subterms(t):
            if sub.is_number() and not sub.get_type().is_tvar():
                name = numeral_defs(sub.get_type()).get(sub)
                note = f"`{sub}` (of type {sub.get_type()}) is defined by {name}"
                if name is not None and note not in notes:
                    notes.append(note)
    if not notes:
        return ""
    return ("\n  numerals: " + "; ".join(notes) + ". Lemma patterns match the defined form, "
            "not the numeral: unfold it first, e.g. by(L." + notes[0].split(" by ")[1]
            + ", ...)")


def congruence(claim: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """``claim`` from the equations among ``facts`` as they stand, by equational reasoning
    (transitivity, ``f a = f b`` from ``a = b``), or from another fact that they take to it."""
    eqs = [beta_pt(f) for f in facts if f.prop.is_equals()]
    if not eqs:
        return None
    rest = [] if claim.is_equals() else [f for f in facts if not f.prop.is_equals()
                                         and f.prop.head == claim.head]
    for prevs in [eqs] if claim.is_equals() else [[*eqs, beta_pt(f)] for f in rest]:
        try:
            pt = ProofTerm("congruence", claim, prevs)
            if pt.prop == claim:
                return pt
        except Exception:
            continue
    return None


class rule_conv(conv.Conv):
    """Rewrite a term that an equation without conditions matches, with the instance that fits."""

    def __init__(self, pt: ProofTerm, backward: bool):
        self.rule, self.backward = as_rule(pt), backward
        eq = self.rule.concl
        self.side = eq.arg if backward else eq.arg1

    def get_proof_term(self, t: Term) -> ProofTerm:
        try:
            inst = matcher.first_order_match(self.side, t)
        except matcher.MatchException:
            raise conv.ConvException("rule_conv") from None
        if any(v.name not in inst for v in self.rule.bound):
            raise conv.ConvException("rule_conv")
        eq = beta_pt(self.rule.apply(inst, []))
        return eq.symmetric() if self.backward else eq


def sweep(cv: conv.Conv, t: Term, used: set[str]) -> ProofTerm:
    """``t = t'`` by ``cv`` at the outermost terms it applies to, also under binders. ``used``
    are the names in hypotheses, which a bound variable must not take when it is opened."""
    try:
        return cv.get_proof_term(t)
    except conv.ConvException:
        pass
    if t.is_comb():
        return sweep(cv, t.fun, used).combination(sweep(cv, t.arg, used))
    if t.is_abs():
        v, body = t.dest_abs(get_variant_name(
            t.var_name, sorted(used | {x.name for x in t.get_vars()})))
        pt = sweep(cv, body, used | {v.name})
        return ProofTerm.reflexive(t) if pt.is_reflexive() else pt.abstraction(v)
    return ProofTerm.reflexive(t)


def under_binder(t: Term) -> Iterator[Term]:
    """The bodies of the abstractions in ``t``, each with a fresh variable for the bound one."""
    for sub in subterms(t):
        if sub.is_abs():
            body = sub.dest_abs(None)[1]
            yield body
            yield from under_binder(body)


class _Rewriting:
    """Mixin for the compiler."""

    def reason_pt(self, st: ast.stmt, e: ast.expr, where: str) -> tuple[str, ProofTerm]:
        """A named fact, a lemma, or an instance ``L.x(a, b)`` / ``L.x(u=a)`` of one; a named
        ∀ fact ``h(a, b)`` is instantiated at its leading binders."""
        if (isinstance(e, ast.Call) and isinstance(e.func, ast.Name)
                and e.func.id in self.names and not e.keywords):  # type: ignore[attr-defined]
            return ast.unparse(e), self.fact_instance(e, self.names[e.func.id], where)  # type: ignore[attr-defined]
        if isinstance(e, ast.Call) and not self.is_inv(e):  # type: ignore[attr-defined]
            name = self.lemma(st, e.func, where)  # type: ignore[attr-defined]
            pt = self.theorem_pt(name)  # type: ignore[attr-defined]
            types = {v.name: v.T for v in pt.prop.get_svars()}
            kw = {}
            for k in e.keywords:
                if k.arg is None:
                    continue
                kw[k.arg] = self.term_at(k.value, types.get(k.arg))  # type: ignore[attr-defined]
                if k.arg in types:
                    self.check_arg_type(k.value, kw[k.arg], types[k.arg], name, k.arg, where)
            if kw:
                pt = pt.substitution(Inst(**kw))
            params = self.theorem_params(name, pt)
            for i, a in enumerate(e.args):
                if pt.prop.is_forall():
                    T = pt.prop.arg.var_T
                    t = self.term_at(a, T)  # type: ignore[attr-defined]
                    self.check_arg_type(a, t, T, name, pt.prop.arg.var_name, where)
                    pt = pt.forall_elim(t)
                elif params is not None and i < len(params) and params[i].name in {
                        v.name for v in pt.prop.get_svars()}:
                    T = next(v.T for v in pt.prop.get_svars() if v.name == params[i].name)
                    t = self.term_at(a, T)  # type: ignore[attr-defined]
                    self.check_arg_type(a, t, T, name, params[i].name, where)
                    pt = pt.substitution(Inst(**{params[i].name: t}))
                else:
                    raise PyProofError(f"{where}\n  {name} has no more ∀ binders for "
                                       f"`{ast.unparse(a)}`: {pt.prop}")
            return ast.unparse(e), beta_pt(pt)
        if isinstance(e, ast.Name) and e.id in self.names:  # type: ignore[attr-defined]
            return e.id, self.names[e.id]  # type: ignore[attr-defined]
        name = self.lemma(st, e, where)  # type: ignore[attr-defined]
        return name, self.theorem_pt(name)  # type: ignore[attr-defined]

    @staticmethod
    def check_arg_type(a: ast.expr, t: Term, T: Any, name: str, var: str, where: str) -> None:
        """The argument ``a`` (read as ``t``) fills the variable ``var`` of type ``T``."""
        if T.get_stvars():
            try:
                T.match(t.get_type())
                return
            except Exception:
                pass
        elif t.get_type() == T:
            return
        raise PyProofError(f"{where}\n  the argument `{ast.unparse(a)}` has type "
                           f"{t.get_type()}, but {name}'s variable {var} has type {T}")
    def fact_instance(self, e: ast.Call, pt: ProofTerm, where: str) -> ProofTerm:
        """``h(a, b)`` for the named fact ``h: ∀x y. P x y``: ``P a b``."""
        h = ast.unparse(e.func)
        for a in e.args:
            if not pt.prop.is_forall():
                raise PyProofError(f"{where}\n  the fact {h} has no more ∀ binders for "
                                   f"`{ast.unparse(a)}`: {pt.prop}")
            T = pt.prop.arg.var_T
            t = self.term_at(a, T)  # type: ignore[attr-defined]
            if t.get_type() != T and T.get_stvars():
                try:
                    t = t.subst_type(t.get_type().match(T))
                except Exception:
                    pass
            if t.get_type() != T:
                raise PyProofError(f"{where}\n  the argument `{ast.unparse(a)}` has type "
                                   f"{t.get_type()}, but {h} quantifies "
                                   f"{pt.prop.arg.var_name} over {T}")
            pt = pt.forall_elim(t)
        return beta_pt(pt)

    def theorem_params(self, name: str, pt: ProofTerm) -> list[SVar] | None:
        """The schematic variables that positional arguments of ``name(a, b)`` fill, in
        order: a cited module theorem's parameters, else the statement's variables in order
        of appearance (positional arguments of a ``∀`` statement fill its binders instead)."""
        if pt.prop.is_forall():
            return None
        ct = self.cited.get(name)  # type: ignore[attr-defined]
        params = getattr(ct, "params", None)
        if params:
            return [SVar(v.name, v.T) for v in params]
        return list(pt.prop.get_svars())

    def is_equation(self, st: ast.stmt, e: ast.expr, where: str) -> bool:
        """Does the reason's conclusion (under ``∀`` and conditions) state an equation?"""
        if isinstance(e, ast.Name) and e.id in RESOLVERS:
            return False
        try:
            _, pt = self.reason_pt(st, e, where)
            return as_rule(pt, curry=True).concl.is_equals()
        except Exception:
            return False

    def rewrite_candidates(self, term: Term, pt: ProofTerm, backward: bool
                           ) -> Iterator[ProofTerm]:
        """``term = term'`` for each instance of the equation's left (right, if
        ``backward``) side found in ``term``, rewriting every occurrence of that instance;
        conditions are discharged, instances that need undischargeable ones are skipped."""
        rule = as_rule(pt, curry=True)
        if not rule.concl.is_equals():
            return
        side = rule.concl.arg if backward else rule.concl.arg1
        if backward and (side.is_svar() or side.is_var() or side.is_number()):
            return  # `t = x` or `t = 1` backwards would rewrite every x (every 1) to t
        seen: set[Term] = set()
        for sub in subterms(term):
            # an abstraction is rewritten only by an equation between abstractions (`f == g`
            # proved by extensionality, with both sides written as lambdas)
            if (sub.is_abs() and not side.is_abs()) or sub in seen:
                continue
            seen.add(sub)
            try:
                inst = matcher.first_order_match(side, sub)
            except matcher.MatchException:
                continue
            if any(v.name not in inst for v in rule.bound):
                continue
            facts = list(self.scope_facts)  # type: ignore[attr-defined]
            for p0 in rule.pats:  # variables only the conditions mention: bind them from a fact
                if beta(p0.subst(inst)).get_svars():
                    for f in facts:
                        try:
                            inst = matcher.first_order_match(p0, f.prop, inst)
                        except matcher.MatchException:
                            continue
                        break
            pats = [beta(p.subst(inst)) for p in rule.pats]
            if any(p.get_svars() for p in pats):
                continue
            pts = []
            for p in pats:
                d = self.discharge(p, facts, DEPTH, [])  # type: ignore[attr-defined]
                if d is None:
                    break
                pts.append(d)
            else:
                eq = beta_pt(rule.apply(inst, pts))
                if backward:
                    eq = eq.symmetric()
                if eq.prop.arg1 == eq.prop.arg:
                    continue
                cv = conv.then_conv(conv.top_sweep_conv(conv.rewr_conv(eq)),
                                    conv.beta_norm_conv())
                try:
                    res = cv.get_proof_term(term)
                except Exception:
                    continue
                if res.prop.arg != term:
                    yield res

    def rewrite_step(self, term: Term, pt: ProofTerm, backward: bool,
                     target: Term | None = None) -> ProofTerm | None:
        """The first candidate, or the one reaching ``target`` if there is one."""
        first = None
        for res in self.rewrite_candidates(term, pt, backward):
            if target is None or res.prop.arg == target:
                return res
            first = first or res
        if first is None or target is not None:
            res = self.rewrite_everywhere(term, pt, backward)
            if res is not None and (first is None or res.prop.arg == target):
                if self.under_binders:
                    return res
                self.binders_left = True
        return first

    def binders_last(self, attempt: Callable[[], ProofTerm]) -> ProofTerm:
        """``attempt()`` with equations used outside binders only and, if that fails and an
        equation fits under one, once more with those places rewritten too."""
        if self.under_binders is not None:  # part of a step that does this already
            return attempt()
        self.under_binders, self.binders_left = False, False
        try:
            return attempt()
        except PyProofError as err:
            if err.final or not self.binders_left:
                raise
            self.under_binders = True
            try:
                return attempt()
            except PyProofError:
                pass
            raise
        finally:
            self.under_binders = None

    @staticmethod
    def rewrite_everywhere(term: Term, pt: ProofTerm, backward: bool) -> ProofTerm | None:
        """``term = term'`` with every instance of an equation without conditions rewritten,
        also under ``λ``, ``∀`` and in the bodies of sums and sets."""
        rule = as_rule(pt)
        if rule.pats or not rule.concl.is_equals():
            return None
        side, other = rule.concl.arg1, rule.concl.arg
        if backward:
            side, other = other, side
        if side.is_svar() or side.is_number() or (backward and side.is_var()):
            return None
        if not set(other.get_svars()) <= set(side.get_svars()):
            return None  # the other side would be left with unknowns
        try:
            res = sweep(rule_conv(pt, backward), term, {v.name for h in pt.hyps
                                                        for v in h.get_vars()})
            res = res.on_rhs(conv.beta_norm_conv())
        except Exception:
            return None
        return res if res.prop.arg != term else None

    @staticmethod
    def binder_note(term: Term, pt: ProofTerm) -> str:
        """Why a conditional equation that fits only under a binder does not rewrite."""
        rule = as_rule(pt)
        if not rule.pats or not rule.concl.is_equals():
            return ""
        for body in under_binder(term):
            for sub in subterms(body):
                for side in (rule.concl.arg1, rule.concl.arg):
                    if side.is_svar() or side.is_var() or sub.is_abs():
                        continue
                    try:
                        matcher.first_order_match(side, sub)
                    except matcher.MatchException:
                        continue
                    return (f"\n  it fits `{sub}` under a binder, where an equation with a "
                            "condition is not used: prove the equation for one value in a "
                            "`for` block, where its condition can be shown")
        return ""

    def rewrite_with(self, lhs: Term, rhs: Term | None, eqs: list[tuple[str, ProofTerm]],
                     where: str, label: str) -> ProofTerm:
        """``lhs = rhs`` by rewriting ``lhs`` with the equations in turn, each in the
        direction that applies (the last one: the direction that reaches ``rhs``). A single
        equation may also rewrite ``rhs`` to ``lhs``. With ``rhs=None`` just rewrite."""
        if rhs is not None and len(eqs) == 1:  # all four ways of using one equation
            eq = eqs[0][1]
            for b in (False, True):
                res = self.rewrite_step(lhs, eq, b, rhs)
                if res is not None and res.prop.arg == rhs:
                    return res
                res = self.rewrite_step(rhs, eq, b, lhs)
                if res is not None and res.prop.arg == lhs:
                    return res.symmetric()
        link = ProofTerm.reflexive(lhs)
        for idx, (name, eq) in enumerate(eqs):
            tgt = rhs if idx == len(eqs) - 1 else None
            opts = [r for r in (self.rewrite_step(link.rhs, eq, b, tgt) for b in (False, True))
                    if r is not None]
            pick = next((r for r in opts if tgt is not None and r.prop.arg == tgt), None) \
                or (opts[0] if opts else None)
            if pick is None:
                raise PyProofError(f"{where}\n  {label}: {name} does not rewrite "
                                   f"{link.rhs} in either direction (conditions that cannot be "
                                   "discharged count as not applying)"
                                   + self.binder_note(link.rhs, eq)
                                   + numeral_hint(link.rhs))
            link = link.transitive(pick)
        if rhs is not None and link.rhs != rhs:
            raise PyProofError(f"{where}\n  {label}: rewriting {lhs} with "
                               f"{', '.join(n for n, _ in eqs)} gives {link.rhs}, not {rhs}"
                               + numeral_hint(link.rhs, rhs))
        return link

    def from_false(self, claim: Term, facts: list[ProofTerm]) -> ProofTerm | None:
        """``claim`` from a fact ``False`` among ``facts`` (ex falso), else None."""
        for f in facts:
            if f.prop.is_const("false"):
                return f if claim.is_const("false") else \
                    logic.apply_theorem("falseE", f, concl=claim)
        return None

    def rewrite_facts(self, claim: Term, cited: list[ProofTerm],
                      eqs: list[tuple[str, ProofTerm]]) -> ProofTerm | None:
        """``claim`` from a cited fact rewritten with the equations: the rewritten fact is
        the claim, or it is ``False`` and the claim follows from it. None if neither."""
        for f in cited:
            try:
                link = self.rewrite_with(f.prop, None, eqs, "", "")
            except PyProofError:
                continue
            new = beta_pt(link.equal_elim(f))
            if new.prop == claim:
                return new
            got = self.from_false(claim, [new])
            if got is not None:
                return got
        return None

    def close_rewritten(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                        eq_args: list[ast.expr], rest: list[ast.expr], where: str
                        ) -> ProofTerm:
        """``by(eq1, ..., r)``: rewrite the claim with the equations, close with ``r``.

        If that fails, the equations rewrite each cited fact instead; a fact that becomes the
        claim, or ``False``, closes the step."""
        try:
            return self._close_rewritten(st, claim, facts, eq_args, rest, where)
        except PyProofError:
            cited = [self.names[a.id] for a in rest  # type: ignore[attr-defined]
                     if isinstance(a, ast.Name) and a.id in self.names]  # type: ignore[attr-defined]
            if cited and len(cited) == len(rest):
                eqs = [self.reason_pt(st, e, where) for e in eq_args]
                got = self.rewrite_facts(claim, cited, eqs)
                if got is not None:
                    return got
            raise

    def _close_rewritten(self, st: ast.Assert, claim: Term, facts: list[ProofTerm],
                         eq_args: list[ast.expr], rest: list[ast.expr], where: str
                         ) -> ProofTerm:
        eqs = [self.reason_pt(st, e, where) for e in eq_args]
        link = self.rewrite_with(claim, None, eqs, where, "rewriting the claim")
        new = link.prop.arg
        if rest:
            inner = self.justify(st, new, facts, rest)  # type: ignore[attr-defined]
        else:
            inner = next((f for f in facts if beta(f.prop) == new), None)
            if inner is None:
                for f in facts:
                    inner = self.instantiate(f, new, facts)  # type: ignore[attr-defined]
                    if inner is not None:
                        break
            if inner is None:
                scope = "\n".join(f"    - {f.prop}" for f in facts) or "    (none)"
                raise PyProofError(f"{where}\n  after rewriting the claim with "
                                   f"{', '.join(n for n, _ in eqs)} it is {new}, which is not "
                                   f"a fact in scope\n  facts in scope:\n{scope}")
        return link.symmetric().equal_elim(inner)

