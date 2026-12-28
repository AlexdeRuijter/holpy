"""Premise discharge: one bounded search for a proof of a premise.

``discharge(goal)`` tries, in order: a fact in scope; for a nat or real comparison (an
index bound), linear arithmetic from the comparisons in scope; for a ``∀``/``⟶`` goal, fixing the
variable / assuming the condition and proving the rest; an instance of a ``∀``/``⟶`` fact
in rule form, discharging its conditions recursively; and the registered side-condition
lemmas (:data:`SIDE_LEMMAS`, e.g. ``neg_neq_bot``), as rules. Depth (nested rule
applications) is limited, only facts in scope and the registry are used, never the whole
library, and everything is compared beta-normal. What was used is recorded, and a failure
reports the search to the first dead end.
"""

from __future__ import annotations

from typing import Any

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term, Var
from holpy.logic import logic, matcher
from holpy.pyproof import eventually
from holpy.pyproof.normal import normal_pt
from holpy.pyproof.rules import as_rule, beta, beta_pt

#: Lemmas whose conclusion is a side condition (``x != ereal_bot``) that the search may
#: use as rules; extended with :func:`register_side_condition`.
SIDE_LEMMAS: list[str] = []

DEPTH = 3


def register_side_condition(*lemmas: str) -> None:
    """Allow the premise search to use these lemmas as rules."""
    from holpy.pyproof.registries import _record
    for lem in lemmas:
        _record(lambda lem=lem: SIDE_LEMMAS.append(lem) if lem not in SIDE_LEMMAS else None)


def _ground(t: Term) -> bool:
    return not t.get_svars()


def _fresh(name: str, T: Any, facts: list[ProofTerm]) -> Var:
    v = Var(name, T)
    while any(f.prop.occurs_var(v) or any(h.occurs_var(v) for h in f.hyps) for f in facts):
        v = Var(v.name + "'", T)
    return v


def _comparison_type(t: Term) -> Any:
    """The type compared in ``a < b``, ``a ≤ b``, ``a = b`` or a negation of one, else None."""
    if t.is_not():
        t = t.arg
    if t.is_equals() or t.is_less_eq() or t.is_less() or t.is_greater_eq() or t.is_greater():
        return t.arg.get_type()
    return None


def _linear_proof(goal: Term, pool: list[ProofTerm], T) -> ProofTerm | None:
    import holpy.macros.embedded
    import holpy.macros.linarith  # noqa: F401  (registers the macros)
    from holpy.kernel.term import NatType, RealType

    try:
        if T == NatType:
            try:  # by(linarith)'s engine, where present: disequalities with 0, subtraction
                from holpy.pyproof.resolvers import _nat_linarith
            except ImportError:
                return ProofTerm("nat_linarith", args=goal, prevs=[
                    f for f in pool if not (f.prop.is_not() and f.prop.arg.is_equals())])
            return _nat_linarith(goal, pool)
        if T != RealType:  # int or rat
            return holpy.macros.embedded.embedded_step(goal, pool)
        return ProofTerm("real_linarith", args=goal, prevs=pool)
    except Exception:  # no linear proof from these facts
        return None


def linear_bound_from(goal: Term, facts: list[ProofTerm]) -> tuple[ProofTerm, list[ProofTerm]] | None:
    """A linear-arithmetic proof of a comparison of numbers and the facts it needs, or None.

    This is how an index condition such as ``j < n`` or ``i + 1 ≤ n`` is discharged when
    it is not itself a fact in scope: by ``nat_linarith`` (or the macro of the other type)
    from the comparisons at the same type that are.  Quantified facts are not used.

    The proof is found once from all those comparisons and then built again from a
    smallest sufficient subset of them (facts are dropped one at a time while a proof
    remains).  The step that ends up in the stored proof therefore names exactly the
    facts it uses, and the caller can report them.
    """
    T = _comparison_type(goal)
    if str(T) not in ("nat", "int", "rat", "real") or goal.get_svars():
        return None
    pool = [f for f in facts if _comparison_type(f.prop) == T]
    pt = _linear_proof(goal, pool, T)
    if pt is None:
        return _negation_or_cast(goal, facts)
    for f in list(pool):
        fewer = [g for g in pool if g is not f]
        smaller = _linear_proof(goal, fewer, T)
        if smaller is not None:
            pool, pt = fewer, smaller
    return pt, pool


def _negation_or_cast(goal: Term, facts: list[ProofTerm]
                      ) -> tuple[ProofTerm, list[ProofTerm]] | None:
    """:func:`linear_bound_from` for ``~(a == b)``, ``~(a <= b)`` and reals ``real(n)``."""
    from holpy.pyproof import linear, resolvers  # circular at import time
    casts: list[Term] = []
    linear._casts(goal, casts)
    if not goal.is_not() and not casts:
        return None
    pool = [f for f in facts if linear.compared_type(f.prop) in resolvers.LINARITH]
    try:
        pt = resolvers.linear_proof(goal, pool)
    except Exception:  # no linear proof from these facts
        return None
    return pt, [f for f in pool if f.prop in pt.hyps]


def linear_bound(goal: Term, facts: list[ProofTerm]) -> ProofTerm | None:
    """The proof of :func:`linear_bound_from` alone, or None."""
    found = linear_bound_from(goal, facts)
    return found[0] if found is not None else None


class _Discharge:
    """Mixin for the compiler: ``discharge(goal, facts, budget, trace)``."""

    uses: list[str]

    def discharge(self, goal: Term, facts: list[ProofTerm], budget: int,
                  trace: list[str]) -> ProofTerm | None:
        """Search a proof of ``goal`` from ``facts``; if there is none, again with the parts
        of the conjunctions among them."""
        from holpy.pyproof.scoping import split_facts  # circular at import time
        got = self._discharge(goal, facts, budget, trace)
        if got is None and (parts := split_facts(facts)):
            got = self._discharge(goal, facts + parts, budget, [])
        return got

    def _discharge(self, goal: Term, facts: list[ProofTerm], budget: int,
                   trace: list[str], indent: int = 0) -> ProofTerm | None:
        goal = beta(goal)
        pad = "    " * indent
        for f in facts:
            if beta(f.prop) == goal:
                return f
        found = linear_bound_from(goal, facts)
        if found is not None:
            # a step the search found, like a by(auto) step: say what it is and what it
            # rests on, and list it with the steps that were found automatically
            bound, used = found
            given = ", ".join(str(f.prop) for f in used) or "no facts"
            self.uses.append(f"{goal} by linear arithmetic from {given}")
            auto_steps = getattr(self, "auto_steps", None)
            if auto_steps is not None:
                entry = (getattr(self, "step_line", 0), "linarith (premise)")
                if entry not in auto_steps:
                    auto_steps.append(entry)
            return bound
        if goal.is_forall():
            v0, body = goal.arg.dest_abs(None)
            v = _fresh(v0.name, v0.T, facts)
            body = goal.arg.subst_bound(v)
            r = self._discharge(body, facts, budget, trace, indent)
            return r.forall_intr(v) if r is not None else None
        if goal.is_implies():
            hyp = ProofTerm.assume(goal.arg1)
            r = self._discharge(goal.arg, facts + [hyp], budget, trace, indent)
            return r.implies_intr(goal.arg1) if r is not None else None
        if goal.is_conj():  # both sides from the facts
            left = self._discharge(goal.arg1, facts, budget, trace, indent)
            right = self._discharge(goal.arg, facts, budget, trace, indent) \
                if left is not None else None
            if left is not None and right is not None:
                return logic.apply_theorem("conjI", left, right)
        if eventually.is_ev(goal):  # "from some N on" from ∀ facts and other such facts
            got = eventually.intro(goal, facts)
            if got is not None:
                self.uses.append(f"{goal} by eventually")
                return got
        if budget <= 0:
            trace.append(f"{pad}{goal}: depth limit reached")
            return None
        cands = [(f, "fact") for f in facts if f.prop.is_forall() or f.prop.is_implies()]
        cands += [(normal_pt(ProofTerm.theorem(n)), "lemma") for n in SIDE_LEMMAS
                  if theory.thy.has_theorem(n)]  # registered globally, absent from this theory
        for cand, kind in cands:
            rule = as_rule(cand, curry=True)
            try:
                inst = matcher.first_order_match(rule.concl, goal)
            except matcher.MatchException:
                continue
            if any(v.name not in inst for v in rule.bound) or not all(
                    _ground(beta(p.subst(inst))) for p in rule.pats):
                continue
            label = cand.args if kind == "lemma" else str(cand.prop)
            trace.append(f"{pad}{goal}: trying {kind} {label}")
            pts = []
            for p in rule.pats:
                sub = self._discharge(beta(p.subst(inst)), facts, budget - 1, trace, indent + 1)
                if sub is None:
                    trace.append(f"{pad}  premise {beta(p.subst(inst))} not discharged")
                    break
                pts.append(sub)
            else:
                self.uses.append(f"{goal} by {kind} {label}")
                return beta_pt(rule.apply(inst, pts))
        return None
