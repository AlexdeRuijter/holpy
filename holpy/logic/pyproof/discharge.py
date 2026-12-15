"""Premise discharge: one bounded search for a proof of a premise.

``discharge(goal)`` tries, in order: a fact in scope; for a ``∀``/``⟶`` goal, fixing the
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
from holpy.logic.pyproof import eventually
from holpy.logic.pyproof.rules import as_rule, beta, beta_pt

#: Lemmas whose conclusion is a side condition (``x != ereal_bot``) that the search may
#: use as rules; extended with :func:`register_side_condition`.
SIDE_LEMMAS: list[str] = []

DEPTH = 3


def register_side_condition(*lemmas: str) -> None:
    """Allow the premise search to use these lemmas as rules."""
    from holpy.logic.pyproof.registries import _record
    for lem in lemmas:
        _record(lambda lem=lem: SIDE_LEMMAS.append(lem) if lem not in SIDE_LEMMAS else None)


def _ground(t: Term) -> bool:
    return not t.get_svars()


def _fresh(name: str, T: Any, facts: list[ProofTerm]) -> Var:
    v = Var(name, T)
    while any(f.prop.occurs_var(v) or any(h.occurs_var(v) for h in f.hyps) for f in facts):
        v = Var(v.name + "'", T)
    return v


class _Discharge:
    """Mixin for the compiler: ``discharge(goal, facts, budget, trace)``."""

    uses: list[str]

    def discharge(self, goal: Term, facts: list[ProofTerm], budget: int,
                  trace: list[str], indent: int = 0) -> ProofTerm | None:
        goal = beta(goal)
        pad = "    " * indent
        for f in facts:
            if beta(f.prop) == goal:
                return f
        if goal.is_forall():
            v0, body = goal.arg.dest_abs(None)
            v = _fresh(v0.name, v0.T, facts)
            body = goal.arg.subst_bound(v)
            r = self.discharge(body, facts, budget, trace, indent)
            return r.forall_intr(v) if r is not None else None
        if goal.is_implies():
            hyp = ProofTerm.assume(goal.arg1)
            r = self.discharge(goal.arg, facts + [hyp], budget, trace, indent)
            return r.implies_intr(goal.arg1) if r is not None else None
        if goal.is_conj():  # both sides from the facts
            left = self.discharge(goal.arg1, facts, budget, trace, indent)
            right = self.discharge(goal.arg, facts, budget, trace, indent) \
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
        cands += [(ProofTerm.theorem(n), "lemma") for n in SIDE_LEMMAS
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
                sub = self.discharge(beta(p.subst(inst)), facts, budget - 1, trace, indent + 1)
                if sub is None:
                    trace.append(f"{pad}  premise {beta(p.subst(inst))} not discharged")
                    break
                pts.append(sub)
            else:
                self.uses.append(f"{goal} by {kind} {label}")
                return beta_pt(rule.apply(inst, pts))
        return None
