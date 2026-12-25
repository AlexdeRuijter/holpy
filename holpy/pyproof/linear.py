"""Linear arithmetic with what the arithmetic macros cannot read themselves.

``nat_linarith``, ``real_linarith`` and their siblings prove one comparison (or ``False``) from
comparisons of the same type. :func:`prove` reduces other claims and facts to that:

* a conjunction is proved part by part;
* a negated comparison or equation is proved by assuming it and refuting that, so
  ``0 < x`` gives ``~(x == 0)`` and ``~(n + 1 == 0)`` needs no facts;
* a disequality ``~(a == b)`` among the facts is used by deriving ``a == b`` from the other
  facts and the negated claim. One at a time is enough over the reals, where the solutions
  of linear constraints form a convex set, so no cases are split;
* a cast ``real(t)`` of a nat ``t`` to the reals is pushed through ``+``, ``*`` and numerals,
  is not negative, and the nat comparisons that speak of the same nats are used as real ones.

Everything here builds proof terms from library theorems and the macros; the kernel checks them.
"""

from __future__ import annotations

from typing import Callable

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Eq, Not, Term, false
from holpy.kernel.type import NatType, RealType
from holpy.logic import logic
from holpy.macros.linarith import LinarithException, nat_fact_to_real, nat_to_real

#: ``core(goal, facts)`` proves a comparison or ``False`` from comparisons of one type.
Core = Callable[[Term, list[ProofTerm]], ProofTerm]

#: Most disequalities tried for one claim, the last facts first.
MAX_DISEQUALITIES = 6


def is_comparison(t: Term) -> bool:
    return (t.is_equals() or t.is_less_eq() or t.is_less() or t.is_greater_eq()
            or t.is_greater())


def compared_type(t: Term) -> str | None:
    """The type compared in ``t``, a comparison, a negated one or a conjunction of them."""
    while t.is_conj():
        t = t.arg1
    if t.is_not():
        t = t.arg
    return getattr(t.arg.get_type(), "name", None) if is_comparison(t) else None


def is_disequality(t: Term) -> bool:
    return t.is_not() and t.arg.is_equals()


# ---------------------------------------------------------------------------- casts

def _is_cast(t: Term) -> bool:
    return t.is_comb("of_nat", 1) and t.get_type() == RealType and not t.arg.is_number()


def _casts(t: Term, out: list[Term]) -> None:
    """The casts of nats to the reals in ``t`` that do not depend on a bound variable."""
    if _is_cast(t):
        if t not in out and not t.is_open():
            out.append(t)
    elif t.is_comb():
        _casts(t.fun, out)
        _casts(t.arg, out)


def cast_facts(claim: Term, facts: list[ProofTerm], nat_facts: list[ProofTerm]
               ) -> list[ProofTerm]:
    """What the casts in the claim and the real facts mean for real arithmetic: ``real(k + 1) =
    real(k) + 1``, ``0 ≤ real(k)``, and the nat facts about the same nats, moved to the reals."""
    casts: list[Term] = []
    for t in [claim] + [f.prop for f in facts]:
        _casts(t, casts)
    if not casts:
        return []
    atoms: list[Term] = []
    out = [eq for eq in (nat_to_real(t, atoms) for t in casts) if eq.lhs != eq.rhs]
    from holpy.pyproof.resolvers import _nat_extras_open  # circular at import time
    extras, _ = _nat_extras_open(claim, nat_facts)  # n ≠ 0 as 1 ≤ n; a - b + b = a
    left: list[tuple[ProofTerm, list[Term]]] = []
    for f in nat_facts + extras:
        if is_disequality(f.prop):
            continue
        mine: list[Term] = []
        try:
            left.append((nat_fact_to_real(f, mine), mine))
        except LinarithException:
            continue
    changed = True
    while changed:  # the facts linked to the casts, directly or through other facts
        changed = False
        for item in list(left):
            if any(a in atoms for a in item[1]):
                left.remove(item)
                out.append(item[0])
                atoms += [a for a in item[1] if a not in atoms]
                changed = True
    return out + [ProofTerm.theorem("real_pos").substitution(n=a.arg) for a in atoms]


# ---------------------------------------------------------------------------- claims

def _refute(core: Core, facts: list[ProofTerm], diseqs: list[ProofTerm]) -> ProofTerm:
    """``False`` from the facts, or from one disequality whose equation they give."""
    try:
        return core(false, facts)
    except Exception as err:
        first = err
    for d in diseqs[::-1][:MAX_DISEQUALITIES]:
        try:
            eq = core(d.prop.arg, facts)
        except Exception:  # its sides need not be equal
            continue
        return logic.apply_theorem("negE", d, eq)
    raise first


def _prove(claim: Term, core: Core, facts: list[ProofTerm], diseqs: list[ProofTerm]
           ) -> ProofTerm:
    if claim == false:
        return _refute(core, facts, diseqs)
    if claim.is_not():
        a = claim.arg
        if a.is_equals() and Not(Eq(a.rhs, a.lhs)) in [d.prop for d in diseqs]:
            d = next(d for d in diseqs if d.prop == Not(Eq(a.rhs, a.lhs)))
            bot = logic.apply_theorem("negE", d, ProofTerm.assume(a).symmetric())
        else:
            bot = _refute(core, facts + [ProofTerm.assume(a)], diseqs)
        return logic.apply_theorem("negI", bot.implies_intr(a))
    try:
        return core(claim, facts)
    except Exception:
        if not diseqs or claim.is_equals():
            raise
    neg = Not(claim)
    bot = _refute(core, facts + [ProofTerm.assume(neg)], diseqs)
    return logic.apply_theorem("contradiction", logic.apply_theorem("falseE", bot, concl=claim)
                               .implies_intr(neg))


def prove(claim: Term, facts: list[ProofTerm], core: Callable[[str], Core],
          reads: Callable[[str], tuple[str, ...]]) -> ProofTerm:
    """``claim`` (see the module docstring) from ``facts``. ``core(T)`` proves comparisons at the
    type ``T``, and ``reads(T)`` names the types whose facts it reads. Raises what ``core``
    raises, or :class:`LinarithException`."""
    if claim.is_conj():
        return logic.apply_theorem("conjI", prove(claim.arg1, facts, core, reads),
                                   prove(claim.arg, facts, core, reads))
    if claim == false:
        types = [T for T in ("real", "nat", "int", "rat")
                 if any(compared_type(f.prop) == T for f in facts)]
    else:
        types = [T for T in (compared_type(claim),) if T is not None]
    error: Exception = LinarithException(f"not a comparison of numbers: {claim}")
    for T in types:
        mine = [f for f in facts if compared_type(f.prop) in reads(T)]
        diseqs = [f for f in mine if is_disequality(f.prop)]
        mine = [f for f in mine if not is_disequality(f.prop)]
        if T == RealType.name:
            mine += cast_facts(claim, mine + diseqs,
                               [f for f in facts if compared_type(f.prop) == NatType.name])
        try:
            return _prove(claim, core(T), mine, diseqs)
        except Exception as err:
            error = err
    raise error
