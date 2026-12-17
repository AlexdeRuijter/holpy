"""The normal form pyproof keeps comparisons in: ``a >= b`` is ``b <= a`` and ``a > b`` is
``b < a``.

pyproof reads ``>=``/``>`` (and the constants ``greater_eq``/``greater``) in this form, so
a proof and its automation only ever see ``<=``/``<``. The library stores some statements
with the constants. pyproof bridges the two itself, by kernel-checked rewriting with the
definitions ``greater_eq_def`` (``m ≥ n ⟷ n ≤ m``) and ``greater_def``: a cited library
theorem is brought into the normal form, and a re-proof of a stored statement is compared
in it and converted back to the stored form at the end. The author never has to know
which form the library uses.
"""

from __future__ import annotations

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term

FLIPPED = ("greater_eq", "greater")


def _has_flipped(t: Term) -> bool:
    if t.is_comb():
        return _has_flipped(t.fun) or _has_flipped(t.arg)
    if t.is_abs():
        return _has_flipped(t.body)
    return t.is_const() and t.name in FLIPPED


def _conv():  # type: ignore[no-untyped-def]
    from holpy.logic.conv import every_conv, rewr_conv, top_conv, try_conv
    return every_conv(*(top_conv(try_conv(rewr_conv(f"{c}_def"))) for c in FLIPPED
                        if theory.thy.has_theorem(f"{c}_def")))


def normal_eq(t: Term) -> ProofTerm | None:
    """``|- t <--> t'`` with ``t'`` in the normal form, or None if ``t`` is in it."""
    if not _has_flipped(t):
        return None
    eq = _conv().get_proof_term(t)
    return None if eq.prop.rhs == t else eq


def normal_term(t: Term) -> Term:
    """``t`` in the normal form."""
    eq = normal_eq(t)
    return t if eq is None else eq.prop.rhs


def normal_pt(pt: ProofTerm) -> ProofTerm:
    """The theorem ``pt`` with its statement in the normal form."""
    eq = normal_eq(pt.prop)
    return pt if eq is None else eq.equal_elim(pt)


def to_stored(pt: ProofTerm, stored: Term) -> ProofTerm:
    """``pt``, whose statement is ``stored`` in the normal form, as a theorem of
    ``stored`` itself."""
    eq = normal_eq(stored)
    if eq is None or pt.prop == stored:
        return pt
    assert eq.prop.rhs == pt.prop, (eq.prop.rhs, pt.prop)
    return eq.symmetric().equal_elim(pt)
