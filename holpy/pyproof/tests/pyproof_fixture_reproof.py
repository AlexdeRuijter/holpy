# ruff: noqa: F821
"""Re-proofs of stored ``real`` theorems: each is compiled in ``real.json`` cut off just
before the theorem it re-proves."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="real")
def real_lt_neq(x: real, y: real):
    """Item 34 of real.json; cites only earlier theorems."""
    given(h=x < y)
    show(~(x == y))
    assert ~(y <= x), by(L.real_less_def, h)
    if x == y:
        assert y <= y == x, by(L.real_le_refl, x == y)
        assert False, by(L.negE)
    assert ~(x == y), by(L.negI)


@theorem(theory="real")
def real_lt_imp_le(x: real, y: real):
    """``real_linarith`` rewrites with ``real_sub_lt``, which is stored after this theorem."""
    given(h=x < y)
    show(x <= y)
    assert x <= y, by(linarith)


@theorem(theory="real")
def real_le_refl(x: real):
    """Cites itself, which is not stored before itself."""
    show(x <= x)
    assert x <= x, by(L.real_le_refl)


@theorem(theory="real")
def real_not_leq(x: real, y: real):
    """Stored as ``~(x <= y) <--> x > y``: another statement."""
    show((~(x <= y)) == (y < x))
    ...


@theorem(theory="real")
def uses_module_item(x: real, y: real):
    """Not a re-proof: an ordinary module theorem."""
    given(h=x < y)
    show(~(x == y))
    assert ~(x == y), by(real_lt_neq, h)


@theorem(theory="real")
def real_of_nat_minus(m: nat, n: nat):
    """Stored with an `if` term, which Python's ternary does not write: unreadable."""
    show(of_nat(m - n) == (of_nat(m) - of_nat(n) if n <= m else 0))
    ...
