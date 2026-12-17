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
    """Stored as ``~(x <= y) <--> x > y`` (``y < x`` in pyproof's form): another
    statement."""
    show((~(x <= y)) == (x < y))
    ...


@theorem(theory="real")
def uses_module_item(x: real, y: real):
    """Not a re-proof: an ordinary module theorem."""
    given(h=x < y)
    show(~(x == y))
    assert ~(x == y), by(real_lt_neq, h)


@theorem(theory="real")
def real_of_nat_minus(m: nat, n: nat):
    """A statement pyproof cannot read (a list display): unreadable."""
    show(of_nat(m - n) == [0])
    ...


@theorem(theory="real")
def real_ge_to_le(x: real, y: real):
    """Stored as ``x > y <--> y < x``; pyproof reads ``x > y`` as ``y < x``, and the
    proof is converted back to the stored form."""
    show((x > y) == (y < x))
    return auto


@theorem(theory="real")
def real_eqI_from_lt_gt(x: real, y: real):
    """Stored as ``(x < y --> false) --> (y < x --> false) --> x = y``; stated with
    ``~``, it is the same statement up to ``~A`` / ``A --> false``."""
    given(h1=~(x < y), h2=~(y < x))
    show(x == y)
    ...
