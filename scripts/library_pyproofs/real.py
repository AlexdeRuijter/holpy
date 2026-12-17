# ruff: noqa: F821
"""Proofs of ``real`` theorems.

``real_lt_neq`` comes before every theorem ``by(linarith)`` cites, and ``real_le_lmul`` is
cited by ``real_linarith`` itself, so neither uses ``by(linarith)``."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="real")
def real_lt_neq(x: real, y: real):
    given(h=x < y)
    show(~(x == y))
    assert ~(y <= x), by(L.real_less_def, h)
    if x == y:
        assert y <= y == x, by(L.real_le_refl, x == y)
        assert False, by(L.negE)
    assert ~(x == y), by(L.negI)


@theorem(theory="real")
def real_le_lmul(x: real, y: real, z: real):
    given(hx=0 <= x, h=y <= z)
    show(x * y <= x * z)
    assert 0 == -y + y <= -y + z, by(L.real_add_linv, L.real_le_ladd_imp)
    assert 0 <= x * (-y + z), by(L.real_le_mul)
    assert x * y + 0 <= x * y + x * (-y + z), by(L.real_le_ladd_imp)
    assert x * y == x * y + 0 <= x * y + x * (-y + z) == x * z, \
        by(L.real_add_rid, auto, (L.real_add_ldistrib, L.real_mul_rneg, L.real_add_assoc,
                                  L.real_add_rinv, L.real_add_lid))


@theorem(theory="real")
def real_eqI_from_lt_gt(x: real, y: real):
    given(h1=implies(x < y, False), h2=implies(y < x, False))
    show(x == y)
    if y <= x:
        assert y <= x
    else:
        assert x < y, by(L.real_less_def)
        assert False, by(auto)
        assert y <= x, by(L.falseE)
    if x <= y:
        assert x <= y
    else:
        assert y < x, by(L.real_less_def)
        assert False, by(auto)
        assert x <= y, by(L.falseE)
    assert (x <= y) & (y <= x), by(L.conjI)
    assert x == y, by(L.real_le_antisym)
