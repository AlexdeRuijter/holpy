# ruff: noqa: F821, F841
"""Proofs of ``floor`` theorems. ``floor x`` is the unique integer ``n`` with
``0 <= x - n < 1`` (the ``THE`` definition); ``real_truncate`` gives one such ``n``."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, choose, show, theorem


@theorem(theory="floor")
def floor_unique(a: real, x: real):
    show((integer(a) & ((a <= x) & (x < a + 1))) == (floor(x) == a))
    tr: any(any(integer(n) & ((0 <= r) & ((r < 1) & (x == n + r))) for r in real) for n in real) = L.real_truncate
    n0 = choose(tr)
    ex: any(integer(n0) & ((0 <= r) & ((r < 1) & (x == n0 + r))) for r in real) = by(any(integer(n0) & ((0 <= r) & ((r < 1) & (x == n0 + r))) for r in real))
    r0 = choose(ex)
    assert integer(n0), by(L.conjD1)
    assert 0 <= x - n0, by(linarith)
    assert x - n0 < 1, by(linarith)
    for m in real:
        if integer(m) & ((0 <= x - m) & (x - m < 1)):
            assert integer(m), by(L.conjD1)
            assert (0 <= x - m) & (x - m < 1), by(L.conjD2)
            assert 0 <= x - m, by(L.conjD1)
            assert x - m < 1, by(L.conjD2)
            assert integer(n0 - m), by(L.integer_sub)
            assert -1 < n0 - m, by(linarith)
            assert n0 - m < 1, by(linarith)
            if n0 - m == 0:
                assert m == n0, by(linarith)
            else:
                assert 1 <= abs(n0 - m), by(L.real_abs_integer_lemma)
                if n0 - m <= 0:
                    assert abs(n0 - m) == -(n0 - m), by(L.real_abs_neg_eq)
                    assert m == n0, by(linarith)
                else:
                    assert 0 <= n0 - m, by(linarith)
                    assert abs(n0 - m) == n0 - m, by(L.real_abs_pos_eq)
                    assert m == n0, by(linarith)
    assert integer(n0) & ((0 <= x - n0) & (x - n0 < 1)), by(L.conjI)
    assert floor(x) == n0, by((L.floor_def, L.the_equality))
    if integer(a) & ((a <= x) & (x < a + 1)):
        assert integer(a), by(L.conjD1)
        assert (a <= x) & (x < a + 1), by(L.conjD2)
        assert a <= x, by(L.conjD1)
        assert x < a + 1, by(L.conjD2)
        assert 0 <= x - a, by(linarith)
        assert x - a < 1, by(linarith)
        assert integer(a) & ((0 <= x - a) & (x - a < 1)), by(L.conjI)
        assert a == n0, by(all(implies(integer(m) & ((0 <= x - m) & (x - m < 1)), m == n0) for m in real))
        assert floor(x) == a, by(linarith)
    if floor(x) == a:
        assert a == n0, by(linarith)
        e: a == n0 = by(linarith)
        hn0: integer(n0)
        assert integer(n0) == integer(a) == integer(a), by(e, auto)
        assert integer(a), by(L.eq_implies1, hn0)
        assert 0 <= x - a, by(linarith)
        assert x - a < 1, by(linarith)
        assert a <= x, by(linarith)
        assert x < a + 1, by(linarith)
        assert (a <= x) & (x < a + 1), by(L.conjI)
        assert integer(a) & ((a <= x) & (x < a + 1)), by(L.conjI)
    assert (integer(a) & ((a <= x) & (x < a + 1))) == (floor(x) == a), by(L.iffI)


@theorem(theory="floor")
def real_floor_eq(x: real):
    show((floor(x) == x) == integer(x))
    fu = L.floor_unique(x, x)
    assert x <= x, by(L.real_le_refl)
    assert x < x + 1, by(linarith)
    assert (x <= x) & (x < x + 1), by(L.conjI)
    if floor(x) == x:
        assert (floor(x) == x) == (integer(x) & ((x <= x) & (x < x + 1))), by(L.eq_sym_eq, fu)
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.eq_implies1)
        assert integer(x), by(L.conjD1)
    if integer(x):
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.conjI)
        assert floor(x) == x, by(L.eq_implies1, fu)
    assert (floor(x) == x) == integer(x), by(L.iffI)


@theorem(theory="floor")
def real_frac_eq_0(x: real):
    show((frac(x) == 0) == integer(x))
    assert frac(x) == x - floor(x), by(L.frac_floor)
    fu = L.floor_unique(x, x)
    assert x <= x, by(L.real_le_refl)
    assert x < x + 1, by(linarith)
    assert (x <= x) & (x < x + 1), by(L.conjI)
    if frac(x) == 0:
        assert x - floor(x) == 0, by(linarith)
        assert floor(x) == x, by(linarith)
        assert (floor(x) == x) == (integer(x) & ((x <= x) & (x < x + 1))), by(L.eq_sym_eq, fu)
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.eq_implies1)
        assert integer(x), by(L.conjD1)
    if integer(x):
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.conjI)
        assert floor(x) == x, by(L.eq_implies1, fu)
        assert frac(x) == 0, by(linarith)
    assert (frac(x) == 0) == integer(x), by(L.iffI)
