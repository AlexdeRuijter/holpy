# ruff: noqa: F821
"""Proofs of ``real`` theorems.

``real_lt_neq`` comes before every theorem ``by(linarith)`` cites, and ``real_le_lmul`` is
cited by ``real_linarith`` itself, so neither uses ``by(linarith)``."""

from __future__ import annotations

from holpy.pyproof import L, by, given, ring, show, theorem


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


# Inverses: these had z3 steps, and the quotient lemmas below rest on them.

@theorem(theory="real")
def real_mul_linv_uniq(x: real, y: real):
    given(h=x * y == 1)
    show(real_inverse(y) == x)
    if y == 0:
        assert 1 == x * y == x * 0 == 0, by(h, y == 0, L.real_mul_rzero)
        assert 0 < real(1), by(L.real_lt_01)
        assert ~(0 == real(1)), by(L.real_lt_neq)
        assert 0 == real(1), by(real(1) == 0)
        assert False, by(L.negE)
    assert ~(y == 0), by(L.negI)
    iy: real_inverse(y) * y == 1 = L.real_mul_linv
    assert real_inverse(y) == 1 * real_inverse(y) == x * y * real_inverse(y) \
        == x * (y * real_inverse(y)) == x * (real_inverse(y) * y) == x * 1 == x, \
        by(L.real_mul_lid, h, L.real_mult_assoc, L.real_mult_comm, iy, L.real_mul_rid)


@theorem(theory="real")
def real_lt_inv(x: real):
    given(h=0 < x)
    show(0 < real_inverse(x))
    a: ~(0 == x) = L.real_lt_neq
    n: ~(x == 0) = by(L.ineq_sym, a)
    ix: real_inverse(x) * x == 1 = L.real_mul_linv
    if real_inverse(x) == 0:
        assert 1 == real_inverse(x) * x == 0 * x == 0, \
            by(ix, real_inverse(x) == 0, L.real_mul_lzero)
        assert x == 1 * x == 0 * x == 0, by(L.real_mul_lid, real(1) == 0, L.real_mul_lzero)
        assert False, by(L.negE, n)
    m: ~(real_inverse(x) == 0) = L.negI
    assert 0 <= real_inverse(x) * real_inverse(x), by(L.real_le_square)
    e: real_inverse(x) * real_inverse(x) * x == real_inverse(x) * (real_inverse(x) * x) \
        == real_inverse(x) * 1 == real_inverse(x) = \
        by(L.real_mult_assoc, ix, L.real_mul_rid)
    assert 0 <= x, by(L.real_lt_imp_le)
    assert 0 <= real_inverse(x) * real_inverse(x) * x, by(L.real_le_mul)
    assert 0 <= real_inverse(x), by(e)
    assert ~(0 == real_inverse(x)), by(L.ineq_sym, m)
    assert (0 <= real_inverse(x)) & ~(0 == real_inverse(x)), by(L.conjI)
    assert 0 < real_inverse(x), by(L.real_lt_le)


@theorem(theory="real")
def real_inv_1():
    show(real_inverse(1) == 1)
    assert real(1) * 1 == 1, by(L.real_mul_lid)
    assert real_inverse(1) == 1, by(L.real_mul_linv_uniq)


@theorem(theory="real")
def real_div_1(x: real):
    show(x / 1 == x)
    assert x / 1 == x * real_inverse(1) == x * 1 == x, \
        by(L.real_divide_def, L.real_inv_1, L.real_mul_rid)


@theorem(theory="real")
def real_inv_mul(x: real, y: real):
    show(real_inverse(x * y) == real_inverse(x) * real_inverse(y))
    if x == 0:
        assert real_inverse(x * y) == real_inverse(0 * y) == real_inverse(0) == 0 \
            == 0 * real_inverse(y) == real_inverse(0) * real_inverse(y) \
            == real_inverse(x) * real_inverse(y), \
            by(x == 0, L.real_mul_lzero, L.real_inv_0, L.real_mul_lzero, L.real_inv_0, x == 0)
    else:
        if y == 0:
            assert real_inverse(x * y) == real_inverse(x * 0) == real_inverse(0) == 0 \
                == real_inverse(x) * 0 == real_inverse(x) * real_inverse(0) \
                == real_inverse(x) * real_inverse(y), \
                by(y == 0, L.real_mul_rzero, L.real_inv_0, L.real_mul_rzero, L.real_inv_0, y == 0)
        else:
            ix: real_inverse(x) * x == 1 = L.real_mul_linv
            iy: real_inverse(y) * y == 1 = L.real_mul_linv
            assert real_inverse(x) * real_inverse(y) * (x * y) \
                == (real_inverse(x) * x) * (real_inverse(y) * y) == real(1) * 1 == 1, \
                by(ring, (ix, iy), L.real_mul_lid)
            assert real_inverse(x * y) == real_inverse(x) * real_inverse(y), \
                by(L.real_mul_linv_uniq)


# Quotients of numerals (cited by the ``compute`` macro).

@theorem(theory="real")
def real_divide_1(x: real):
    show(x == x / 1)
    assert x == x / 1, by(L.real_div_1)


@theorem(theory="real")
def real_divide_eq(a: real, b: real, c: real, d: real):
    given(hb=~(b == 0), hd=~(d == 0), h=a * d == b * c)
    show(a / b == c / d)
    ib: real_inverse(b) * b == 1 = L.real_mul_linv
    id: real_inverse(d) * d == 1 = L.real_mul_linv
    ea: a * (real_inverse(d) * d) == a * 1 == a = by(id, L.real_mul_rid)
    assert a / b == a * real_inverse(b) == a * (real_inverse(d) * d) * real_inverse(b) \
        == (a * d) * (real_inverse(b) * real_inverse(d)) \
        == (b * c) * (real_inverse(b) * real_inverse(d)) \
        == (real_inverse(b) * b) * (c * real_inverse(d)) == c * real_inverse(d) == c / d, \
        by(L.real_divide_def, ea, ring, h, ring, (ib, L.real_mul_lid),
           L.real_divide_def)


@theorem(theory="real")
def real_divide_mult(a: real, b: real, c: real, d: real):
    given(hb=~(b == 0), hd=~(d == 0))
    show(a / b * (c / d) == a * c / (b * d))
    assert a / b * (c / d) == a * real_inverse(b) * (c * real_inverse(d)) \
        == a * c * (real_inverse(b) * real_inverse(d)) == a * c * real_inverse(b * d) \
        == a * c / (b * d), \
        by((L.real_divide_def, L.real_divide_def), ring, L.real_inv_mul, L.real_divide_def)


@theorem(theory="real")
def real_divide_add_same(a: real, b: real, c: real):
    given(hc=~(c == 0))
    show(a / c + b / c == (a + b) / c)
    assert a / c + b / c == a * real_inverse(c) + b * real_inverse(c) \
        == (a + b) * real_inverse(c) == (a + b) / c, \
        by((L.real_divide_def, L.real_divide_def), ring, L.real_divide_def)


@theorem(theory="real")
def real_divide_add(a: real, b: real, c: real, d: real):
    given(hb=~(b == 0), hd=~(d == 0))
    show(a / b + c / d == (a * d + b * c) / (b * d))
    ib: real_inverse(b) * b == 1 = L.real_mul_linv
    id: real_inverse(d) * d == 1 = L.real_mul_linv
    assert (a * d + b * c) / (b * d) == (a * d + b * c) * real_inverse(b * d) \
        == (a * d + b * c) * (real_inverse(b) * real_inverse(d)) \
        == a * real_inverse(b) * (real_inverse(d) * d) + c * real_inverse(d) * (real_inverse(b) * b) \
        == a * real_inverse(b) + c * real_inverse(d) == a / b + c / d, \
        by(L.real_divide_def, L.real_inv_mul, ring,
           (ib, id, L.real_mul_rid, L.real_mul_rid), (L.real_divide_def, L.real_divide_def))


@theorem(theory="real")
def real_neg_divide(x: real, y: real):
    show(-(x / y) == -x / y)
    assert -(x / y) == -(x * real_inverse(y)) == -x * real_inverse(y) == -x / y, \
        by(L.real_divide_def, L.real_mul_lneg, L.real_divide_def)
