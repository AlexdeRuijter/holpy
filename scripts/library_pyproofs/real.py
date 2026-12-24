# ruff: noqa: F821, F841
"""Proofs of ``real`` theorems.

``real_lt_neq`` comes before every theorem ``by(linarith)`` cites, and ``real_le_lmul`` is
cited by ``real_linarith`` itself, so neither uses ``by(linarith)``."""

from __future__ import annotations

from holpy.pyproof import L, Pred, auto, by, choose, given, implies, linarith, ring, show, theorem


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


@theorem(theory="real")
def real_ge_add(x: real, y: real):
    given(x >= 0, y >= 0)
    show(x + y >= 0)
    chain: 0 <= x == x + 0 <= x + y = by(auto, L.real_add_rid, L.real_le_ladd_imp)


@theorem(theory="real")
def real_ge_mul(x: real, y: real):
    given(x >= 0, y >= 0)
    show(x * y >= 0)
    return L.real_le_mul


@theorem(theory="real")
def real_gt_add(x: real, y: real):
    given(hx=x > 0, hy=y > 0)
    show(x + y > 0)
    nx: ~(x <= 0) = by(L.real_less_def, hx)
    ny: ~(y <= 0) = by(L.real_less_def, hy)
    total: (y <= 0) | (0 <= y) = L.real_le_total
    py: 0 <= y = auto
    if x + y <= 0:
        le: x == x + 0 <= x + y <= 0 = by(L.real_add_rid, L.real_le_ladd_imp, x + y <= 0)
        _: False = auto
    nle: ~(x + y <= 0) = auto
    return by(L.real_less_def, nle)


@theorem(theory="real")
def real_gt_neq(x: real, y: real):
    given(x > y)
    show(~(x == y))
    ne: ~(y == x) = L.real_lt_neq
    return by(L.eq_sym_eq, ne)


@theorem(theory="real")
def real_gt_to_neq(x: real):
    given(x > 0)
    show(~(x == 0))
    return L.real_gt_neq


@theorem(theory="real")
def real_of_nat_minus(m: nat, n: nat):
    show(of_nat(m - n) == (of_nat(m) - of_nat(n) if m >= n else real(0)))
    if m >= n:
        for u in real:
            for v in real:
                cancel: u + v - v == u + (v + -v) == u + (-v + v) == u + 0 == u = by(
                    (L.real_minus_def, L.real_add_assoc), L.real_add_comm, L.real_add_linv, L.real_add_rid)
        back: m - n + n == m = L.sub_add
        diff: real(m) - real(n) == real(m - n + n) - real(n) == real(m - n) + real(n) - real(n) == real(m - n) = by(
            back, L.real_of_nat_add, cancel)
        return by(L.if_P, diff)
    else:
        total: (n <= m) | (m <= n) = L.le_cases
        le: m <= n = auto
        zero: m - n == 0 = L.sub_eq_0
        cut: real(m - n) == real(nat(0)) == real(0) = by(zero, L.real_zero_def)
        return by(L.if_not_P, cut)


@theorem(theory="real")
def real_pow_3(x: real):
    show(power(x, 3) == x * x * x)
    three: nat(3) == Suc(2) = auto
    chain: power(x, 3) == power(x, Suc(2)) == x * power(x, 2) == x * (x * x) == x * x * x = by(
        three, L.real_nat_power_def_2, L.real_pow_2, L.real_mult_assoc)


@theorem(theory="real")
def real_geq_trans(x: real, y: real, z: real):
    given(x >= y, y >= z)
    show(x >= z)
    return L.real_le_trans


@theorem(theory="real")
def real_abs_pos_eq(x: real):
    given(x >= 0)
    show(abs(x) == x)
    return by(L.abs_def, L.if_P)


@theorem(theory="real")
def real_abs_neg_eq(x: real):
    given(x <= 0)
    show(abs(x) == -x)
    if 0 <= x:
        both: (x <= 0) & (0 <= x) = auto
        zero: x == 0 = L.real_le_antisym
        chain: abs(x) == x == 0 == -real(0) == -x = by(L.real_abs_pos_eq, zero, L.real_neg_0, zero)
    else:
        return by(L.abs_def, L.if_not_P)


@theorem(theory="real")
def real_geq_comp1(a: real, b: real, x: real):
    given(x >= a, x >= b, a >= b)
    show(x >= a)
    return auto


@theorem(theory="real")
def real_geq_comp2(a: real, b: real, x: real):
    given(x >= a, x >= b, b >= a)
    show(x >= b)
    return auto


@theorem(theory="real")
def real_leq_comp1(a: real, b: real, x: real):
    given(x <= a, x <= b, a <= b)
    show(x <= a)
    return auto


@theorem(theory="real")
def real_leq_comp2(a: real, b: real, x: real):
    given(x <= a, x <= b, b <= a)
    show(x <= b)
    return auto


@theorem(theory="real")
def real_comp_contr1(a: real, b: real, x: real):
    given(a < b, x >= b, x <= a)
    show(False)
    ba: b <= a = L.real_le_trans
    aa: a < a = L.real_lte_trans
    ne: ~(a == a) = L.real_lt_neq
    return auto


@theorem(theory="real")
def real_comp_contr2(a: real, b: real, x: real):
    given(a < b, b <= x, x <= a)
    show(False)
    return L.real_comp_contr1


@theorem(theory="real")
def real_times_0(a: real, x: real):
    given(x == 0)
    show(a * x == 0)
    return auto


@theorem(theory="real")
def real_add_uminus(x: real, y: real):
    show((x + -1 * y == 0) == (x == y))
    return auto


@theorem(theory="real")
def real_eq_zero_mul_const(c: real, x: real):
    given(x == 0)
    show(c * x == 0)
    return auto


@theorem(theory="real")
def real_leq_mul_neg(a: real, u: real, x: real):
    given(x <= u, a < 0)
    show(a * u <= a * x)
    le: a <= 0 = L.real_lt_imp_le
    a0: 0 <= -a = by(L.real_le_rneg, L.real_add_lid, le)
    neg: -(a * x) == -a * x <= -a * u == -(a * u) = by(L.real_mul_lneg, L.real_le_lmul, L.real_mul_lneg)
    return by(L.real_le_lneg2, neg)


@theorem(theory="real")
def real_geq_mul_pos(a: real, l: real, x: real):
    given(x >= l, a > 0)
    show(a * l <= a * x)
    a0: 0 <= a = L.real_lt_imp_le
    return L.real_le_lmul


@theorem(theory="real")
def real_leq_pair_plus(a: real, b: real, c: real, d: real):
    given(a <= b, c <= d)
    show(a + c <= b + d)
    return L.real_le_add2


@theorem(theory="real")
def real_leq_mul_pos(a: real, u: real, x: real):
    given(x <= u, a > 0)
    show(a * x <= a * u)
    return L.real_geq_mul_pos


@theorem(theory="real")
def real_geq_mul_less(a: real, l: real, x: real):
    given(x >= l, a < 0)
    show(a * x <= a * l)
    return L.real_leq_mul_neg


@theorem(theory="real")
def real_ge_le_same_num(x: real, y: real):
    show((x == y) == ((x <= y) & (x >= y)))
    return auto


@theorem(theory="real")
def real_le_sub(x: real, y: real):
    show((x < y) == (x - y < 0))
    return auto


@theorem(theory="real")
def real_leq_sub(x: real, y: real):
    show((x <= y) == (x - y <= 0))
    return auto


@theorem(theory="real")
def real_gt_sub(x: real, y: real):
    show((x > y) == (x - y > 0))
    return auto


@theorem(theory="real")
def real_geq_sub(x: real, y: real):
    show((x >= y) == (x - y >= 0))
    return auto


@theorem(theory="real")
def real_le_gt(x: real):
    show((x < 0) == (-1 * x > 0))
    return auto


@theorem(theory="real")
def real_gt_le(x: real):
    show((x > 0) == (-1 * x < 0))
    return auto


@theorem(theory="real")
def real_leq_geq(x: real):
    show((x <= 0) == (-1 * x >= 0))
    return auto


@theorem(theory="real")
def real_geq_leq(x: real):
    show((x >= 0) == (-1 * x <= 0))
    return auto


@theorem(theory="real")
def real_sub_both_sides_eq(c: real, x: real, y: real):
    show((x == y) == (x - c == y - c))
    return auto


@theorem(theory="real")
def real_sub_both_sides_le(c: real, x: real, y: real):
    show((x < y) == (x - c < y - c))
    return auto


@theorem(theory="real")
def real_sub_both_sides_leq(c: real, x: real, y: real):
    show((x <= y) == (x - c <= y - c))
    return auto


@theorem(theory="real")
def real_sub_both_sides_gt(c: real, x: real, y: real):
    show((x > y) == (x - c > y - c))
    return auto


@theorem(theory="real")
def real_sub_both_sides_geq(c: real, x: real, y: real):
    show((x >= y) == (x - c >= y - c))
    return auto


@theorem(theory="real")
def real_gt_to_geq(D: real, l: real, x: real):
    given(x > l)
    show(any(implies(D > 0, x >= l + D) for D in real))
    if real(0) > 0:
        _: x >= l + 0 = linarith
    return by(witness=0)


@theorem(theory="real")
def real_dec_upper_bound1(l: real, u: real, v: real, x: real):
    given(x <= u - l, x <= v - l, u <= v)
    show(x <= u - l)
    return auto


@theorem(theory="real")
def real_dec_upper_bound2(l: real, u: real, v: real, x: real):
    given(x <= u - l, x <= v, u <= v)
    show(x <= u - l)
    return auto


@theorem(theory="real")
def real_dec_upper_bound3(l: real, u: real, v: real, x: real):
    given(x <= u, x <= v - l, u <= v)
    show(x <= u)
    return auto


@theorem(theory="real")
def real_comp_contr3(l: real, u: real, v: real, x: real):
    given(l > 0, x <= u - l, x >= v, u - l < v)
    show(False)
    return L.real_comp_contr1


@theorem(theory="real")
def real_comp_contr4(l: real, u: real, v: real, x: real):
    given(l > 0, x <= u, x >= v + l, u < v + l)
    show(False)
    return L.real_comp_contr1


@theorem(theory="real")
def real_comp_contr5(l: real, u: real, v: real, x: real):
    given(l > 0, x <= u - l, x >= v + l, u - l < v + l)
    show(False)
    return L.real_comp_contr1


@theorem(theory="real")
def real_inc_lower_bound1(l: real, u: real, v: real, x: real):
    given(x >= u + l, x >= v + l, u >= v)
    show(x >= u + l)
    return auto


@theorem(theory="real")
def real_inc_lower_bound2(l: real, u: real, v: real, x: real):
    given(x >= u + l, x >= v, u >= v)
    show(x >= u + l)
    return auto


@theorem(theory="real")
def real_inc_lower_bound3(l: real, u: real, v: real, x: real):
    given(x >= u, x >= v + l, u >= v)
    show(x >= u)
    return auto


@theorem(theory="real")
def real_less_to_leq(l: real, u: real, x: real):
    given(x < u)
    show(any(x <= u - l for l in real))
    le: x <= u - 0 = linarith
    return by(witness=0)


@theorem(theory="real")
def real_greater_to_geq(l: real, u: real, x: real):
    given(x > l)
    show(any(x >= l + u for u in real))
    ge: x >= l + 0 = linarith
    return by(witness=0)


@theorem(theory="real")
def real_leq_conj_exists(Q: Pred[real], u: real, x: real):
    given(h=x <= u, q=any(Q(t) for t in real))
    show(any((x <= u) & Q(t1) for t1 in real))
    t = choose(q)
    both: (x <= u) & Q(t) = auto
    return by(witness=t)


@theorem(theory="real")
def real_geq_refl(x: real):
    show(x >= x)
    return auto


@theorem(theory="real")
def real_leq_or_not_less(b: real, x: real):
    show((x >= b) | ~(x > b))
    return auto


@theorem(theory="real")
def real_geq_or_not_gt(b: real, x: real):
    show((x <= b) | ~(x < b))
    return auto


@theorem(theory="real")
def real_geq_sym(x: real, y: real):
    show((x >= y) | (y >= x))
    return auto


@theorem(theory="real")
def real_leq_sym(x: real, y: real):
    show((x <= y) | (y <= x))
    return auto


@theorem(theory="real")
def real_not_geq(x: real, y: real):
    show(~(x >= y) == (x < y))
    return auto


@theorem(theory="real")
def real_simplex_delta1(delta: real, x: real):
    given(delta > 0, x <= 0)
    show(delta > x)
    return auto


@theorem(theory="real")
def real_simplex_delta2(x: real, y: real, z: real):
    show((x - y < z) == (y > x - z))
    return auto


@theorem(theory="real")
def real_simplex_delta3(c: real, x: real, y: real):
    given(c > 0)
    show((c * x > y) == (x > 1 / c * y))
    ne: ~(c == 0) = L.real_gt_to_neq
    one: 1 / c * c == 1 = L.real_div_rmul
    ck: c * (1 / c * y) == 1 / c * c * y == 1 * y == y = by(ring, one, L.real_mul_lid)
    if c * x > y:
        if x <= 1 / c * y:
            _: c * x <= c * (1 / c * y) = L.real_geq_mul_pos
            _: x > 1 / c * y = linarith
        else:
            _: x > 1 / c * y = linarith
    if x > 1 / c * y:
        gap: 0 < x - 1 / c * y = linarith
        pos: 0 < c * (x - 1 / c * y) = L.real_lt_mul
        split: c * (x - 1 / c * y) == c * x - c * (1 / c * y) = ring
        _: c * x > y = linarith
    return L.iffI


@theorem(theory="real")
def real_not_gt(x: real, y: real):
    show(~(x > y) == (x <= y))
    return auto


@theorem(theory="real")
def real_neg_lt(x: real, y: real):
    show(~(x < y) == (x >= y))
    return auto


@theorem(theory="real")
def real_divides_larger_1(x: real, y: real):
    given(y >= 1, x > 0)
    show(x >= x / y)
    pos: y > 0 = linarith
    ne: ~(y == 0) = L.real_gt_to_neq
    if x / y > 0:
        chain: x / y == x / y * 1 <= x / y * y == x = by(L.real_mul_rid, L.real_geq_mul_pos, L.real_div_rmul)
    else:
        _: x / y <= x = linarith


@theorem(theory="real")
def min_greater_0(x: real, y: real):
    given(x > 0, y > 0)
    show(min(x, y) > 0)
    return auto


@theorem(theory="real")
def both_geq_min(x: real, y: real, z: real):
    given(min(x, y) >= z)
    show((x >= z) & (y >= z))
    return auto


@theorem(theory="real")
def max_less_0(x: real, y: real):
    given(x < 0, y < 0)
    show(max(x, y) < 0)
    return auto


@theorem(theory="real")
def real_neg_divides_larger_1(x: real, y: real):
    given(y >= 1, x < 0)
    show(x <= x / y)
    pos: y > 0 = linarith
    ne: ~(y == 0) = L.real_gt_to_neq
    if x / y < 0:
        chain: x == x / y * y <= x / y * 1 == x / y = by(L.real_div_rmul, L.real_leq_mul_neg, L.real_mul_rid)
    else:
        _: x <= x / y = linarith


@theorem(theory="real")
def both_leq_max(x: real, y: real, z: real):
    given(max(x, y) <= z)
    show((x <= z) & (y <= z))
    return auto


@theorem(theory="real")
def real_neg_div_pos(x: real, y: real):
    given(x < 0, y > 0)
    show(x / y < 0)
    ne: ~(y == 0) = L.real_gt_to_neq
    if x / y >= 0:
        y0: 0 <= y = linarith
        chain: 0 <= x / y * y == x = by(L.real_le_mul, L.real_div_rmul)
        _: x / y < 0 = linarith
    else:
        _: x / y < 0 = linarith


@theorem(theory="real")
def max_min(x: real, y: real):
    show(max(-y, -x) == -min(x, y))
    return auto


@theorem(theory="real")
def min_pos(x: real, y: real):
    given(x > 0, y > 0)
    show(min(x, y) > 0)
    return auto


@theorem(theory="real")
def real_zero_minus(x: real):
    show(0 - x == -x)
    return auto


@theorem(theory="real")
def real_gt_neg_lt(x: real, y: real):
    show((x > y) == (~(x <= y)))
    return L.real_not_leq


# Two statements that are stored after the facts they follow from: ``real_gt_mul`` after
# ``real_lt_mul``, ``real_ge_divide`` after ``real_lt_inv``.


@theorem(theory="real")
def real_gt_mul(x: real, y: real):
    given(hx=x > 0, hy=y > 0)
    show(x * y > 0)
    return L.real_lt_mul


@theorem(theory="real")
def real_ge_divide(x: real, y: real):
    given(hx=x >= 0, hy=y > 0)
    show(x / y >= 0)
    i: 0 < real_inverse(y) = L.real_lt_inv
    i2: 0 <= real_inverse(y) = L.real_lt_imp_le
    m: 0 <= x * real_inverse(y) = L.real_le_mul
    return by(L.real_divide_def, m)
