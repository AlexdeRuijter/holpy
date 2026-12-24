# ruff: noqa: F821, F841  (F841: a step that only states a fact is a local name in pyproof)
"""Proofs of ``interval_arith`` theorems, in the order they are stored.

Each rule unfolds membership (``in_real_open_interval`` and the like), proves the two
bounds and folds them again. A rule for a decreasing function goes through the negated
interval or the matching antitone lemma.

At a boundary value (``c = 0``, ``n = 0``, ``p = 0``, ``a = 0``) the open rules need care:

- ``mult_interval_pos_open`` / ``_lopen`` / ``_ropen`` need ``c > 0``: ``0 * x`` is ``0``
- ``mult_interval_pos_pos_lopen_ropen`` needs ``c > 0``; for ``c = 0`` the product can be
  ``0``, so ``mult_interval_nonneg_lopen_ropen`` keeps the lower bound closed
- the ``nat_power`` and ``real_power`` rules need a nonzero exponent: ``x ^ 0`` is ``1``
- ``real_power_interval_neg_*`` needs ``a > 0``, because ``0 ^ p = 0``
- ``log_interval_open`` needs ``a > 0``, because ``log 0`` is an arbitrary real
"""

from __future__ import annotations

from holpy.pyproof import Fn, L, auto, by, given, linarith, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="interval_arith")
def add_interval_open(a: real, b: real, c: real, d: real, x: real, y: real):
    given(hx=x in real_open_interval(a, b), hy=y in real_open_interval(c, d))
    show(x + y in real_open_interval(a + c, b + d))
    bx = L.in_real_open_interval(hx)
    by_y = L.in_real_open_interval(hy)
    lower: a + c < x + y = linarith
    upper: x + y < b + d = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def add_interval_open_closed(a: real, b: real, c: real, d: real, x: real, y: real):
    given(hx=x in real_open_interval(a, b), hy=y in real_closed_interval(c, d))
    show(x + y in real_open_interval(a + c, b + d))
    bx = L.in_real_open_interval(hx)
    by_y = L.in_real_closed_interval(hy)
    lower: a + c < x + y = linarith
    upper: x + y < b + d = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def add_interval_closed_open(a: real, b: real, c: real, d: real, x: real, y: real):
    given(hx=x in real_closed_interval(a, b), hy=y in real_open_interval(c, d))
    show(x + y in real_open_interval(a + c, b + d))
    bx = L.in_real_closed_interval(hx)
    by_y = L.in_real_open_interval(hy)
    lower: a + c < x + y = linarith
    upper: x + y < b + d = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def add_interval_closed_lopen(a: real, b: real, c: real, d: real, x: real, y: real):
    given(hx=x in real_closed_interval(a, b), hy=y in real_lopen_interval(c, d))
    show(x + y in real_lopen_interval(a + c, b + d))
    bx = L.in_real_closed_interval(hx)
    by_y = L.in_real_lopen_interval(hy)
    lower: a + c < x + y = linarith
    upper: x + y <= b + d = linarith
    return by(L.in_real_lopen_interval, L.conjI)


@theorem(theory="interval_arith")
def add_interval_closed_ropen(a: real, b: real, c: real, d: real, x: real, y: real):
    given(hx=x in real_closed_interval(a, b), hy=y in real_ropen_interval(c, d))
    show(x + y in real_ropen_interval(a + c, b + d))
    bx = L.in_real_closed_interval(hx)
    by_y = L.in_real_ropen_interval(hy)
    lower: a + c <= x + y = linarith
    upper: x + y < b + d = linarith
    return by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def neg_interval_open(a: real, b: real, x: real):
    given(h=x in real_open_interval(a, b))
    show(-x in real_open_interval(-b, -a))
    bx = L.in_real_open_interval(h)
    lower: -b < -x = linarith
    upper: -x < -a = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def inverse_interval_pos_closed(a: real, b: real, x: real):
    given(ha=a > 0, h=x in real_closed_interval(a, b))
    show(real_inverse(x) in real_closed_interval(real_inverse(b), real_inverse(a)))
    bx = L.in_real_closed_interval(h)
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: real_inverse(b) <= real_inverse(x) = L.real_le_inv2
    upper: real_inverse(x) <= real_inverse(a) = L.real_le_inv2
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def inverse_interval_neg_closed(a: real, b: real, x: real):
    given(hb=b < 0, h=x in real_closed_interval(a, b))
    show(real_inverse(x) in real_closed_interval(real_inverse(b), real_inverse(a)))
    bx = L.in_real_closed_interval(h)
    b_neg: 0 < -b = linarith
    x_neg: 0 < -x = linarith
    bx_neg: -b <= -x = linarith
    xa_neg: -x <= -a = linarith
    inv_xb: real_inverse(-x) <= real_inverse(-b) = L.real_le_inv2
    inv_ax: real_inverse(-a) <= real_inverse(-x) = L.real_le_inv2
    neg_a: real_inverse(-a) == -real_inverse(a) = L.real_inv_neg
    neg_b: real_inverse(-b) == -real_inverse(b) = L.real_inv_neg
    neg_x: real_inverse(-x) == -real_inverse(x) = L.real_inv_neg
    lower: real_inverse(b) <= real_inverse(x) = linarith
    upper: real_inverse(x) <= real_inverse(a) = linarith
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def inverse_interval_pos_open(a: real, b: real, x: real):
    given(ha=a > 0, h=x in real_open_interval(a, b))
    show(real_inverse(x) in real_open_interval(real_inverse(b), real_inverse(a)))
    bx = L.in_real_open_interval(h)
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    lower: real_inverse(b) < real_inverse(x) = L.real_lt_inv2
    upper: real_inverse(x) < real_inverse(a) = L.real_lt_inv2
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def inverse_interval_neg_open(a: real, b: real, x: real):
    given(hb=b < 0, h=x in real_open_interval(a, b))
    show(real_inverse(x) in real_open_interval(real_inverse(b), real_inverse(a)))
    bx = L.in_real_open_interval(h)
    b_neg: 0 < -b = linarith
    x_neg: 0 < -x = linarith
    bx_neg: -b < -x = linarith
    xa_neg: -x < -a = linarith
    inv_xb: real_inverse(-x) < real_inverse(-b) = L.real_lt_inv2
    inv_ax: real_inverse(-a) < real_inverse(-x) = L.real_lt_inv2
    neg_a: real_inverse(-a) == -real_inverse(a) = L.real_inv_neg
    neg_b: real_inverse(-b) == -real_inverse(b) = L.real_inv_neg
    neg_x: real_inverse(-x) == -real_inverse(x) = L.real_inv_neg
    lower: real_inverse(b) < real_inverse(x) = linarith
    upper: real_inverse(x) < real_inverse(a) = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_pos_open(a: real, b: real, c: real, d: real, x: real, y: real):
    given(ha=a >= 0, hc=c >= 0, hx=x in real_open_interval(a, b), hy=y in real_open_interval(c, d))
    show(x * y in real_open_interval(a * c, b * d))
    bx = L.in_real_open_interval(hx)
    by_y = L.in_real_open_interval(hy)
    a0: 0 <= a = linarith
    c0: 0 <= c = linarith
    x0: 0 <= x = linarith
    y0: 0 <= y = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    cy: c < y = linarith
    yd: y < d = linarith
    lower: a * c < x * y = L.real_lt_mul2
    upper: x * y < b * d = L.real_lt_mul2
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_pos_closed(a: real, b: real, c: real, d: real, x: real, y: real):
    given(ha=a >= 0, hc=c >= 0,
          hx=x in real_closed_interval(a, b), hy=y in real_closed_interval(c, d))
    show(x * y in real_closed_interval(a * c, b * d))
    bx = L.in_real_closed_interval(hx)
    by_y = L.in_real_closed_interval(hy)
    a0: 0 <= a = linarith
    c0: 0 <= c = linarith
    x0: 0 <= x = linarith
    y0: 0 <= y = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    cy: c <= y = linarith
    yd: y <= d = linarith
    lower: a * c <= x * y = L.real_le_mul2
    upper: x * y <= b * d = L.real_le_mul2
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_neg_pos_open(a: real, b: real, c: real, d: real, x: real, y: real):
    given(hb=b <= 0, hc=c >= 0, hx=x in real_open_interval(a, b), hy=y in real_open_interval(c, d))
    show(x * y in real_open_interval(a * d, b * c))
    bx = L.in_real_open_interval(hx)
    by_y = L.in_real_open_interval(hy)
    b0: 0 <= -b = linarith
    x0: 0 <= -x = linarith
    c0: 0 <= c = linarith
    y0: 0 <= y = linarith
    xa: -x < -a = linarith
    bx_neg: -b < -x = linarith
    cy: c < y = linarith
    yd: y < d = linarith
    neg_upper: -x * y < -a * d = L.real_lt_mul2
    neg_lower: -b * c < -x * y = L.real_lt_mul2
    lower: a * d < x * y = linarith
    upper: x * y < b * c = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_closed(a: real, b: real, c: real, x: real):
    given(hc=c >= 0, h=x in real_closed_interval(a, b))
    show(c * x in real_closed_interval(c * a, c * b))
    bx = L.in_real_closed_interval(h)
    c0: 0 <= c = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: c * a <= c * x = L.real_le_lmul
    upper: c * x <= c * b = L.real_le_lmul
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_neg_closed(a: real, b: real, c: real, x: real):
    given(hc=c < 0, h=x in real_closed_interval(a, b))
    show(c * x in real_closed_interval(c * b, c * a))
    bx = L.in_real_closed_interval(h)
    c1: 0 <= -c = linarith
    xa: 0 <= x - a = linarith
    bx0: 0 <= b - x = linarith
    prod_xa: 0 <= -c * (x - a) = L.real_le_mul
    prod_bx: 0 <= -c * (b - x) = L.real_le_mul
    lower: c * b <= c * x = linarith
    upper: c * x <= c * a = linarith
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_neg_open(a: real, b: real, c: real, x: real):
    given(hc=c < 0, h=x in real_open_interval(a, b))
    show(c * x in real_open_interval(c * b, c * a))
    bx = L.in_real_open_interval(h)
    c0: 0 < -c = linarith
    xa: 0 < x - a = linarith
    bx0: 0 < b - x = linarith
    prod_xa: 0 < -c * (x - a) = L.real_lt_mul
    prod_bx: 0 < -c * (b - x) = L.real_lt_mul
    lower: c * b < c * x = linarith
    upper: c * x < c * a = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_neg_lopen(a: real, b: real, c: real, x: real):
    given(hc=c < 0, h=x in real_lopen_interval(a, b))
    show(c * x in real_ropen_interval(c * b, c * a))
    bx = L.in_real_lopen_interval(h)
    c0: 0 < -c = linarith
    c1: 0 <= -c = linarith
    xa: 0 < x - a = linarith
    bx0: 0 <= b - x = linarith
    prod_xa: 0 < -c * (x - a) = L.real_lt_mul
    prod_bx: 0 <= -c * (b - x) = L.real_le_mul
    lower: c * b <= c * x = linarith
    upper: c * x < c * a = linarith
    return by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_neg_ropen(a: real, b: real, c: real, x: real):
    given(hc=c < 0, h=x in real_ropen_interval(a, b))
    show(c * x in real_lopen_interval(c * b, c * a))
    bx = L.in_real_ropen_interval(h)
    c0: 0 < -c = linarith
    c1: 0 <= -c = linarith
    xa: 0 <= x - a = linarith
    bx0: 0 < b - x = linarith
    prod_xa: 0 <= -c * (x - a) = L.real_le_mul
    prod_bx: 0 < -c * (b - x) = L.real_lt_mul
    lower: c * b < c * x = linarith
    upper: c * x <= c * a = linarith
    return by(L.in_real_lopen_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_pos_closed(a: real, b: real, n: nat, x: real):
    given(ha=a >= 0, h=x in real_closed_interval(a, b))
    show(power(x, n) in real_closed_interval(power(a, n), power(b, n)))
    bx = L.in_real_closed_interval(h)
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: power(a, n) <= power(x, n) = L.real_pow_le2
    upper: power(x, n) <= power(b, n) = L.real_pow_le2
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_neg_even_closed(a: real, b: real, n: nat, x: real):
    given(hb=b <= 0, hn=even(n), h=x in real_closed_interval(a, b))
    show(power(x, n) in real_closed_interval(power(b, n), power(a, n)))
    bx = L.in_real_closed_interval(h)
    b0: 0 <= -b = linarith
    x0: 0 <= -x = linarith
    bx_neg: -b <= -x = linarith
    xa_neg: -x <= -a = linarith
    for t in real:
        even_power: power(-t, n) == power(t, n) = by((L.real_pow_neg, L.if_P))
    lower: power(b, n) == power(-b, n) <= power(-x, n) == power(x, n) = by(
        even_power, L.real_pow_le2, even_power)
    upper: power(x, n) == power(-x, n) <= power(-a, n) == power(a, n) = by(
        even_power, L.real_pow_le2, even_power)
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_neg_odd_closed(a: real, b: real, n: nat, x: real):
    given(hb=b <= 0, hn=odd(n), h=x in real_closed_interval(a, b))
    show(power(x, n) in real_closed_interval(power(a, n), power(b, n)))
    bx = L.in_real_closed_interval(h)
    b0: 0 <= -b = linarith
    x0: 0 <= -x = linarith
    bx_neg: -b <= -x = linarith
    xa_neg: -x <= -a = linarith
    not_even: ~even(n) = by(L.not_even)
    for t in real:
        odd_power: power(-t, n) == -power(t, n) = by((L.real_pow_neg, L.if_not_P))
    neg_upper: -power(b, n) == power(-b, n) <= power(-x, n) == -power(x, n) = by(
        odd_power, L.real_pow_le2, odd_power)
    neg_lower: -power(x, n) == power(-x, n) <= power(-a, n) == -power(a, n) = by(
        odd_power, L.real_pow_le2, odd_power)
    lower: power(a, n) <= power(x, n) = linarith
    upper: power(x, n) <= power(b, n) = linarith
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_neg_odd_open(a: real, b: real, n: nat, x: real):
    given(hb=b <= 0, hn=odd(n), h=x in real_open_interval(a, b))
    show(power(x, n) in real_open_interval(power(a, n), power(b, n)))
    bx = L.in_real_open_interval(h)
    ax: a < x = linarith
    xb: x < b = linarith
    lower: power(a, n) < power(x, n) = L.real_pow_lt2_odd
    upper: power(x, n) < power(b, n) = L.real_pow_lt2_odd
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def real_power_interval_pos_closed(a: real, b: real, p: real, x: real):
    given(hp=p >= 0, ha=a >= 0, h=x in real_closed_interval(a, b))
    show(power(x, p) in real_closed_interval(power(a, p), power(b, p)))
    bx = L.in_real_closed_interval(h)
    p0: 0 <= p = linarith
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: power(a, p) <= power(x, p) = L.rpow_le2
    upper: power(x, p) <= power(b, p) = L.rpow_le2
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def real_power_interval_neg_closed(a: real, b: real, p: real, x: real):
    given(hp=p < 0, ha=a > 0, h=x in real_closed_interval(a, b))
    show(power(x, p) in real_closed_interval(power(b, p), power(a, p)))
    bx = L.in_real_closed_interval(h)
    q0: 0 <= -p = linarith
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    pp: -(-p) == p = linarith
    for t in real:
        inv_power: power(t, p) == power(t, -(-p)) == real_inverse(power(t, -p)) = by(pp, L.rpow_neg)
    a_power: 0 < power(a, -p) = L.rpow_pos_lt
    x_power: 0 < power(x, -p) = L.rpow_pos_lt
    ax_power: power(a, -p) <= power(x, -p) = L.rpow_le2
    xb_power: power(x, -p) <= power(b, -p) = L.rpow_le2
    lower: power(b, p) == real_inverse(power(b, -p)) \
            <= real_inverse(power(x, -p)) == power(x, p) = by(
        inv_power, L.real_le_inv2, inv_power)
    upper: power(x, p) == real_inverse(power(x, -p)) \
            <= real_inverse(power(a, -p)) == power(a, p) = by(
        inv_power, L.real_le_inv2, inv_power)
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def log_interval_closed(a: real, b: real, x: real):
    given(ha=a > 0, h=x in real_closed_interval(a, b))
    show(log(x) in real_closed_interval(log(a), log(b)))
    bx = L.in_real_closed_interval(h)
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: log(a) <= log(x) = L.log_mono_le_imp
    upper: log(x) <= log(b) = L.log_mono_le_imp
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def exp_interval_closed(a: real, b: real, x: real):
    given(h=x in real_closed_interval(a, b))
    show(exp(x) in real_closed_interval(exp(a), exp(b)))
    bx = L.in_real_closed_interval(h)
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: exp(a) <= exp(x) = L.real_exp_mono_le
    upper: exp(x) <= exp(b) = L.real_exp_mono_le
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def exp_interval_open(a: real, b: real, x: real):
    given(h=x in real_open_interval(a, b))
    show(exp(x) in real_open_interval(exp(a), exp(b)))
    bx = L.in_real_open_interval(h)
    ax: a < x = linarith
    xb: x < b = linarith
    lower: exp(a) < exp(x) = L.real_exp_mono_lt
    upper: exp(x) < exp(b) = L.real_exp_mono_lt
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def sin_interval_main_closed(a: real, b: real, x: real):
    given(ha=a >= -pi / 2, hb=b <= pi / 2, h=x in real_closed_interval(a, b))
    show(sin(x) in real_closed_interval(sin(a), sin(b)))
    bx = L.in_real_closed_interval(h)
    a0: -(pi / 2) <= a = linarith
    x0: -(pi / 2) <= x = linarith
    x1: x <= pi / 2 = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: sin(a) <= sin(x) = L.sin_mono_le
    upper: sin(x) <= sin(b) = L.sin_mono_le
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def sin_interval_main_open(a: real, b: real, x: real):
    given(ha=a >= -pi / 2, hb=b <= pi / 2, h=x in real_open_interval(a, b))
    show(sin(x) in real_open_interval(sin(a), sin(b)))
    bx = L.in_real_open_interval(h)
    a0: -(pi / 2) <= a = linarith
    x0: -(pi / 2) <= x = linarith
    x1: x <= pi / 2 = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    lower: sin(a) < sin(x) = L.sin_mono_lt
    upper: sin(x) < sin(b) = L.sin_mono_lt
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def sin_interval_pos_closed(a: real, b: real, x: real):
    given(ha=a >= 0, hb=b <= pi, h=x in real_closed_interval(a, b))
    show(sin(x) in real_closed_interval(0, 1))
    bx = L.in_real_closed_interval(h)
    x0: 0 <= x = linarith
    x1: x <= pi = linarith
    lower: 0 <= sin(x) = L.sin_pos_pi_le
    upper: sin(x) <= 1 = L.sin_ubound
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def sin_interval_pos_open(a: real, b: real, x: real):
    given(ha=a >= 0, hb=b <= pi, h=x in real_open_interval(a, b))
    show(sin(x) in real_closed_interval(0, 1))
    bx = L.in_real_open_interval(h)
    x0: 0 <= x = linarith
    x1: x <= pi = linarith
    lower: 0 <= sin(x) = L.sin_pos_pi_le
    upper: sin(x) <= 1 = L.sin_ubound
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def cos_interval_main_closed(a: real, b: real, x: real):
    given(ha=a >= 0, hb=b <= pi, h=x in real_closed_interval(a, b))
    show(cos(x) in real_closed_interval(cos(b), cos(a)))
    bx = L.in_real_closed_interval(h)
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    x1: x <= pi = linarith
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: cos(b) <= cos(x) = L.cos_mono_le
    upper: cos(x) <= cos(a) = L.cos_mono_le
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def cos_interval_main_open(a: real, b: real, x: real):
    given(ha=a >= 0, hb=b <= pi, h=x in real_open_interval(a, b))
    show(cos(x) in real_open_interval(cos(b), cos(a)))
    bx = L.in_real_open_interval(h)
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    x1: x <= pi = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    lower: cos(b) < cos(x) = L.cos_mono_lt
    upper: cos(x) < cos(a) = L.cos_mono_lt
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def cos_interval_pos_closed(a: real, b: real, x: real):
    given(ha=a >= -pi / 2, hb=b <= pi / 2, h=x in real_closed_interval(a, b))
    show(cos(x) in real_closed_interval(0, 1))
    bx = L.in_real_closed_interval(h)
    x0: -(pi / 2) <= x = linarith
    x1: x <= pi / 2 = linarith
    lower: 0 <= cos(x) = L.cos_pos_pi_le
    upper: cos(x) <= 1 = L.cos_ubound
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def cos_interval_pos_open(a: real, b: real, x: real):
    given(ha=a >= -pi / 2, hb=b <= pi / 2, h=x in real_open_interval(a, b))
    show(cos(x) in real_lopen_interval(0, 1))
    bx = L.in_real_open_interval(h)
    x0: -(pi / 2) < x = linarith
    x1: x < pi / 2 = linarith
    lower: 0 < cos(x) = L.cos_pos_pi
    upper: cos(x) <= 1 = L.cos_ubound
    return by(L.in_real_lopen_interval, L.conjI)


@theorem(theory="interval_arith")
def atn_interval_closed(a: real, b: real, x: real):
    given(h=x in real_closed_interval(a, b))
    show(atn(x) in real_closed_interval(atn(a), atn(b)))
    bx = L.in_real_closed_interval(h)
    ax: a <= x = linarith
    xb: x <= b = linarith
    lower: atn(a) <= atn(x) = L.atn_mono_le_eq
    upper: atn(x) <= atn(b) = L.atn_mono_le_eq
    return by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def atn_interval_open(a: real, b: real, x: real):
    given(h=x in real_open_interval(a, b))
    show(atn(x) in real_open_interval(atn(a), atn(b)))
    bx = L.in_real_open_interval(h)
    ax: a < x = linarith
    xb: x < b = linarith
    lower: atn(a) < atn(x) = L.atn_mono_lt_eq
    upper: atn(x) < atn(b) = L.atn_mono_lt_eq
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def split_interval_closed(I1: Set[real], I2: Set[real], a: real, b: real, c: real,
                          f: Fn[real, real], x: real):
    given(hac=a <= c, hcb=c <= b,
          h1=implies(x in real_closed_interval(a, c), f(x) in I1),
          h2=implies(x in real_closed_interval(c, b), f(x) in I2),
          h=x in real_closed_interval(a, b))
    show(f(x) in I1 | I2)
    bx = L.in_real_closed_interval(h)
    ax: a <= x = linarith
    xb: x <= b = linarith
    if x <= c:
        left: x in real_closed_interval(a, c) = by(L.in_real_closed_interval, L.conjI)
        return by(auto, L.member_union_iff)
    else:
        cx: c <= x = linarith
        right: x in real_closed_interval(c, b) = by(L.in_real_closed_interval, L.conjI)
        return by(auto, L.member_union_iff)


@theorem(theory="interval_arith")
def split_interval_open(I1: Set[real], I2: Set[real], a: real, b: real, c: real,
                        f: Fn[real, real], x: real):
    given(hac=a <= c, hcb=c <= b,
          h1=implies(x in real_open_interval(a, c), f(x) in I1),
          h2=implies(x in real_ropen_interval(c, b), f(x) in I2),
          h=x in real_open_interval(a, b))
    show(f(x) in I1 | I2)
    bx = L.in_real_open_interval(h)
    ax: a < x = linarith
    xb: x < b = linarith
    if x < c:
        left: x in real_open_interval(a, c) = by(L.in_real_open_interval, L.conjI)
        return by(auto, L.member_union_iff)
    else:
        cx: c <= x = linarith
        right: x in real_ropen_interval(c, b) = by(L.in_real_ropen_interval, L.conjI)
        return by(auto, L.member_union_iff)


@theorem(theory="interval_arith")
def closed_interval_union(a: real, b: real, c: real, d: real):
    show(real_closed_interval(a, b) | real_closed_interval(c, d)
         <= real_closed_interval(min(a, c), max(b, d)))
    min_a: a >= min(a, c) = L.real_greater_min
    min_c: min(a, c) == min(c, a) <= c = by(L.real_min_comm, L.real_greater_min)
    b_max: b <= max(b, d) = L.real_less_max
    d_max: d <= max(d, b) == max(b, d) = by(L.real_less_max, L.real_max_comm)
    for x in real_closed_interval(a, b) | real_closed_interval(c, d):
        cases: ((x in real_closed_interval(a, b)) | (x in real_closed_interval(c, d))) \
            = L.member_union_iff
        if x in real_closed_interval(a, b):
            bx: (a <= x) & (x <= b) = L.in_real_closed_interval
            lower: min(a, c) <= x = linarith
            upper: x <= max(b, d) = linarith
            member: x in real_closed_interval(min(a, c), max(b, d)) = by(
                L.in_real_closed_interval, L.conjI)
        elif x in real_closed_interval(c, d):
            bx: (c <= x) & (x <= d) = L.in_real_closed_interval
            lower: min(a, c) <= x = linarith
            upper: x <= max(b, d) = linarith
            member: x in real_closed_interval(min(a, c), max(b, d)) = by(
                L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def open_ropen_interval_union1(a: real, b: real, c: real, d: real):
    given(hca=c <= a)
    show(real_open_interval(a, b) | real_ropen_interval(c, d)
         <= real_ropen_interval(c, max(b, d)))
    b_max: b <= max(b, d) = L.real_less_max
    d_max: d <= max(d, b) == max(b, d) = by(L.real_less_max, L.real_max_comm)
    for x in real_open_interval(a, b) | real_ropen_interval(c, d):
        cases: ((x in real_open_interval(a, b)) | (x in real_ropen_interval(c, d))) \
            = L.member_union_iff
        if x in real_open_interval(a, b):
            bx: (a < x) & (x < b) = L.in_real_open_interval
            lower: c <= x = linarith
            upper: x < max(b, d) = linarith
            member: x in real_ropen_interval(c, max(b, d)) = by(L.in_real_ropen_interval, L.conjI)
        elif x in real_ropen_interval(c, d):
            bx: (c <= x) & (x < d) = L.in_real_ropen_interval
            lower: c <= x = linarith
            upper: x < max(b, d) = linarith
            member: x in real_ropen_interval(c, max(b, d)) = by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def open_ropen_interval_union2(a: real, b: real, c: real, d: real):
    given(hac=a < c)
    show(real_open_interval(a, b) | real_ropen_interval(c, d)
         <= real_open_interval(a, max(b, d)))
    b_max: b <= max(b, d) = L.real_less_max
    d_max: d <= max(d, b) == max(b, d) = by(L.real_less_max, L.real_max_comm)
    for x in real_open_interval(a, b) | real_ropen_interval(c, d):
        cases: ((x in real_open_interval(a, b)) | (x in real_ropen_interval(c, d))) \
            = L.member_union_iff
        if x in real_open_interval(a, b):
            bx: (a < x) & (x < b) = L.in_real_open_interval
            lower: a < x = linarith
            upper: x < max(b, d) = linarith
            member: x in real_open_interval(a, max(b, d)) = by(L.in_real_open_interval, L.conjI)
        elif x in real_ropen_interval(c, d):
            bx: (c <= x) & (x < d) = L.in_real_ropen_interval
            lower: a < x = linarith
            upper: x < max(b, d) = linarith
            member: x in real_open_interval(a, max(b, d)) = by(L.in_real_open_interval, L.conjI)

# The rules below were false at a boundary value until their premises were corrected.
# The two inclusions and mult_interval_nonneg_lopen_ropen cover those boundary values.
NEW += [
    ("const_interval", {
        "name": "real_interval_lopen_subset_closed", "ty": "thm",
        "vars": {"a": "real", "b": "real"},
        "prop": "real_lopen_interval a b ⊆ real_closed_interval a b"}),
    ("real_interval_lopen_subset_closed", {
        "name": "real_interval_ropen_subset_closed", "ty": "thm",
        "vars": {"a": "real", "b": "real"},
        "prop": "real_ropen_interval a b ⊆ real_closed_interval a b"}),
    ("mult_interval_pos_pos_lopen_ropen", {
        "name": "mult_interval_nonneg_lopen_ropen", "ty": "thm",
        "vars": {"a": "real", "b": "real", "c": "real", "d": "real", "x": "real", "y": "real"},
        "prop": ["a ≥ 0 ", "⟶ c ≥ 0 ", "   ⟶ x ∈ real_lopen_interval a b ",
                 "      ⟶ y ∈ real_ropen_interval c d ⟶ x * y ∈ real_ropen_interval (a * c) (b * d)"]}),
]


@theorem(theory="interval_arith")
def real_interval_lopen_subset_closed(a: real, b: real):
    show(real_lopen_interval(a, b) <= real_closed_interval(a, b))
    for x in real_lopen_interval(a, b):
        bx: (a < x) & (x <= b) = L.in_real_lopen_interval
        lower: a <= x = linarith
        upper: x <= b = linarith
        member: x in real_closed_interval(a, b) = by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def real_interval_ropen_subset_closed(a: real, b: real):
    show(real_ropen_interval(a, b) <= real_closed_interval(a, b))
    for x in real_ropen_interval(a, b):
        bx: (a <= x) & (x < b) = L.in_real_ropen_interval
        lower: a <= x = linarith
        upper: x <= b = linarith
        member: x in real_closed_interval(a, b) = by(L.in_real_closed_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_pos_lopen_ropen(a: real, b: real, c: real, d: real, x: real, y: real):
    given(ha=a >= 0, hc=c > 0, hx=x in real_lopen_interval(a, b), hy=y in real_ropen_interval(c, d))
    show(x * y in real_open_interval(a * c, b * d))
    bx = L.in_real_lopen_interval(hx)
    by_y = L.in_real_ropen_interval(hy)
    a0: 0 <= a = linarith
    b_pos: 0 < b = linarith
    c_pos: 0 < c = linarith
    x0: 0 <= x = linarith
    ax: 0 < x - a = linarith
    xb: 0 <= b - x = linarith
    cy: 0 <= y - c = linarith
    yd: 0 < d - y = linarith
    y0: 0 <= y = linarith
    prod_ax: 0 < (x - a) * c = L.real_lt_mul
    prod_cy: 0 <= x * (y - c) = L.real_le_mul
    prod_xb: 0 <= (b - x) * y = L.real_le_mul
    prod_yd: 0 < b * (d - y) = L.real_lt_mul
    lower: a * c < x * y = linarith
    upper: x * y < b * d = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_nonneg_lopen_ropen(a: real, b: real, c: real, d: real, x: real, y: real):
    given(ha=a >= 0, hc=c >= 0, hx=x in real_lopen_interval(a, b), hy=y in real_ropen_interval(c, d))
    show(x * y in real_ropen_interval(a * c, b * d))
    bx = L.in_real_lopen_interval(hx)
    by_y = L.in_real_ropen_interval(hy)
    b_pos: 0 < b = linarith
    a0: 0 <= a = linarith
    c0: 0 <= c = linarith
    ax: a <= x = linarith
    cy: c <= y = linarith
    y0: 0 <= y = linarith
    xb: 0 <= b - x = linarith
    yd: 0 < d - y = linarith
    prod_xb: 0 <= (b - x) * y = L.real_le_mul
    prod_yd: 0 < b * (d - y) = L.real_lt_mul
    lower: a * c <= x * y = L.real_le_mul2
    upper: x * y < b * d = linarith
    return by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_open(a: real, b: real, c: real, x: real):
    given(hc=c > 0, h=x in real_open_interval(a, b))
    show(c * x in real_open_interval(c * a, c * b))
    bx = L.in_real_open_interval(h)
    c0: 0 < c = linarith
    ax: 0 < x - a = linarith
    xb: 0 < b - x = linarith
    prod_ax: 0 < c * (x - a) = L.real_lt_mul
    prod_xb: 0 < c * (b - x) = L.real_lt_mul
    lower: c * a < c * x = linarith
    upper: c * x < c * b = linarith
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_lopen(a: real, b: real, c: real, x: real):
    given(hc=c > 0, h=x in real_lopen_interval(a, b))
    show(c * x in real_lopen_interval(c * a, c * b))
    bx = L.in_real_lopen_interval(h)
    c0: 0 < c = linarith
    c1: 0 <= c = linarith
    ax: 0 < x - a = linarith
    xb: 0 <= b - x = linarith
    prod_ax: 0 < c * (x - a) = L.real_lt_mul
    prod_xb: 0 <= c * (b - x) = L.real_le_mul
    lower: c * a < c * x = linarith
    upper: c * x <= c * b = linarith
    return by(L.in_real_lopen_interval, L.conjI)


@theorem(theory="interval_arith")
def mult_interval_pos_ropen(a: real, b: real, c: real, x: real):
    given(hc=c > 0, h=x in real_ropen_interval(a, b))
    show(c * x in real_ropen_interval(c * a, c * b))
    bx = L.in_real_ropen_interval(h)
    c0: 0 < c = linarith
    c1: 0 <= c = linarith
    ax: 0 <= x - a = linarith
    xb: 0 < b - x = linarith
    prod_ax: 0 <= c * (x - a) = L.real_le_mul
    prod_xb: 0 < c * (b - x) = L.real_lt_mul
    lower: c * a <= c * x = linarith
    upper: c * x < c * b = linarith
    return by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_pos_open(a: real, b: real, n: nat, x: real):
    given(hn=~(n == 0), ha=a >= 0, h=x in real_open_interval(a, b))
    show(power(x, n) in real_open_interval(power(a, n), power(b, n)))
    bx = L.in_real_open_interval(h)
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    lower: power(a, n) < power(x, n) = L.real_pow_lt2
    upper: power(x, n) < power(b, n) = L.real_pow_lt2
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_pos_lopen(a: real, b: real, n: nat, x: real):
    given(hn=~(n == 0), ha=a >= 0, h=x in real_lopen_interval(a, b))
    show(power(x, n) in real_lopen_interval(power(a, n), power(b, n)))
    bx = L.in_real_lopen_interval(h)
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a < x = linarith
    xb: x <= b = linarith
    lower: power(a, n) < power(x, n) = L.real_pow_lt2
    upper: power(x, n) <= power(b, n) = L.real_pow_le2
    return by(L.in_real_lopen_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_pos_ropen(a: real, b: real, n: nat, x: real):
    given(hn=~(n == 0), ha=a >= 0, h=x in real_ropen_interval(a, b))
    show(power(x, n) in real_ropen_interval(power(a, n), power(b, n)))
    bx = L.in_real_ropen_interval(h)
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a <= x = linarith
    xb: x < b = linarith
    lower: power(a, n) <= power(x, n) = L.real_pow_le2
    upper: power(x, n) < power(b, n) = L.real_pow_lt2
    return by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def nat_power_interval_neg_even_open(a: real, b: real, n: nat, x: real):
    given(hz=~(n == 0), hb=b <= 0, hn=even(n), h=x in real_open_interval(a, b))
    show(power(x, n) in real_open_interval(power(b, n), power(a, n)))
    bx = L.in_real_open_interval(h)
    b0: 0 <= -b = linarith
    x0: 0 <= -x = linarith
    bx_neg: -b < -x = linarith
    xa_neg: -x < -a = linarith
    for t in real:
        even_power: power(-t, n) == power(t, n) = by((L.real_pow_neg, L.if_P))
    lower: power(b, n) == power(-b, n) < power(-x, n) == power(x, n) = by(
        even_power, L.real_pow_lt2, even_power)
    upper: power(x, n) == power(-x, n) < power(-a, n) == power(a, n) = by(
        even_power, L.real_pow_lt2, even_power)
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def real_power_interval_pos_open(a: real, b: real, p: real, x: real):
    given(hp=p > 0, ha=a >= 0, h=x in real_open_interval(a, b))
    show(power(x, p) in real_open_interval(power(a, p), power(b, p)))
    bx = L.in_real_open_interval(h)
    p0: 0 < p = linarith
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    lower: power(a, p) < power(x, p) = L.rpow_lt2
    upper: power(x, p) < power(b, p) = L.rpow_lt2
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def real_power_interval_neg_open(a: real, b: real, p: real, x: real):
    given(hp=p < 0, ha=a > 0, h=x in real_open_interval(a, b))
    show(power(x, p) in real_open_interval(power(b, p), power(a, p)))
    bx = L.in_real_open_interval(h)
    q0: 0 < -p = linarith
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    pp: -(-p) == p = linarith
    for t in real:
        inv_power: power(t, p) == power(t, -(-p)) == real_inverse(power(t, -p)) = by(pp, L.rpow_neg)
    a_power: 0 < power(a, -p) = L.rpow_pos_lt
    x_power: 0 < power(x, -p) = L.rpow_pos_lt
    ax_power: power(a, -p) < power(x, -p) = L.rpow_lt2
    xb_power: power(x, -p) < power(b, -p) = L.rpow_lt2
    lower: power(b, p) == real_inverse(power(b, -p)) \
            < real_inverse(power(x, -p)) == power(x, p) = by(
        inv_power, L.real_lt_inv2, inv_power)
    upper: power(x, p) == real_inverse(power(x, -p)) \
            < real_inverse(power(a, -p)) == power(a, p) = by(
        inv_power, L.real_lt_inv2, inv_power)
    return by(L.in_real_open_interval, L.conjI)


@theorem(theory="interval_arith")
def real_power_interval_neg_lopen(a: real, b: real, p: real, x: real):
    given(hp=p < 0, ha=a > 0, h=x in real_lopen_interval(a, b))
    show(power(x, p) in real_ropen_interval(power(b, p), power(a, p)))
    bx = L.in_real_lopen_interval(h)
    q0: 0 < -p = linarith
    q1: 0 <= -p = linarith
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    a0: 0 <= a = linarith
    x0: 0 <= x = linarith
    ax: a < x = linarith
    xb: x <= b = linarith
    pp: -(-p) == p = linarith
    for t in real:
        inv_power: power(t, p) == power(t, -(-p)) == real_inverse(power(t, -p)) = by(pp, L.rpow_neg)
    a_power: 0 < power(a, -p) = L.rpow_pos_lt
    x_power: 0 < power(x, -p) = L.rpow_pos_lt
    ax_power: power(a, -p) < power(x, -p) = L.rpow_lt2
    xb_power: power(x, -p) <= power(b, -p) = L.rpow_le2
    lower: power(b, p) == real_inverse(power(b, -p)) \
            <= real_inverse(power(x, -p)) == power(x, p) = by(
        inv_power, L.real_le_inv2, inv_power)
    upper: power(x, p) == real_inverse(power(x, -p)) \
            < real_inverse(power(a, -p)) == power(a, p) = by(
        inv_power, L.real_lt_inv2, inv_power)
    return by(L.in_real_ropen_interval, L.conjI)


@theorem(theory="interval_arith")
def log_interval_open(a: real, b: real, x: real):
    given(ha=a > 0, h=x in real_open_interval(a, b))
    show(log(x) in real_open_interval(log(a), log(b)))
    bx = L.in_real_open_interval(h)
    a_pos: 0 < a = linarith
    x_pos: 0 < x = linarith
    ax: a < x = linarith
    xb: x < b = linarith
    lower: log(a) < log(x) = L.log_mono_lt_imp
    upper: log(x) < log(b) = L.log_mono_lt_imp
    return by(L.in_real_open_interval, L.conjI)
