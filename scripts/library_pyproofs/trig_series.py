# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``trig_series`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem  # noqa: F401


@theorem(theory="trig_series")
def sin_series(x: real):
    show(real_sums(lambda k: power(real(-1), k) / of_nat(fact(2 * k + 1)) * power(x, 2 * k + 1), sin(x), univ))
    s0: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), sin(x), from_(0)) = L.sin_sums
    u: from_(0) == univ = L.from_0
    s: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), sin(x), univ) = by(u, s0)
    for n in nat:
        if even(n):
            o: ~odd(n) = L.not_odd
            a: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == 0 = L.if_P
            b: IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0) == 0 = L.if_not_P
            assert IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0), by(linarith, a, b)
        else:
            o1: odd(n) = L.not_even
            a1: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)) = L.if_not_P
            b1: IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0) == power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)) = L.if_P
            assert IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0), by(linarith, a1, b1)
    t: real_sums(lambda n: IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0), sin(x), univ) = by(L.real_sums_ext, s)
    v: real_sums(lambda k: power(real(-1), nat_divide(2 * k + 1 - 1, 2)) * power(x, 2 * k + 1) / of_nat(fact(2 * k + 1)), sin(x), univ) = by(L.real_sums_image_odd, t)
    for k in nat:
        p: nat(0) < 2 = by(linarith)
        q: 2 * k + 1 - 1 == k * 2 + 0 = by(linarith)
        d: nat_divide(2 * k + 1 - 1, 2) == k = by(L.div_uniq, q, p)
        assert power(real(-1), nat_divide(2 * k + 1 - 1, 2)) * power(x, 2 * k + 1) / of_nat(fact(2 * k + 1)) == power(real(-1), k) * power(x, 2 * k + 1) / of_nat(fact(2 * k + 1)) == power(real(-1), k) / of_nat(fact(2 * k + 1)) * power(x, 2 * k + 1), by(d, L.real_mul_div_swap)
    return by(L.real_sums_ext, v)


@theorem(theory="trig_series")
def cos_series(x: real):
    show(real_sums(lambda k: power(real(-1), k) / of_nat(fact(2 * k)) * power(x, 2 * k), cos(x), univ))
    s0: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), cos(x), from_(0)) = L.cos_sums
    u: from_(0) == univ = L.from_0
    s: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), cos(x), univ) = by(u, s0)
    v: real_sums(lambda k: power(real(-1), nat_divide(2 * k, 2)) * power(x, 2 * k) / of_nat(fact(2 * k)), cos(x), univ) = by(L.real_sums_image_even, s)
    for k in nat:
        p: nat(0) < 2 = by(linarith)
        q: 2 * k == k * 2 + 0 = by(linarith)
        d: nat_divide(2 * k, 2) == k = by(L.div_uniq, q, p)
        assert power(real(-1), nat_divide(2 * k, 2)) * power(x, 2 * k) / of_nat(fact(2 * k)) == power(real(-1), k) * power(x, 2 * k) / of_nat(fact(2 * k)) == power(real(-1), k) / of_nat(fact(2 * k)) * power(x, 2 * k), by(d, L.real_mul_div_swap)
    return by(L.real_sums_ext, v)


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []
