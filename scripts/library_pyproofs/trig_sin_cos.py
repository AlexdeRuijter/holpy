# ruff: noqa: F821, F841
"""Proofs of ``trig_sin_cos`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = [
    ("taylor_sin", {"name": "div_mul_cancel_factor", "ty": "thm",
                    "vars": {"c": "real", "k": "real", "p": "real", "q": "real"},
                    "prop": "0 < k ⟶ c / (k * q) * (k * p * 1) = c / q * p"}),
    ("div_mul_cancel_factor", {"name": "sin_term_derivative", "ty": "thm", "vars": {"i": "nat", "t": "real"},
                               "prop": "has_real_derivative (λx. -1 ^ i / of_nat (fact (2 * i + 1)) * x ^ (2 * i + 1)) "
                                       "(-1 ^ i / of_nat (fact (2 * i)) * t ^ (2 * i)) (atreal t)"}),
]


@theorem(theory="trig_sin_cos")
def div_mul_cancel_factor(c: real, k: real, p: real, q: real):
    given(hk=0 < k)
    show(c / (k * q) * (k * p * 1) == c / q * p)
    kn: ~(k == 0) = by(arith, hk)
    c1: real_inverse(k) * k == 1 = L.real_mul_linv
    e1: c / (k * q) == c * (real_inverse(k) * real_inverse(q)) = by((L.real_divide_def, L.real_inv_mul))
    p1: k * p * 1 == k * p = L.real_mul_rid
    e2: c * (real_inverse(k) * real_inverse(q)) * (k * p) == (real_inverse(k) * k) * ((c * real_inverse(q)) * p) = ring
    e3: (real_inverse(k) * k) * ((c * real_inverse(q)) * p) == 1 * ((c * real_inverse(q)) * p) == (c * real_inverse(q)) * p == c / q * p = by(c1, L.real_mul_lid, L.real_divide_def)
    fin: c / (k * q) * (k * p * 1) == c * (real_inverse(k) * real_inverse(q)) * (k * p) == (real_inverse(k) * k) * ((c * real_inverse(q)) * p) == c / q * p = by((e1, p1), e2, e3)
    return fin


@theorem(theory="trig_sin_cos")
def sin_term_derivative(i: nat, t: real):
    show(has_real_derivative(lambda x: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(x, 2 * i + 1), power(-real(1), i) / of_nat(fact(2 * i)) * power(t, 2 * i), atreal(t)))
    d0: has_real_derivative(lambda x: x, 1, atreal(t)) = L.has_real_derivative_id
    d1: has_real_derivative(lambda x: power(x, 2 * i + 1), real(2 * i + 1) * power(t, 2 * i + 1 - 1) * 1, atreal(t)) = L.has_real_derivative_pow_atreal(d0)
    d2: has_real_derivative(lambda x: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(x, 2 * i + 1), power(-real(1), i) / of_nat(fact(2 * i + 1)) * (real(2 * i + 1) * power(t, 2 * i + 1 - 1) * 1), atreal(t)) = L.has_real_derivative_lmul_atreal(d1)
    n1: 2 * i + 1 - 1 == 2 * i = auto
    sn: 2 * i + 1 == Suc(2 * i) = auto
    fs: fact(2 * i + 1) == fact(Suc(2 * i)) == Suc(2 * i) * fact(2 * i) == (2 * i + 1) * fact(2 * i) = by(sn, L.fact_def_2, sn)
    fr: real(fact(2 * i + 1)) == real((2 * i + 1) * fact(2 * i)) == real(2 * i + 1) * real(fact(2 * i)) = by(fs, L.real_of_nat_mul)
    kp: 0 < 2 * i + 1 = auto
    k1: real(nat(0)) < real(2 * i + 1) = L.real_of_nat_lt
    k0: 0 < real(2 * i + 1) = by(L.real_zero_def, k1)
    v0: power(-real(1), i) / (real(2 * i + 1) * real(fact(2 * i))) * (real(2 * i + 1) * power(t, 2 * i) * 1) == power(-real(1), i) / of_nat(fact(2 * i)) * power(t, 2 * i) = L.div_mul_cancel_factor
    v: power(-real(1), i) / of_nat(fact(2 * i + 1)) * (real(2 * i + 1) * power(t, 2 * i + 1 - 1) * 1) == power(-real(1), i) / (real(2 * i + 1) * real(fact(2 * i))) * (real(2 * i + 1) * power(t, 2 * i) * 1) == power(-real(1), i) / of_nat(fact(2 * i)) * power(t, 2 * i) = by((n1, fr), v0)
    return by(v, d2)


@theorem(theory="trig_sin_cos")
def sin_pos_poly_upper_bound(n: nat, x: real):
    given(hx=0 <= x, hn=even(n))
    show(sin(x) <= sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(x, 2 * i + 1)))
    fin: finite(nat_interval(0, n)) = L.finite_natseg
    for y in real:
        for i in nat:
            if i in nat_interval(0, n):
                di: has_real_derivative(lambda z: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(z, 2 * i + 1), power(-real(1), i) / of_nat(fact(2 * i)) * power(y, 2 * i), atreal(y)) = L.sin_term_derivative
        ds: has_real_derivative(lambda z: sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(z, 2 * i + 1)), sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(y, 2 * i)), atreal(y)) = L.has_real_derivative_sum
        dn: has_real_derivative(sin, cos(y), atreal(y)) = L.has_real_derivative_sin
        dd: has_real_derivative(lambda z: sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(z, 2 * i + 1)) - sin(z), sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(y, 2 * i)) - cos(y), atreal(y)) = L.has_real_derivative_sub
        if y in real_closed_interval(0, x):
            dw: has_real_derivative(lambda z: sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(z, 2 * i + 1)) - sin(z), sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(y, 2 * i)) - cos(y), within(atreal(y), real_closed_interval(0, x))) = L.has_real_derivative_atreal_within
    mv: any(c in real_closed_interval(0, x) and sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(x, 2 * i + 1)) - sin(x) - (sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(real(0), 2 * i + 1)) - sin(0)) == (sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(c, 2 * i)) - cos(c)) * (x - 0) for c in real) = L.real_mvt_very_simple
    c = choose(mv)
    eq: sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(x, 2 * i + 1)) - sin(x) - (sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(real(0), 2 * i + 1)) - sin(0)) == (sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(c, 2 * i)) - cos(c)) * (x - 0) = auto
    for i in nat:
        if i in nat_interval(0, n):
            sn: 2 * i + 1 == Suc(2 * i) = auto
            p0: power(real(0), 2 * i + 1) == power(real(0), Suc(2 * i)) == 0 * power(real(0), 2 * i) == 0 = by(sn, L.real_nat_power_def_2, L.real_mul_lzero)
            tz: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(real(0), 2 * i + 1) == power(-real(1), i) / of_nat(fact(2 * i + 1)) * 0 == 0 = by(p0, L.real_mul_rzero)
    z: sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i + 1)) * power(real(0), 2 * i + 1)) == 0 = L.sum_eq_0
    s0: sin(0) == 0 = L.real_sin_0
    cb: cos(c) <= sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(c, 2 * i)) = L.cos_poly_upper_bound
    c0: 0 <= sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(c, 2 * i)) - cos(c) = linarith
    x0: 0 <= x - 0 = linarith
    pr: 0 <= (sum(nat_interval(0, n), lambda i: power(-real(1), i) / of_nat(fact(2 * i)) * power(c, 2 * i)) - cos(c)) * (x - 0) = L.real_le_mul
    return linarith
