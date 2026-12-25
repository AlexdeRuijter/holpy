# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``cramer`` theorems: Cramér's theorem for sums of bounded independent variables.

``cramer_lower`` and ``cramer_upper`` are the two bounds near a point ``x``, with the rate
``sup_u (u x - log E exp (u X))``. The lower bound does not change the measure: ``exp (t S)`` is at most
a constant times the indicator of the event, plus multiples of ``exp ((t + s) S)`` and
``exp ((t - s) S)`` (``tilt_point``), and the expectations of all four are known. The tilt ``t`` is a
point where ``u x - log E exp (u X) - d u^2`` is almost largest (``near_top``, ``top_slope``), so no
derivative and no maximum is needed."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import (Fn, L, arith, auto, by, choose, given, implies, linarith, nat, real,
                           ring, show, theorem)
from holpy.pyproof.library import (exp, has_expect, indep, log, pprod, prob_space, psum, random_var,
                                   sigma_algebra)

a = TypeVar("a")


@theorem(theory="cramer")
def mul_mono(x: real, y: real, z: real):
    h, k = given(x <= y, 0 <= z)
    show(z * x <= z * y)
    a1: 0 <= y - x = linarith(h)
    a2: 0 <= z * (y - x) = L.real_le_mul(k, a1)
    a3: z * (y - x) == z * y - z * x = ring
    return linarith(a2, a3)


@theorem(theory="cramer")
def exp_mono(x: real, y: real):
    h = given(x <= y)
    show(exp(x) <= exp(y))
    a1: (exp(x) <= exp(y)) == (x <= y) = L.real_exp_mono_le
    return by(auto, a1, h)


@theorem(theory="cramer")
def exp_quadratic(y: real):
    h = given(2 * y <= 1)
    show(exp(y) <= 1 + y + 2 * (y * y))
    k: 1 + -y <= exp(-y) = L.real_exp_le_x
    p: 0 < exp(y) = L.real_exp_pos_lt
    p0: 0 <= exp(y) = linarith(p)
    a1: exp(y) * (1 + -y) <= exp(y) * exp(-y) = mul_mono(k, p0)
    a2: exp(y) * exp(-y) == 1 = L.real_exp_neg_mul
    b: 0 <= y * y = L.real_le_square
    b0: 0 <= 1 - 2 * y = linarith(h)
    b1: 0 <= y * y * (1 - 2 * y) = L.real_le_mul(b, b0)
    if 1 + y + 2 * (y * y) < exp(y):
        n: 1 + y + 2 * (y * y) < exp(y)
        n1: 0 < exp(y) - (1 + y + 2 * (y * y)) = linarith(n)
        n2: 0 < 1 - y = linarith(h)
        n3: 0 < (1 - y) * (exp(y) - (1 + y + 2 * (y * y))) = L.real_lt_mul(n2, n1)
        n4: (1 - y) * (exp(y) - (1 + y + 2 * (y * y))) == exp(y) * (1 + -y) - 1 - y * y * (1 - 2 * y) = ring
        bad: False = linarith(n3, n4, a1, a2, b1)
    c: ~(1 + y + 2 * (y * y) < exp(y)) = auto
    return arith(c)


@theorem(theory="cramer")
def square_bound(x: real, K: real):
    h = given(abs(x) <= K)
    show(x * x <= K * K)
    a1: 0 <= K - x = arith(h)
    a2: 0 <= K + x = arith(h)
    a3: 0 <= (K - x) * (K + x) = L.real_le_mul(a1, a2)
    a4: (K - x) * (K + x) == K * K - x * x = ring
    return linarith(a3, a4)


@theorem(theory="cramer")
def product_bound(s: real, x: real, K: real):
    h, k = given(abs(x) <= K, 2 * (abs(s) * K) <= 1)
    show(2 * (s * x) <= 1)
    a0: 0 <= abs(s) = arith
    a1: abs(s) * abs(x) <= abs(s) * K = mul_mono(h, a0)
    a2: abs(s * x) == abs(s) * abs(x) = L.real_abs_mul
    a3: s * x <= abs(s * x) = arith
    return linarith(a1, a2, a3, k)


@theorem(theory="cramer")
def moment_slope(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], t: real, s: real, m: real, d: real, z: real, K: real):
    "The exponential moment at ``t + s`` is below its tangent at ``t`` plus a quadratic term."
    e, f, g, b, k = given(
        has_expect(M, P, lambda w: exp(t * X(w)), m),
        has_expect(M, P, lambda w: X(w) * exp(t * X(w)), d),
        has_expect(M, P, lambda w: exp((t + s) * X(w)), z),
        all(abs(X(w)) <= K for w in a),
        2 * (abs(s) * K) <= 1,
    )
    show(z <= m + s * d + 2 * (s * s * (K * K)) * m)
    f1: has_expect(M, P, lambda w: s * (X(w) * exp(t * X(w))), s * d) = L.expect_scale(f)
    e1: has_expect(M, P, lambda w: 2 * (s * s * (K * K)) * exp(t * X(w)), 2 * (s * s * (K * K)) * m) = L.expect_scale(e)
    g1: has_expect(M, P, lambda w: exp(t * X(w)) + s * (X(w) * exp(t * X(w))), m + s * d) = L.expect_add(e, f1)
    g2: has_expect(M, P, lambda w: exp(t * X(w)) + s * (X(w) * exp(t * X(w))) + 2 * (s * s * (K * K)) * exp(t * X(w)), m + s * d + 2 * (s * s * (K * K)) * m) = L.expect_add(g1, e1)
    for w in a:
        b0: abs(X(w)) <= K = b
        c0: 2 * (s * X(w)) <= 1 = product_bound(b0, k)
        c1: exp(s * X(w)) <= 1 + s * X(w) + 2 * (s * X(w) * (s * X(w))) = exp_quadratic(c0)
        c2: X(w) * X(w) <= K * K = square_bound(b0)
        c3: 0 <= s * s = L.real_le_square
        c4: s * s * (X(w) * X(w)) <= s * s * (K * K) = mul_mono(c2, c3)
        c5: s * X(w) * (s * X(w)) == s * s * (X(w) * X(w)) = ring
        c6: exp(s * X(w)) <= 1 + s * X(w) + 2 * (s * s * (K * K)) = linarith(c1, c4, c5)
        p: 0 <= exp(t * X(w)) = L.real_exp_pos_le
        q: exp(t * X(w)) * exp(s * X(w)) <= exp(t * X(w)) * (1 + s * X(w) + 2 * (s * s * (K * K))) = mul_mono(c6, p)
        q1: exp(t * X(w)) * (1 + s * X(w) + 2 * (s * s * (K * K))) == exp(t * X(w)) + s * (X(w) * exp(t * X(w))) + 2 * (s * s * (K * K)) * exp(t * X(w)) = ring
        r: (t + s) * X(w) == t * X(w) + s * X(w) = ring
        r1: exp((t + s) * X(w)) == exp(t * X(w) + s * X(w)) == exp(t * X(w)) * exp(s * X(w)) = by(r, L.real_exp_add)
        o: exp((t + s) * X(w)) <= exp(t * X(w)) + s * (X(w) * exp(t * X(w))) + 2 * (s * s * (K * K)) * exp(t * X(w)) = linarith(q, q1, r1)
    return L.expect_mono(g, g2, o)


@theorem(theory="cramer")
def log_below(m: real, z: real, u: real):
    p, q, h = given(0 < m, 0 < z, z <= m + m * u)
    show(log(z) <= log(m) + u)
    a1: 1 + u <= exp(u) = L.real_exp_le_x
    p0: 0 <= m = linarith(p)
    a2: m * (1 + u) <= m * exp(u) = mul_mono(a1, p0)
    a3: m * (1 + u) == m + m * u = ring
    a4: exp(log(m)) == m = L.exp_log(p)
    a5: exp(log(m) + u) == exp(log(m)) * exp(u) == m * exp(u) = by(L.real_exp_add, a4)
    a6: z <= exp(log(m) + u) = linarith(h, a2, a3, a5)
    a7: log(z) <= log(exp(log(m) + u)) = L.log_mono_le_imp(q, a6)
    a8: log(exp(log(m) + u)) == log(m) + u = L.log_exp
    return linarith(a7, a8)


@theorem(theory="cramer")
def log_moment_slope(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], t: real, s: real, m: real, b: real, z: real, K: real):
    "The logarithm of the exponential moment has the slope ``b = E (X exp (t X)) / E exp (t X)``."
    e, f, g, h, k = given(
        has_expect(M, P, lambda w: exp(t * X(w)), m),
        has_expect(M, P, lambda w: X(w) * exp(t * X(w)), b * m),
        has_expect(M, P, lambda w: exp((t + s) * X(w)), z),
        all(abs(X(w)) <= K for w in a),
        2 * (abs(s) * K) <= 1,
    )
    show(log(z) <= log(m) + (s * b + 2 * (s * s * (K * K))))
    p: 0 < m = L.expect_exp_pos(e)
    q: 0 < z = L.expect_exp_pos(g)
    a1: z <= m + s * (b * m) + 2 * (s * s * (K * K)) * m = moment_slope(e, f, g, h, k)
    a2: m + s * (b * m) + 2 * (s * s * (K * K)) * m == m + m * (s * b + 2 * (s * s * (K * K))) = ring
    a3: z <= m + m * (s * b + 2 * (s * s * (K * K))) = linarith(a1, a2)
    return log_below(p, q, a3)


@theorem(theory="cramer")
def expect_exp_same(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: real, t: real, n: nat):
    "The exponential moment of a sum of independent variables with the same moment ``m``."
    x, e = given(indep(M, P, X), all(has_expect(M, P, lambda w: exp(t * X(i, w)), m) for i in nat))
    show(has_expect(M, P, lambda w: exp(t * psum(lambda i: X(i, w), n)), exp(real(n) * log(m))))
    e0: has_expect(M, P, lambda w: exp(t * X(0, w)), m) = e
    mp: 0 < m = L.expect_exp_pos(e0)
    lm: exp(log(m)) == m = L.exp_log(mp)
    for i in nat:
        ei: has_expect(M, P, lambda w: exp(t * X(i, w)), m) = e
        e1: has_expect(M, P, lambda w: exp(t * X(i, w)), exp(log(m))) = by(lm, ei)
    k: has_expect(M, P, lambda w: exp(t * psum(lambda i: X(i, w), n)), pprod(lambda i: exp(log(m)), n)) = L.expect_exp_sum(x, e1)
    q: pprod(lambda i: exp(log(m)), n) == exp(real(n) * log(m)) = L.pprod_exp
    for w in a:
        o: exp(t * psum(lambda i: X(i, w), n)) == exp(t * psum(lambda i: X(i, w), n)) = L.eq_refl
    return L.expect_same(k, o, q)


@theorem(theory="cramer")
def tilt_point(S: real, t: real, s: real, b: real, e: real, N: real):
    h = given(0 <= s)
    show(exp(t * S) <= exp(N * (t * b + abs(t) * e)) * (real(1) if abs(S - N * b) < N * e else real(0)) + exp(-(s * (N * (b + e)))) * exp((t + s) * S) + exp(s * (N * (b - e))) * exp((t + -s) * S))
    q1: 0 <= exp(-(s * (N * (b + e)))) = L.real_exp_pos_le
    q2: 0 <= exp((t + s) * S) = L.real_exp_pos_le
    q3: 0 <= exp(s * (N * (b - e))) = L.real_exp_pos_le
    q4: 0 <= exp((t + -s) * S) = L.real_exp_pos_le
    p1: 0 <= exp(-(s * (N * (b + e)))) * exp((t + s) * S) = L.real_le_mul(q1, q2)
    p2: 0 <= exp(s * (N * (b - e))) * exp((t + -s) * S) = L.real_le_mul(q3, q4)
    if abs(S - N * b) < N * e:
        y: abs(S - N * b) < N * e
        i: (real(1) if abs(S - N * b) < N * e else real(0)) == 1 = L.if_P(y)
        y0: 0 <= abs(t) = arith
        y1: abs(S - N * b) <= N * e = linarith(y)
        y2: abs(t) * abs(S - N * b) <= abs(t) * (N * e) = mul_mono(y1, y0)
        y3: abs(t * (S - N * b)) == abs(t) * abs(S - N * b) = L.real_abs_mul
        y4: t * (S - N * b) <= abs(t * (S - N * b)) = arith
        y5: t * (S - N * b) == t * S - t * (N * b) = ring
        y6: N * (t * b + abs(t) * e) == t * (N * b) + abs(t) * (N * e) = ring
        y7: t * S <= N * (t * b + abs(t) * e) = linarith(y2, y3, y4, y5, y6)
        y8: exp(t * S) <= exp(N * (t * b + abs(t) * e)) = exp_mono(y7)
        y9: exp(N * (t * b + abs(t) * e)) * (real(1) if abs(S - N * b) < N * e else real(0)) == exp(N * (t * b + abs(t) * e)) * 1 == exp(N * (t * b + abs(t) * e)) = by(i, ring)
        r: exp(t * S) <= exp(N * (t * b + abs(t) * e)) * (real(1) if abs(S - N * b) < N * e else real(0)) + exp(-(s * (N * (b + e)))) * exp((t + s) * S) + exp(s * (N * (b - e))) * exp((t + -s) * S) = linarith(y8, y9, p1, p2)
    else:
        y: ~(abs(S - N * b) < N * e)
        i: (real(1) if abs(S - N * b) < N * e else real(0)) == 0 = L.if_not_P(y)
        y9: exp(N * (t * b + abs(t) * e)) * (real(1) if abs(S - N * b) < N * e else real(0)) == exp(N * (t * b + abs(t) * e)) * 0 == 0 = by(i, ring)
        g1: N * (b + e) == N * b + N * e = ring
        g2: N * (b - e) == N * b - N * e = ring
        if 0 <= S - N * b:
            u: 0 <= S - N * b
            u1: 0 <= S - N * (b + e) = arith(u, y, g1)
            u2: 0 <= s * (S - N * (b + e)) = L.real_le_mul(h, u1)
            u3: -(s * (N * (b + e))) + (t + s) * S == t * S + s * (S - N * (b + e)) = ring
            u4: t * S <= -(s * (N * (b + e))) + (t + s) * S = linarith(u2, u3)
            u5: exp(t * S) <= exp(-(s * (N * (b + e))) + (t + s) * S) = exp_mono(u4)
            u6: exp(-(s * (N * (b + e))) + (t + s) * S) == exp(-(s * (N * (b + e)))) * exp((t + s) * S) = L.real_exp_add
            r: exp(t * S) <= exp(N * (t * b + abs(t) * e)) * (real(1) if abs(S - N * b) < N * e else real(0)) + exp(-(s * (N * (b + e)))) * exp((t + s) * S) + exp(s * (N * (b - e))) * exp((t + -s) * S) = linarith(u5, u6, y9, p2)
        else:
            u: ~(0 <= S - N * b)
            u1: 0 <= N * (b - e) - S = arith(u, y, g2)
            u2: 0 <= s * (N * (b - e) - S) = L.real_le_mul(h, u1)
            u3: s * (N * (b - e)) + (t + -s) * S == t * S + s * (N * (b - e) - S) = ring
            u4: t * S <= s * (N * (b - e)) + (t + -s) * S = linarith(u2, u3)
            u5: exp(t * S) <= exp(s * (N * (b - e)) + (t + -s) * S) = exp_mono(u4)
            u6: exp(s * (N * (b - e)) + (t + -s) * S) == exp(s * (N * (b - e))) * exp((t + -s) * S) = L.real_exp_add
            r: exp(t * S) <= exp(N * (t * b + abs(t) * e)) * (real(1) if abs(S - N * b) < N * e else real(0)) + exp(-(s * (N * (b + e)))) * exp((t + s) * S) + exp(s * (N * (b - e))) * exp((t + -s) * S) = linarith(u5, u6, y9, p1)


@theorem(theory="cramer")
def exp_decay(c: real, q: real):
    h, p = given(0 < c, 0 < q)
    show(any(all(implies(N <= n, exp(-(real(n) * c)) <= q) for n in nat) for N in nat))
    N, hN = choose(L.real_arch_lt(x=-log(q) / c))
    nz: ~(c == 0) = arith(h)
    d: -log(q) / c * c == -log(q) = L.real_div_rmul(nz)
    e: exp(log(q)) == q = L.exp_log(p)
    c0: 0 <= c = linarith(h)
    for n in nat:
        if N <= n:
            y: N <= n
            y1: real(N) <= real(n) = L.real_of_nat_le(y)
            y2: -log(q) / c <= real(n) = linarith(y1, hN)
            y3: c * (-log(q) / c) <= c * real(n) = mul_mono(y2, c0)
            y4: c * (-log(q) / c) == -log(q) / c * c = ring
            y5: c * real(n) == real(n) * c = ring
            y6: -(real(n) * c) <= log(q) = linarith(y3, y4, y5, d)
            y7: exp(-(real(n) * c)) <= exp(log(q)) = exp_mono(y6)
            k: exp(-(real(n) * c)) <= q = linarith(y7, e)
    return by(k, witness=N)


@theorem(theory="cramer")
def near_event(M: Set[Set[a]], S: Fn[a, real], c: real, r: real):
    sg, v = given(sigma_algebra(M), random_var(M, S))
    show({w for w in a if abs(S(w) - c) < r} in M)
    a1: {w for w in a if c - r < S(w)} in M = L.rv_gt(sg, v)
    a2: {w for w in a if S(w) < c + r} in M = L.rv_lt(sg, v)
    a3: {w for w in a if (c - r < S(w)) & (S(w) < c + r)} in M = L.event_and(sg, a1, a2)
    for w in a:
        if (c - r < S(w)) & (S(w) < c + r):
            y: (c - r < S(w)) & (S(w) < c + r)
            y1 = L.conjD1(y)
            y2 = L.conjD2(y)
            one: abs(S(w) - c) < r = arith(y1, y2)
        if abs(S(w) - c) < r:
            z: abs(S(w) - c) < r
            z1: c - r < S(w) = arith(z)
            z2: S(w) < c + r = arith(z)
            two: (c - r < S(w)) & (S(w) < c + r) = L.conjI(z1, z2)
        e: ((c - r < S(w)) & (S(w) < c + r)) == (abs(S(w) - c) < r) = L.iffI
    return L.event_same(a3, e)


@theorem(theory="cramer")
def tilt_count(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], t: real, s: real, b: real, e: real, m: real, u: real, v: real, n: nat):
    "One inequality for the exponential moments at ``t``, ``t + s`` and ``t - s``."
    x, e0, e1, e2, s0 = given(
        indep(M, P, X),
        all(has_expect(M, P, lambda w: exp(t * X(i, w)), m) for i in nat),
        all(has_expect(M, P, lambda w: exp((t + s) * X(i, w)), u) for i in nat),
        all(has_expect(M, P, lambda w: exp((t + -s) * X(i, w)), v) for i in nat),
        0 <= s,
    )
    show(exp(real(n) * log(m)) <= exp(real(n) * (t * b + abs(t) * e)) * P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e}) + exp(-(s * (real(n) * (b + e)))) * exp(real(n) * log(u)) + exp(s * (real(n) * (b - e))) * exp(real(n) * log(v)))
    x0 = L.indep_def(x)
    hp = L.conjD1(x0)
    sg = L.prob_space_sigma(hp)
    xr = L.conjD1(L.conjD2(x0))
    r: random_var(M, lambda w: psum(lambda i: X(i, w), n)) = L.rv_psum(sg, xr)
    ev: {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e} in M = near_event(sg, r)
    i1: has_expect(M, P, lambda w: real(1) if w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e} else real(0), P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e})) = L.expect_indicator(hp, ev)
    f0: has_expect(M, P, lambda w: exp(t * psum(lambda i: X(i, w), n)), exp(real(n) * log(m))) = expect_exp_same(x, e0)
    f1: has_expect(M, P, lambda w: exp((t + s) * psum(lambda i: X(i, w), n)), exp(real(n) * log(u))) = expect_exp_same(x, e1)
    f2: has_expect(M, P, lambda w: exp((t + -s) * psum(lambda i: X(i, w), n)), exp(real(n) * log(v))) = expect_exp_same(x, e2)
    g0: has_expect(M, P, lambda w: exp(real(n) * (t * b + abs(t) * e)) * (real(1) if w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e} else real(0)), exp(real(n) * (t * b + abs(t) * e)) * P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e})) = L.expect_scale(i1)
    g1: has_expect(M, P, lambda w: exp(-(s * (real(n) * (b + e)))) * exp((t + s) * psum(lambda i: X(i, w), n)), exp(-(s * (real(n) * (b + e)))) * exp(real(n) * log(u))) = L.expect_scale(f1)
    g2: has_expect(M, P, lambda w: exp(s * (real(n) * (b - e))) * exp((t + -s) * psum(lambda i: X(i, w), n)), exp(s * (real(n) * (b - e))) * exp(real(n) * log(v))) = L.expect_scale(f2)
    h1 = L.expect_add(g0, g1)
    h2 = L.expect_add(h1, g2)
    for w in a:
        k: exp(t * psum(lambda i: X(i, w), n)) <= exp(real(n) * (t * b + abs(t) * e)) * (real(1) if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e else real(0)) + exp(-(s * (real(n) * (b + e)))) * exp((t + s) * psum(lambda i: X(i, w), n)) + exp(s * (real(n) * (b - e))) * exp((t + -s) * psum(lambda i: X(i, w), n)) = tilt_point(s0)
        mm: (w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e}) == (abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e) = L.member_collect
        k1: exp(t * psum(lambda i: X(i, w), n)) <= exp(real(n) * (t * b + abs(t) * e)) * (real(1) if w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e} else real(0)) + exp(-(s * (real(n) * (b + e)))) * exp((t + s) * psum(lambda i: X(i, w), n)) + exp(s * (real(n) * (b - e))) * exp((t + -s) * psum(lambda i: X(i, w), n)) = by(mm, k)
    return L.expect_mono(f0, h2, k1)


@theorem(theory="cramer")
def tilt_rate(l: real, p: real, g: real, s: real, b: real, e: real, q: real, lu: real, lv: real, N: real, r: real):
    k, n0, h1, h2, h3 = given(
        exp(N * l) <= exp(N * r) * p + exp(-(s * (N * (b + e)))) * exp(N * lu) + exp(s * (N * (b - e))) * exp(N * lv),
        0 <= N,
        lu <= l + (s * b + q),
        lv <= l + (-s * b + q),
        q + g <= s * e,
    )
    show(exp(N * l) * (1 - 2 * exp(-(N * g))) <= exp(N * r) * p)
    a1: lu - s * (b + e) <= l - g = linarith(h1, h3)
    a11: N * (lu - s * (b + e)) <= N * (l - g) = mul_mono(a1, n0)
    a2: -(s * (N * (b + e))) + N * lu == N * (lu - s * (b + e)) = ring
    a3: N * (l - g) == N * l + -(N * g) = ring
    a4: -(s * (N * (b + e))) + N * lu <= N * l + -(N * g) = linarith(a11, a2, a3)
    a5: exp(-(s * (N * (b + e))) + N * lu) <= exp(N * l + -(N * g)) = exp_mono(a4)
    a6: exp(-(s * (N * (b + e))) + N * lu) == exp(-(s * (N * (b + e)))) * exp(N * lu) = L.real_exp_add
    a7: exp(N * l + -(N * g)) == exp(N * l) * exp(-(N * g)) = L.real_exp_add
    b1: lv + s * (b - e) <= l - g = linarith(h2, h3)
    b11: N * (lv + s * (b - e)) <= N * (l - g) = mul_mono(b1, n0)
    b2: s * (N * (b - e)) + N * lv == N * (lv + s * (b - e)) = ring
    b4: s * (N * (b - e)) + N * lv <= N * l + -(N * g) = linarith(b11, b2, a3)
    b5: exp(s * (N * (b - e)) + N * lv) <= exp(N * l + -(N * g)) = exp_mono(b4)
    b6: exp(s * (N * (b - e)) + N * lv) == exp(s * (N * (b - e))) * exp(N * lv) = L.real_exp_add
    c: exp(N * l) * (1 - 2 * exp(-(N * g))) == exp(N * l) - 2 * (exp(N * l) * exp(-(N * g))) = ring
    return linarith(k, a5, a6, a7, b5, b6, c)


@theorem(theory="cramer")
def small_inverse_step(x: real, y: real, e: real):
    k, h, p = given(0 <= x, 0 <= y, 0 < e)
    show(any((0 < s) & (s * (e + 2 * y + 4 * x) == e) for s in real))
    d: 0 < e + 2 * y + 4 * x = linarith(k, h, p)
    nz: ~(e + 2 * y + 4 * x == 0) = arith(d)
    s0: 0 < e / (e + 2 * y + 4 * x) = L.real_lt_div(p, d)
    f: e / (e + 2 * y + 4 * x) * (e + 2 * y + 4 * x) == e = L.real_div_rmul(nz)
    g = L.conjI(s0, f)
    return by(g, witness=e / (e + 2 * y + 4 * x))


@theorem(theory="cramer")
def small_step_bounds(K: real, e: real, s: real):
    k, p, s0, s1 = given(0 <= K, 0 < e, 0 < s, s * (e + 2 * (K * e) + 4 * (K * K)) == e)
    show((2 * (s * K) <= 1) & (4 * (s * (K * K)) <= e))
    p0: 0 <= e = linarith(p)
    k2: 0 <= K * K = L.real_le_square
    ke: 0 <= K * e = L.real_le_mul(k, p0)
    s2: 0 <= s = linarith(s0)
    c1: 0 <= s * (K * K) = L.real_le_mul(s2, k2)
    c2: 0 <= s * (K * e) = L.real_le_mul(s2, ke)
    c3: 0 < s * e = L.real_lt_mul(s0, p)
    c4: s * (e + 2 * (K * e) + 4 * (K * K)) == s * e + 2 * (s * (K * e)) + 4 * (s * (K * K)) = ring
    two: 4 * (s * (K * K)) <= e = linarith(s1, c1, c2, c3, c4)
    if 1 < 2 * (s * K):
        n: 1 < 2 * (s * K)
        n1: 0 < 2 * (s * K) - 1 = linarith(n)
        n2: 0 < e * (2 * (s * K) - 1) = L.real_lt_mul(p, n1)
        n3: e * (2 * (s * K) - 1) == 2 * (s * (K * e)) - e = ring
        bad: False = linarith(n2, n3, s1, c1, c3, c4)
    n: ~(1 < 2 * (s * K)) = by(auto, bad)
    one: 2 * (s * K) <= 1 = arith(n)
    return L.conjI(one, two)


@theorem(theory="cramer")
def small_step(K: real, e: real):
    k, p = given(0 <= K, 0 < e)
    show(any((0 < s) & ((2 * (s * K) <= 1) & (4 * (s * (K * K)) <= e)) for s in real))
    p0: 0 <= e = linarith(p)
    k2: 0 <= K * K = L.real_le_square
    ke: 0 <= K * e = L.real_le_mul(k, p0)
    s, hs = choose(small_inverse_step(k2, ke, p))
    s0 = L.conjD1(hs)
    s1 = L.conjD2(hs)
    al = L.conjI(s0, small_step_bounds(k, p, s0, s1))
    return by(al, witness=s)


@theorem(theory="cramer")
def rate_step(l: real, r: real, e: real, p: real, N: real, z: real):
    k, h1, h2 = given(exp(N * l) * (1 - 2 * z) <= exp(N * r) * p, z <= 1 / 4, exp(-(N * e)) <= 1 / 2)
    show(exp(-(N * (r - l + e))) <= p)
    q: 0 <= exp(N * l) = L.real_exp_pos_le
    a0: 1 / 2 <= 1 - 2 * z = linarith(h1)
    a1: exp(N * l) * (1 / 2) <= exp(N * l) * (1 - 2 * z) = mul_mono(a0, q)
    a2: exp(N * l) * exp(-(N * e)) <= exp(N * l) * (1 / 2) = mul_mono(h2, q)
    a3: exp(N * l) * exp(-(N * e)) <= exp(N * r) * p = linarith(k, a1, a2)
    q1: 0 <= exp(-(N * r)) = L.real_exp_pos_le
    a4: exp(-(N * r)) * (exp(N * l) * exp(-(N * e))) <= exp(-(N * r)) * (exp(N * r) * p) = mul_mono(a3, q1)
    a5: exp(N * r) * exp(-(N * r)) == 1 = L.real_exp_neg_mul
    a6: exp(-(N * r)) * (exp(N * r) * p) == exp(N * r) * exp(-(N * r)) * p == 1 * p == p = by(ring, a5, ring)
    a7: -(N * (r - l + e)) == -(N * r) + (N * l + -(N * e)) = ring
    a8: exp(-(N * (r - l + e))) == exp(-(N * r) + (N * l + -(N * e))) == exp(-(N * r)) * exp(N * l + -(N * e)) == exp(-(N * r)) * (exp(N * l) * exp(-(N * e))) = by(a7, L.real_exp_add, L.real_exp_add)
    return linarith(a4, a6, a8)


@theorem(theory="cramer")
def cramer_tilted(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: Fn[real, real], K: real, t: real, b: real, e: real):
    "The mean is near the tilted mean ``b`` at least with the probability that the tilting gives."
    x, mo, bd, k0, f, p = given(
        indep(M, P, X),
        all(all(has_expect(M, P, lambda w: exp(u * X(i, w)), m(u)) for u in real) for i in nat),
        all(abs(X(0, w)) <= K for w in a),
        0 <= K,
        has_expect(M, P, lambda w: X(0, w) * exp(t * X(0, w)), b * m(t)),
        0 < e,
    )
    show(any(all(implies(N <= n, exp(-(real(n) * (t * b + abs(t) * e - log(m(t)) + e))) <= P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e})) for n in nat) for N in nat))
    s, hs = choose(small_step(k0, p))
    s0 = L.conjD1(hs)
    s1 = L.conjD1(L.conjD2(hs))
    s2 = L.conjD2(L.conjD2(hs))
    s3: 0 <= s = linarith(s0)
    g0: 0 < s * e = L.real_lt_mul(s0, p)
    g: 0 < s * e / 2 = linarith(g0)
    h4: 0 < real(1) / 4 = linarith
    h2: 0 < real(1) / 2 = linarith
    N1, n1 = choose(exp_decay(g, h4))
    N2, n2 = choose(exp_decay(p, h2))
    q0: 4 * (s * (K * K)) * s <= e * s = L.mul_right(s2, s3)
    q2: 4 * (s * (K * K)) * s == 4 * (s * s * (K * K)) = ring
    q3: e * s == s * e = ring
    q1: 2 * (s * s * (K * K)) + s * e / 2 <= s * e = linarith(q0, q2, q3)
    as0: abs(s) == s = arith(s3)
    as1: abs(s) * K == s * K == s * K = by(as0, L.eq_refl)
    e0: has_expect(M, P, lambda w: exp(t * X(0, w)), m(t)) = mo
    e1: has_expect(M, P, lambda w: exp((t + s) * X(0, w)), m(t + s)) = mo
    e2: has_expect(M, P, lambda w: exp((t + -s) * X(0, w)), m(t + -s)) = mo
    a1: 2 * (abs(s) * K) <= 1 = linarith(s1, as1)
    l1: log(m(t + s)) <= log(m(t)) + (s * b + 2 * (s * s * (K * K))) = log_moment_slope(e0, f, e1, bd, a1)
    as2: abs(-s) == abs(s) = arith
    as3: 2 * (abs(-s) * K) == 2 * (abs(s) * K) == 2 * (abs(s) * K) = by(as2, L.eq_refl)
    a2: 2 * (abs(-s) * K) <= 1 = linarith(a1, as3)
    l20: log(m(t + -s)) <= log(m(t)) + (-s * b + 2 * (-s * -s * (K * K))) = log_moment_slope(e0, f, e2, bd, a2)
    l21: 2 * (-s * -s * (K * K)) == 2 * (s * s * (K * K)) = ring
    l2: log(m(t + -s)) <= log(m(t)) + (-s * b + 2 * (s * s * (K * K))) = linarith(l20, l21)
    for i in nat:
        i0: has_expect(M, P, lambda w: exp(t * X(i, w)), m(t)) = mo
        i1: has_expect(M, P, lambda w: exp((t + s) * X(i, w)), m(t + s)) = mo
        i2: has_expect(M, P, lambda w: exp((t + -s) * X(i, w)), m(t + -s)) = mo
    for n in nat:
        if N1 + N2 <= n:
            y: N1 + N2 <= n
            y1: N1 <= n = linarith(y)
            y2: N2 <= n = linarith(y)
            z1: exp(-(real(n) * (s * e / 2))) <= real(1) / 4 = by(n1, y1)
            z2: exp(-(real(n) * e)) <= real(1) / 2 = by(n2, y2)
            nn: 0 <= real(n) = L.real_pos
            c0 = tilt_count(x, i0, i1, i2, s3, b=b, e=e, n=n)
            c1 = tilt_rate(c0, nn, l1, l2, q1)
            c2: exp(-(real(n) * (t * b + abs(t) * e - log(m(t)) + e))) <= P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * e}) = rate_step(c1, z1, z2)
    return by(c2, witness=N1 + N2)


@theorem(theory="cramer")
def near_top(f: Fn[real, real], R: real, r: real):
    h, p = given(all(f(u) <= R for u in real), 0 < r)
    show(any(all(f(u) <= f(t) + r for u in real) for t in real))
    y0: f(0) == f(0) = L.eq_refl
    y1: any(f(0) == f(u) for u in real) = by(y0, witness=0)
    m0: (f(0) in {y for y in real if any(y == f(u) for u in real)}) == any(f(0) == f(u) for u in real) = L.member_collect
    i0: f(0) in {y for y in real if any(y == f(u) for u in real)} = by(auto, m0, y1)
    if {y for y in real if any(y == f(u) for u in real)} == Set[real]():
        e: {y for y in real if any(y == f(u) for u in real)} == Set[real]()
        b: f(0) in Set[real]() = by(e, i0)
        b1: ~(f(0) in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({y for y in real if any(y == f(u) for u in real)} == Set[real]()) = auto
    for y in real:
        if y in {y for y in real if any(y == f(u) for u in real)}:
            k: y in {y for y in real if any(y == f(u) for u in real)}
            m1: (y in {y for y in real if any(y == f(u) for u in real)}) == any(y == f(u) for u in real) = L.member_collect
            k1: any(y == f(u) for u in real) = by(auto, m1, k)
            u, ku = choose(k1)
            k2: f(u) <= R = h
            k3: y <= R = linarith(ku, k2)
    bd: any(all(implies(y in {y for y in real if any(y == f(u) for u in real)}, y <= b) for y in real) for b in real) = by(k3, witness=R)
    s = L.sup(ne, bd)
    s1 = L.conjD1(s)
    s2 = L.conjD2(s)
    for u in real:
        w0: f(u) == f(u) = L.eq_refl
        w1: any(f(u) == f(v) for v in real) = by(w0, witness=u)
        w2: (f(u) in {y for y in real if any(y == f(u) for u in real)}) == any(f(u) == f(v) for v in real) = L.member_collect
        w3: f(u) in {y for y in real if any(y == f(u) for u in real)} = by(auto, w2, w1)
        top: f(u) <= sup({y for y in real if any(y == f(u) for u in real)}) = by(s1, w3)
    if ~any(~(f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r) for t in real):
        g0: ~any(~(f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r) for t in real)
        for t in real:
            if ~(f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r):
                g1: ~(f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r)
                g2: any(~(f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r) for t in real) = by(g1, witness=t)
                bad0: False = auto
            g: f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r = by(auto, bad0)
        for y in real:
            if y in {y for y in real if any(y == f(u) for u in real)}:
                k: y in {y for y in real if any(y == f(u) for u in real)}
                m1: (y in {y for y in real if any(y == f(u) for u in real)}) == any(y == f(u) for u in real) = L.member_collect
                k1: any(y == f(u) for u in real) = by(auto, m1, k)
                u, ku = choose(k1)
                k2: f(u) <= sup({y for y in real if any(y == f(u) for u in real)}) - r = g
                k4: y <= sup({y for y in real if any(y == f(u) for u in real)}) - r = linarith(ku, k2)
        v: sup({y for y in real if any(y == f(u) for u in real)}) <= sup({y for y in real if any(y == f(u) for u in real)}) - r = by(s2, k4)
        bad: False = linarith(v, p)
    ex: any(~(f(t) <= sup({y for y in real if any(y == f(u) for u in real)}) - r) for t in real) = by(auto, bad)
    t, ht = choose(ex)
    for u in real:
        o1: f(u) <= sup({y for y in real if any(y == f(u) for u in real)}) = top
        o: f(u) <= f(t) + r = arith(o1, ht)
    return by(o, witness=t)


@theorem(theory="cramer")
def abs_step(c: real, h: real, C: real):
    p, h1, h2 = given(0 < h, h * c <= h * (h * C), -h * c <= h * (h * C))
    show(abs(c) <= h * C)
    if h * C < c:
        y: h * C < c
        y1: 0 < c - h * C = linarith(y)
        y2: 0 < h * (c - h * C) = L.real_lt_mul(p, y1)
        y3: h * (c - h * C) == h * c - h * (h * C) = ring
        bad: False = linarith(y2, y3, h1)
    n1: ~(h * C < c) = by(auto, bad)
    if h * C < -c:
        z: h * C < -c
        z1: 0 < -c - h * C = linarith(z)
        z2: 0 < h * (-c - h * C) = L.real_lt_mul(p, z1)
        z3: h * (-c - h * C) == -h * c - h * (h * C) = ring
        bad2: False = linarith(z2, z3, h2)
    n2: ~(h * C < -c) = by(auto, bad2)
    return arith(n1, n2)


@theorem(theory="cramer")
def top_slope(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: Fn[real, real], K: real, t: real, b: real, x: real, d: real, h: real):
    "Near the top of ``u x - log m(u) - d u^2`` the tilted mean ``b`` is near ``x - 2 d t``."
    mo, bd, f, p, k, tp = given(
        all(has_expect(M, P, lambda w: exp(u * X(w)), m(u)) for u in real),
        all(abs(X(w)) <= K for w in a),
        has_expect(M, P, lambda w: X(w) * exp(t * X(w)), b * m(t)),
        0 < h,
        2 * (h * K) <= 1,
        all(u * x - log(m(u)) - d * (u * u) <= t * x - log(m(t)) - d * (t * t) + h * h for u in real),
    )
    show(abs(x - 2 * (d * t) - b) <= h * (2 * (K * K) + d + 1))
    e0: has_expect(M, P, lambda w: exp(t * X(w)), m(t)) = mo
    e1: has_expect(M, P, lambda w: exp((t + h) * X(w)), m(t + h)) = mo
    e2: has_expect(M, P, lambda w: exp((t + -h) * X(w)), m(t + -h)) = mo
    h0: abs(h) == h = arith(p)
    h1: abs(-h) == h = arith(p)
    k1: 2 * (abs(h) * K) == 2 * (h * K) == 2 * (h * K) = by(h0, L.eq_refl)
    k2: 2 * (abs(-h) * K) == 2 * (h * K) == 2 * (h * K) = by(h1, L.eq_refl)
    a1: 2 * (abs(h) * K) <= 1 = linarith(k, k1)
    a2: 2 * (abs(-h) * K) <= 1 = linarith(k, k2)
    l1: log(m(t + h)) <= log(m(t)) + (h * b + 2 * (h * h * (K * K))) = log_moment_slope(e0, f, e1, bd, a1)
    l2: log(m(t + -h)) <= log(m(t)) + (-h * b + 2 * (-h * -h * (K * K))) = log_moment_slope(e0, f, e2, bd, a2)
    t1: (t + h) * x - log(m(t + h)) - d * ((t + h) * (t + h)) <= t * x - log(m(t)) - d * (t * t) + h * h = tp
    t2: (t + -h) * x - log(m(t + -h)) - d * ((t + -h) * (t + -h)) <= t * x - log(m(t)) - d * (t * t) + h * h = tp
    r1: h * (x - 2 * (d * t) - b) - h * (h * (2 * (K * K) + d + 1)) == (t + h) * x - d * ((t + h) * (t + h)) - (t * x - d * (t * t) + h * h) - (h * b + 2 * (h * h * (K * K))) = ring
    r2: -h * (x - 2 * (d * t) - b) - h * (h * (2 * (K * K) + d + 1)) == (t + -h) * x - d * ((t + -h) * (t + -h)) - (t * x - d * (t * t) + h * h) - (-h * b + 2 * (-h * -h * (K * K))) = ring
    g1: h * (x - 2 * (d * t) - b) <= h * (h * (2 * (K * K) + d + 1)) = linarith(l1, t1, r1)
    g2: -h * (x - 2 * (d * t) - b) <= h * (h * (2 * (K * K) + d + 1)) = linarith(l2, t2, r2)
    return abs_step(p, g1, g2)


@theorem(theory="cramer")
def tilted_mean(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], K: real, t: real, m: real):
    "A bounded variable has a tilted mean."
    e, bd, k = given(has_expect(M, P, lambda w: exp(t * X(w)), m), all(abs(X(w)) <= K for w in a), random_var(M, X))
    show(any(has_expect(M, P, lambda w: X(w) * exp(t * X(w)), b * m) for b in real))
    hp = L.expect_space(e)
    sg = L.prob_space_sigma(hp)
    v: random_var(M, lambda w: X(w) * exp(t * X(w))) = L.rv_mult(sg, k, L.expect_rv(e))
    for w in a:
        b0: abs(X(w)) <= K = bd
        p: 0 <= exp(t * X(w)) = L.real_exp_pos_le
        t0: 0 <= abs(t) = arith
        c1: abs(t) * abs(X(w)) <= abs(t) * K = mul_mono(b0, t0)
        c2: abs(t * X(w)) == abs(t) * abs(X(w)) = L.real_abs_mul
        c3: t * X(w) <= abs(t * X(w)) = arith
        c4: t * X(w) <= abs(t) * K = linarith(c1, c2, c3)
        c5: exp(t * X(w)) <= exp(abs(t) * K) = exp_mono(c4)
        c6: 0 <= abs(X(w)) = arith
        c7: abs(X(w)) * exp(t * X(w)) <= abs(X(w)) * exp(abs(t) * K) = mul_mono(c5, c6)
        c8: 0 <= exp(abs(t) * K) = L.real_exp_pos_le
        c9: abs(X(w)) * exp(abs(t) * K) <= K * exp(abs(t) * K) = L.mul_right(b0, c8)
        d1: abs(X(w) * exp(t * X(w))) == abs(X(w)) * abs(exp(t * X(w))) = L.real_abs_mul
        d2: abs(exp(t * X(w))) == exp(t * X(w)) = arith(p)
        d3: abs(X(w)) * abs(exp(t * X(w))) == abs(X(w)) * exp(t * X(w)) == abs(X(w)) * exp(t * X(w)) = by(d2, L.eq_refl)
        d4: abs(X(w) * exp(t * X(w))) <= K * exp(abs(t) * K) = linarith(c7, c9, d1, d3)
        lo: -(K * exp(abs(t) * K)) <= X(w) * exp(t * X(w)) = arith(d4)
        up: X(w) * exp(t * X(w)) <= K * exp(abs(t) * K) = arith(d4)
    z, hz = choose(L.expect_bounded(hp, v, lo, up))
    mp: 0 < m = L.expect_exp_pos(e)
    nz: ~(m == 0) = arith(mp)
    q: z / m * m == z = L.real_div_rmul(nz)
    g: has_expect(M, P, lambda w: X(w) * exp(t * X(w)), z / m * m) = by(q, hz)
    return by(g, witness=z / m)


@theorem(theory="cramer")
def pick_small(D: real, e: real):
    k, p = given(0 <= D, 0 < e)
    show(any((0 < h) & ((h * (1 + D) <= 1) & (h * (1 + D) <= e)) for h in real))
    a1: 0 < 1 + e = linarith(p)
    a2: 0 < 1 + D = linarith(k)
    a3: 0 < (1 + e) * (1 + D) = L.real_lt_mul(a1, a2)
    nz: ~((1 + e) * (1 + D) == 0) = arith(a3)
    h0: 0 < e / ((1 + e) * (1 + D)) = L.real_lt_div(p, a3)
    f: e / ((1 + e) * (1 + D)) * ((1 + e) * (1 + D)) == e = L.real_div_rmul(nz)
    b0: 0 <= e / ((1 + e) * (1 + D)) = linarith(h0)
    b1: 0 <= 1 + D = linarith(k)
    b2: 0 <= e / ((1 + e) * (1 + D)) * (1 + D) = L.real_le_mul(b0, b1)
    b3: 0 <= e = linarith(p)
    b4: 0 <= e / ((1 + e) * (1 + D)) * (1 + D) * e = L.real_le_mul(b2, b3)
    b5: e / ((1 + e) * (1 + D)) * ((1 + e) * (1 + D)) == e / ((1 + e) * (1 + D)) * (1 + D) + e / ((1 + e) * (1 + D)) * (1 + D) * e = ring
    c2: e / ((1 + e) * (1 + D)) * (1 + D) <= e = linarith(b4, b5, f)
    if 1 < e / ((1 + e) * (1 + D)) * (1 + D):
        n: 1 < e / ((1 + e) * (1 + D)) * (1 + D)
        n1: 0 < e / ((1 + e) * (1 + D)) * (1 + D) - 1 = linarith(n)
        n2: 0 < e * (e / ((1 + e) * (1 + D)) * (1 + D) - 1) = L.real_lt_mul(p, n1)
        n3: e * (e / ((1 + e) * (1 + D)) * (1 + D) - 1) == e / ((1 + e) * (1 + D)) * (1 + D) * e - e = ring
        bad: False = linarith(n2, n3, b2, b5, f)
    c0: ~(1 < e / ((1 + e) * (1 + D)) * (1 + D)) = by(auto, bad)
    c1: e / ((1 + e) * (1 + D)) * (1 + D) <= 1 = arith(c0)
    al = L.conjI(h0, L.conjI(c1, c2))
    return by(al, witness=e / ((1 + e) * (1 + D)))


@theorem(theory="cramer")
def abs_square(t: real):
    show(abs(t) * abs(t) == t * t)
    a1: abs(t * t) == abs(t) * abs(t) = L.real_abs_mul
    a2: 0 <= t * t = L.real_le_square
    a3: abs(t * t) == t * t = arith(a2)
    return linarith(a1, a3)


@theorem(theory="cramer")
def tilt_shift(d: real, t: real, R: real, e: real):
    p, q, k, z = given(0 < d, d * (64 * (R + 1)) == e * e, d * (t * t) <= R + 1, 0 < e)
    show(8 * (d * abs(t)) <= e)
    if e < 8 * (d * abs(t)):
        y: e < 8 * (d * abs(t))
        y1: 0 < 8 * (d * abs(t)) - e = linarith(y)
        y2: 0 < 8 * (d * abs(t)) + e = linarith(y, z)
        y3: 0 < (8 * (d * abs(t)) - e) * (8 * (d * abs(t)) + e) = L.real_lt_mul(y1, y2)
        y4: (8 * (d * abs(t)) - e) * (8 * (d * abs(t)) + e) == 64 * (d * (d * (abs(t) * abs(t)))) - e * e = ring
        y5: abs(t) * abs(t) == t * t = abs_square(t)
        y6: d * (d * (abs(t) * abs(t))) == d * (d * (t * t)) == d * (d * (t * t)) = by(y5, L.eq_refl)
        d0: 0 <= d = linarith(p)
        y7: d * (d * (t * t)) <= d * (R + 1) = mul_mono(k, d0)
        y8: d * (64 * (R + 1)) == 64 * (d * (R + 1)) = ring
        bad: False = linarith(y3, y4, y6, y7, y8, q)
    n: ~(e < 8 * (d * abs(t))) = by(auto, bad)
    return arith(n)


@theorem(theory="cramer")
def tilt_size(d: real, t: real, R: real, Q: real):
    p, q, k = given(0 < d, Q * d == R + 1, d * (t * t) <= R + 1)
    show(abs(t) <= 1 + Q)
    if Q < t * t:
        y: Q < t * t
        y1: 0 < t * t - Q = linarith(y)
        y2: 0 < d * (t * t - Q) = L.real_lt_mul(p, y1)
        y3: d * (t * t - Q) == d * (t * t) - Q * d = ring
        bad: False = linarith(y2, y3, q, k)
    n: ~(Q < t * t) = by(auto, bad)
    a1: 0 <= (abs(t) - 1) * (abs(t) - 1) = L.real_le_square
    a2: (abs(t) - 1) * (abs(t) - 1) == abs(t) * abs(t) - 2 * abs(t) + 1 = ring
    a3: abs(t) * abs(t) == t * t = abs_square(t)
    a4: 0 <= abs(t) = arith
    n1: t * t <= Q = arith(n)
    return linarith(a1, a2, a3, a4, n1)


@theorem(theory="cramer")
def moment_at_zero(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real):
    e = given(has_expect(M, P, lambda w: exp(0 * X(w)), m))
    show(log(m) == 0)
    hp = L.expect_space(e)
    o: has_expect(M, P, lambda w: real(1), 1) = L.expect_const(hp)
    for w in a:
        z: 0 * X(w) == 0 = ring
        z1: exp(0 * X(w)) == exp(0) == 1 = by(z, L.real_exp_0)
    rr: m == m = L.eq_refl
    e1: has_expect(M, P, lambda w: real(1), m) = L.expect_same(e, z1, rr)
    u: m == 1 = L.expect_unique(e1, o)
    v: log(m) == log(1) == 0 = by(u, L.log_1)
    return v


@theorem(theory="cramer")
def near_inside(M: Set[Set[a]], P: Fn[Set[a], real], S: Fn[a, real], b: real, x: real, g: real, e: real, N: real):
    hp, v, n0, h = given(prob_space(M, P), random_var(M, S), 0 <= N, abs(b - x) + g <= e)
    show(P({w for w in a if abs(S(w) - N * b) < N * g}) <= P({w for w in a if abs(S(w) - N * x) < N * e}))
    sg = L.prob_space_sigma(hp)
    a1: {w for w in a if abs(S(w) - N * b) < N * g} in M = near_event(sg, v)
    a2: {w for w in a if abs(S(w) - N * x) < N * e} in M = near_event(sg, v)
    h1: N * (abs(b - x) + g) <= N * e = mul_mono(h, n0)
    h2: N * (abs(b - x) + g) == N * abs(b - x) + N * g = ring
    h3: abs(N * (b - x)) == abs(N) * abs(b - x) = L.real_abs_mul
    h4: abs(N) == N = arith(n0)
    h5: abs(N) * abs(b - x) == N * abs(b - x) == N * abs(b - x) = by(h4, L.eq_refl)
    h6: N * (b - x) == N * b - N * x = ring
    h7: abs(N * (b - x)) + N * g <= N * e = linarith(h1, h2, h3, h5)
    for w in a:
        if w in {w for w in a if abs(S(w) - N * b) < N * g}:
            y: w in {w for w in a if abs(S(w) - N * b) < N * g}
            m1: (w in {w for w in a if abs(S(w) - N * b) < N * g}) == (abs(S(w) - N * b) < N * g) = L.member_collect
            m2: (w in {w for w in a if abs(S(w) - N * x) < N * e}) == (abs(S(w) - N * x) < N * e) = L.member_collect
            y1: abs(S(w) - N * b) < N * g = by(auto, m1, y)
            y2: S(w) - N * x == S(w) - N * b + N * (b - x) = linarith(h6)
            y3: abs(S(w) - N * x) < N * e = arith(y1, y2, h7)
            k: w in {w for w in a if abs(S(w) - N * x) < N * e} = by(auto, m2, y3)
    return L.prob_mono(hp, a1, a2, k)


@theorem(theory="cramer")
def tilt_exponent(t: real, b: real, x: real, d: real, c: real, l: real, R: real, e: real, g: real, B: real):
    q, h1, h2, h3, h4, d0, g0 = given(
        t * x - l <= R, abs(x - 2 * (d * t) - b) <= c, c * B <= e / 4, abs(t) <= B, g * (1 + B) <= e / 2, 0 <= d, 0 <= g
    )
    show(t * b + abs(t) * g - l + g <= R + e)
    a0: 0 <= abs(t) = arith
    a1: abs(t) * abs(x - 2 * (d * t) - b) <= abs(t) * c = mul_mono(h1, a0)
    c0: 0 <= c = arith(h1)
    a2: abs(t) * c <= B * c = L.mul_right(h3, c0)
    a3: B * c == c * B = ring
    a4: abs(t * (x - 2 * (d * t) - b)) == abs(t) * abs(x - 2 * (d * t) - b) = L.real_abs_mul
    a5: -(t * (x - 2 * (d * t) - b)) <= abs(t * (x - 2 * (d * t) - b)) = arith
    a60: 0 <= t * t = L.real_le_square
    a6: 0 <= d * (t * t) = L.real_le_mul(d0, a60)
    a7: t * b == t * x - 2 * (d * (t * t)) - t * (x - 2 * (d * t) - b) = ring
    b1: abs(t) * g <= B * g = L.mul_right(h3, g0)
    b2: g * (1 + B) == g + B * g = ring
    e1: 0 <= abs(t) * c = L.real_le_mul(a0, c0)
    e0: 0 <= c * B = linarith(e1, a2, a3)
    f1: t * b <= R + l + e / 4 = linarith(a1, a2, a3, a4, a5, a6, a7, q, h2)
    f2: 0 <= e / 4 = linarith(e0, h2)
    return linarith(f1, b1, b2, h4, f2)


@theorem(theory="cramer")
def bound_nonneg(f: Fn[a, real], K: real):
    h = given(all(abs(f(w)) <= K for w in a))
    show(0 <= K)
    w, t = choose(L.drinker(lambda w: abs(f(w)) <= K))
    a1: abs(f(w)) <= K = h
    return arith(a1)


@theorem(theory="cramer")
def shift_choice(R: real, e: real):
    r, p = given(0 <= R, 0 < e)
    show(any((0 < d) & (d * (64 * (R + 1)) == e * e) for d in real))
    a1: 0 < 64 * (R + 1) = linarith(r)
    a2: 0 < e * e = L.real_lt_mul(p, p)
    nz: ~(64 * (R + 1) == 0) = arith(a1)
    b1: 0 < e * e / (64 * (R + 1)) = L.real_lt_div(a2, a1)
    b2: e * e / (64 * (R + 1)) * (64 * (R + 1)) == e * e = L.real_div_rmul(nz)
    al = L.conjI(b1, b2)
    return by(al, witness=e * e / (64 * (R + 1)))


@theorem(theory="cramer")
def upper_step(N: real, g: real, l: real, R: real, p: real):
    h, k, n0 = given(exp(N * g) * p <= exp(N * l), 0 <= g - l - R, 0 <= N)
    show(p <= exp(-(N * R)))
    q: 0 <= exp(-(N * g)) = L.real_exp_pos_le
    a1: exp(-(N * g)) * (exp(N * g) * p) <= exp(-(N * g)) * exp(N * l) = mul_mono(h, q)
    a2: exp(N * g) * exp(-(N * g)) == 1 = L.real_exp_neg_mul
    a3: exp(-(N * g)) * (exp(N * g) * p) == exp(N * g) * exp(-(N * g)) * p == 1 * p == p = by(ring, a2, ring)
    a4: exp(-(N * g) + N * l) == exp(-(N * g)) * exp(N * l) = L.real_exp_add
    a5: 0 <= N * (g - l - R) = L.real_le_mul(n0, k)
    a6: N * (g - l - R) == -(N * R) - (-(N * g) + N * l) = ring
    a7: -(N * g) + N * l <= -(N * R) = linarith(a5, a6)
    a8: exp(-(N * g) + N * l) <= exp(-(N * R)) = exp_mono(a7)
    return linarith(a1, a3, a4, a8)


@theorem(theory="cramer")
def cramer_lower(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: Fn[real, real], K: real, x: real, R: real, e: real):
    """Cramér's lower bound. If ``R`` is above ``u x - log E exp (u X)`` for all ``u``, the mean of
    ``n`` variables is near ``x`` at least with the probability ``exp (-(n (R + e)))`` for large ``n``."""
    ii, mo, bd, r, p = given(
        indep(M, P, X),
        all(all(has_expect(M, P, lambda w: exp(u * X(i, w)), m(u)) for u in real) for i in nat),
        all(abs(X(0, w)) <= K for w in a),
        all(u * x - log(m(u)) <= R for u in real),
        0 < e,
    )
    show(any(all(implies(N <= n, exp(-(real(n) * (R + e))) <= P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * e})) for n in nat) for N in nat))
    x0 = L.indep_def(ii)
    hp = L.conjD1(x0)
    sg = L.prob_space_sigma(hp)
    xr = L.conjD1(L.conjD2(x0))
    v0: random_var(M, X(0)) = xr
    k0: 0 <= K = bound_nonneg(bd)
    for u in real:
        mu: has_expect(M, P, lambda w: exp(u * X(0, w)), m(u)) = mo
    mz: has_expect(M, P, lambda w: exp(0 * X(0, w)), m(0)) = mu
    m0: log(m(0)) == 0 = moment_at_zero(mz)
    r0: 0 * x - log(m(0)) <= R = r
    r1: 0 <= R = linarith(r0, m0)
    d, hd = choose(shift_choice(r1, p))
    d1 = L.conjD1(hd)
    d2 = L.conjD2(hd)
    d0: 0 <= d = linarith(d1)
    dz: ~(d == 0) = arith(d1)
    qd: (R + 1) / d * d == R + 1 = L.real_div_rmul(dz)
    r2: 0 < R + 1 = linarith(r1)
    q00: 0 < (R + 1) / d = L.real_lt_div(r2, d1)
    q0: 0 <= (R + 1) / d = linarith(q00)
    kk: 0 <= K * K = L.real_le_square
    c0: 0 <= 2 * (K * K) + d + 1 = linarith(kk, d0)
    b0: 0 <= 1 + (R + 1) / d = linarith(q0)
    c1: 0 <= (2 * (K * K) + d + 1) * (1 + (R + 1) / d) = L.real_le_mul(c0, b0)
    dd: 0 <= 2 * K + (2 * (K * K) + d + 1) + (2 * (K * K) + d + 1) * (1 + (R + 1) / d) = linarith(k0, c0, c1)
    p4: 0 < e / 4 = linarith(p)
    p2: 0 < e / 2 = linarith(p)
    h, hh = choose(pick_small(dd, p4))
    h0 = L.conjD1(hh)
    h1 = L.conjD1(L.conjD2(hh))
    h2 = L.conjD2(L.conjD2(hh))
    h3: 0 <= h = linarith(h0)
    g, hg = choose(pick_small(b0, p2))
    g0 = L.conjD1(hg)
    g2 = L.conjD2(L.conjD2(hg))
    g3: 0 <= g = linarith(g0)
    hK: 0 <= h * K = L.real_le_mul(h3, k0)
    hC: 0 <= h * (2 * (K * K) + d + 1) = L.real_le_mul(h3, c0)
    hB: 0 <= h * ((2 * (K * K) + d + 1) * (1 + (R + 1) / d)) = L.real_le_mul(h3, c1)
    he: h * (1 + (2 * K + (2 * (K * K) + d + 1) + (2 * (K * K) + d + 1) * (1 + (R + 1) / d))) == h + 2 * (h * K) + h * (2 * (K * K) + d + 1) + h * ((2 * (K * K) + d + 1) * (1 + (R + 1) / d)) = ring
    i1: 2 * (h * K) <= 1 = linarith(h1, he, h3, hC, hB)
    i2: h <= 1 = linarith(h1, he, hK, hC, hB)
    i3: h * (2 * (K * K) + d + 1) <= e / 4 = linarith(h2, he, h3, hK, hB)
    i4: h * ((2 * (K * K) + d + 1) * (1 + (R + 1) / d)) <= e / 4 = linarith(h2, he, h3, hK, hC)
    i5: h * (2 * (K * K) + d + 1) * (1 + (R + 1) / d) == h * ((2 * (K * K) + d + 1) * (1 + (R + 1) / d)) = ring
    i6: h * (2 * (K * K) + d + 1) * (1 + (R + 1) / d) <= e / 4 = linarith(i4, i5)
    hq: 0 < h * h = L.real_lt_mul(h0, h0)
    for u in real:
        f1: u * x - log(m(u)) <= R = r
        f2: 0 <= u * u = L.real_le_square
        f3: 0 <= d * (u * u) = L.real_le_mul(d0, f2)
        f: u * x - log(m(u)) - d * (u * u) <= R = linarith(f1, f3)
    t, ht = choose(near_top(f, hq))
    t0: 0 * x - log(m(0)) - d * (real(0) * 0) <= t * x - log(m(t)) - d * (t * t) + h * h = ht
    t1: t * x - log(m(t)) <= R = r
    hh1: h * h <= h * 1 = mul_mono(i2, h3)
    t2: d * (t * t) <= R + 1 = linarith(t0, t1, m0, hh1, i2)
    et: has_expect(M, P, lambda w: exp(t * X(0, w)), m(t)) = mu
    b, tb = choose(tilted_mean(et, bd, v0))
    s1: abs(x - 2 * (d * t) - b) <= h * (2 * (K * K) + d + 1) = top_slope(mu, bd, tb, h0, i1, ht)
    s2: abs(t) <= 1 + (R + 1) / d = tilt_size(d1, qd, t2)
    s3: 8 * (d * abs(t)) <= e = tilt_shift(d1, d2, t2, p)
    s4: t * b + abs(t) * g - log(m(t)) + g <= R + e = tilt_exponent(t1, s1, i6, s2, g2, d0, g3)
    s5: abs(d * t) == abs(d) * abs(t) = L.real_abs_mul
    s6: abs(d) == d = arith(d0)
    s7: abs(d) * abs(t) == d * abs(t) == d * abs(t) = by(s6, L.eq_refl)
    s8: abs(b - x) <= e / 2 = arith(s1, i3, s3, s5, s7)
    gb: 0 <= g * (1 + (R + 1) / d) = L.real_le_mul(g3, b0)
    ge: g * (1 + (1 + (R + 1) / d)) == g + g * (1 + (R + 1) / d) = ring
    s9: abs(b - x) + g <= e = linarith(s8, g2, gb, ge)
    N, hN = choose(cramer_tilted(ii, mo, bd, k0, tb, g0))
    for n in nat:
        if N <= n:
            y: N <= n
            y0: 0 <= real(n) = L.real_pos
            y1: exp(-(real(n) * (t * b + abs(t) * g - log(m(t)) + g))) <= P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * g}) = by(hN, y)
            y2: real(n) * (t * b + abs(t) * g - log(m(t)) + g) <= real(n) * (R + e) = mul_mono(s4, y0)
            y3: -(real(n) * (R + e)) <= -(real(n) * (t * b + abs(t) * g - log(m(t)) + g)) = linarith(y2)
            y4: exp(-(real(n) * (R + e))) <= exp(-(real(n) * (t * b + abs(t) * g - log(m(t)) + g))) = exp_mono(y3)
            y5: random_var(M, lambda w: psum(lambda i: X(i, w), n)) = L.rv_psum(sg, xr)
            y6: P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * b) < real(n) * g}) <= P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * e}) = near_inside(hp, y5, y0, s9)
            k: exp(-(real(n) * (R + e))) <= P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * e}) = linarith(y1, y4, y6)
    return by(k, witness=N)


@theorem(theory="cramer")
def upper_point(S: real, u: real, x: real, d: real, N: real):
    show(exp(N * (u * x - abs(u) * d)) * (real(1) if abs(S - N * x) < N * d else real(0)) <= exp(u * S))
    p: 0 <= exp(u * S) = L.real_exp_pos_le
    if abs(S - N * x) < N * d:
        y: abs(S - N * x) < N * d
        i: (real(1) if abs(S - N * x) < N * d else real(0)) == 1 = L.if_P(y)
        y0: 0 <= abs(u) = arith
        y1: abs(S - N * x) <= N * d = linarith(y)
        y2: abs(u) * abs(S - N * x) <= abs(u) * (N * d) = mul_mono(y1, y0)
        y3: abs(u * (S - N * x)) == abs(u) * abs(S - N * x) = L.real_abs_mul
        y4: -(u * (S - N * x)) <= abs(u * (S - N * x)) = arith
        y5: N * (u * x - abs(u) * d) == u * S - u * (S - N * x) - abs(u) * (N * d) = ring
        y6: N * (u * x - abs(u) * d) <= u * S = linarith(y2, y3, y4, y5)
        y7: exp(N * (u * x - abs(u) * d)) <= exp(u * S) = exp_mono(y6)
        y8: exp(N * (u * x - abs(u) * d)) * (real(1) if abs(S - N * x) < N * d else real(0)) == exp(N * (u * x - abs(u) * d)) * 1 == exp(N * (u * x - abs(u) * d)) = by(i, ring)
        r: exp(N * (u * x - abs(u) * d)) * (real(1) if abs(S - N * x) < N * d else real(0)) <= exp(u * S) = linarith(y7, y8)
    else:
        y: ~(abs(S - N * x) < N * d)
        i: (real(1) if abs(S - N * x) < N * d else real(0)) == 0 = L.if_not_P(y)
        y8: exp(N * (u * x - abs(u) * d)) * (real(1) if abs(S - N * x) < N * d else real(0)) == exp(N * (u * x - abs(u) * d)) * 0 == 0 = by(i, ring)
        r: exp(N * (u * x - abs(u) * d)) * (real(1) if abs(S - N * x) < N * d else real(0)) <= exp(u * S) = linarith(p, y8)


@theorem(theory="cramer")
def cramer_upper(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: real, u: real, x: real, R: real):
    """Cramér's upper bound near a point. If ``R`` is below ``u x - log E exp (u X)`` for some ``u``,
    the mean is in a neighbourhood of ``x`` at most with the probability ``exp (-(n R))``."""
    ii, mo, r = given(indep(M, P, X), all(has_expect(M, P, lambda w: exp(u * X(i, w)), m) for i in nat), R < u * x - log(m))
    show(any((0 < d) & all(P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d}) <= exp(-(real(n) * R)) for n in nat) for d in real))
    x0 = L.indep_def(ii)
    hp = L.conjD1(x0)
    sg = L.prob_space_sigma(hp)
    xr = L.conjD1(L.conjD2(x0))
    u0: 0 <= abs(u) = arith
    v: 0 < u * x - log(m) - R = linarith(r)
    d, hd = choose(pick_small(u0, v))
    d0 = L.conjD1(hd)
    d1 = L.conjD2(L.conjD2(hd))
    d2: d * (1 + abs(u)) == d + abs(u) * d = ring
    d3: 0 <= u * x - abs(u) * d - log(m) - R = linarith(d0, d1, d2)
    for n in nat:
        y0: 0 <= real(n) = L.real_pos
        q: random_var(M, lambda w: psum(lambda i: X(i, w), n)) = L.rv_psum(sg, xr)
        ev: {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d} in M = near_event(sg, q)
        i1: has_expect(M, P, lambda w: real(1) if w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d} else real(0), P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d})) = L.expect_indicator(hp, ev)
        g0: has_expect(M, P, lambda w: exp(real(n) * (u * x - abs(u) * d)) * (real(1) if w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d} else real(0)), exp(real(n) * (u * x - abs(u) * d)) * P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d})) = L.expect_scale(i1)
        f0: has_expect(M, P, lambda w: exp(u * psum(lambda i: X(i, w), n)), exp(real(n) * log(m))) = expect_exp_same(ii, mo)
        for w in a:
            k: exp(real(n) * (u * x - abs(u) * d)) * (real(1) if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d else real(0)) <= exp(u * psum(lambda i: X(i, w), n)) = upper_point
            mm: (w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d}) == (abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d) = L.member_collect
            k1: exp(real(n) * (u * x - abs(u) * d)) * (real(1) if w in {w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d} else real(0)) <= exp(u * psum(lambda i: X(i, w), n)) = by(mm, k)
        a1: exp(real(n) * (u * x - abs(u) * d)) * P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d}) <= exp(real(n) * log(m)) = L.expect_mono(g0, f0, k1)
        o: P({w for w in a if abs(psum(lambda i: X(i, w), n) - real(n) * x) < real(n) * d}) <= exp(-(real(n) * R)) = upper_step(a1, d3, y0)
    al = L.conjI(d0, o)
    return by(al, witness=d)
