# ruff: noqa: F821, F841
"""Proofs of realseries theorems about real segments and convexity.

The endpoint lemmas unfold `closed_real_segment` through its defining equation, because
the `if` form of `closed_real_segment_interval` cannot be written in pyproof. The witness
is a difference `a - a` (resp. `a - a + 1`) so that the literal is a `real`.
"""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="realseries")
def ends_in_real_segment1(a: real, b: real):
    show(a in closed_real_segment(a, b))
    assert a == (1 - (a - a)) * a + (a - a) * b, by(ring)
    assert 0 <= a - a, by(linarith)
    assert a - a <= 1, by(linarith)
    assert a == (1 - (a - a)) * a + (a - a) * b and 0 <= a - a and a - a <= 1, by(auto)
    assert any(a == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real), by(witness=a - a)
    assert a in closed_real_segment(a, b), by(L.closed_real_segment_def, L.member_collect)


@theorem(theory="realseries")
def ends_in_real_segment2(a: real, b: real):
    show(b in closed_real_segment(a, b))
    assert b == (1 - (a - a + 1)) * a + (a - a + 1) * b, by(ring)
    assert 0 <= a - a + 1, by(linarith)
    assert a - a + 1 <= 1, by(linarith)
    assert b == (1 - (a - a + 1)) * a + (a - a + 1) * b and 0 <= a - a + 1 and a - a + 1 <= 1, by(auto)
    assert any(b == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real), by(witness=a - a + 1)
    assert b in closed_real_segment(a, b), by(L.closed_real_segment_def, L.member_collect)


@theorem(theory="realseries")
def real_convex_lmul(c: real, f: Fn[real, real], s: Set[real]):
    given(hc=0 <= c, hf=real_convex_on(f, s))
    show(real_convex_on(lambda x: c * f(x), s))
    # The unfolded definitions, with the nested hypotheses curried as in the stored form.
    fdef: real_convex_on(f, s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real) = L.real_convex_on_def
    gdef: real_convex_on(lambda x: c * f(x), s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, c * f(u * x + v * y) <= u * (c * f(x)) + v * (c * f(y))))))) for v in real) for u in real) for y in real) for x in real) = L.real_convex_on_def
    hall: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        assert f(u * x + v * y) <= u * f(x) + v * f(y), by(hall)
                                        assert c * f(u * x + v * y) <= c * (u * f(x) + v * f(y)), by(L.real_le_lmul)
                                        assert c * (u * f(x) + v * f(y)) == u * (c * f(x)) + v * (c * f(y)), by(ring)
                                        assert c * f(u * x + v * y) <= u * (c * f(x)) + v * (c * f(y)), by(auto)
    assert all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, c * f(u * x + v * y) <= u * (c * f(x)) + v * (c * f(y))))))) for v in real) for u in real) for y in real) for x in real), by(auto)
    assert real_convex_on(lambda x: c * f(x), s), by(auto)


@theorem(theory="realseries")
def real_sum_integral_ubound_increasing(f: Fn[real, real], g: Fn[real, real], m: nat, n: nat):
    given(hmn=m <= n,
          hd=all(implies(x in real_closed_interval(of_nat(m), of_nat(n) + 1), has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(of_nat(m), of_nat(n) + 1)))) for x in real),
          inc=all(all(implies(of_nat(m) <= x, implies(x <= y, implies(y <= of_nat(n) + 1, f(x) <= f(y)))) for y in real) for x in real))
    show(sum(nat_interval(m, n), lambda k: f(of_nat(k))) <= g(of_nat(n) + 1) - g(of_nat(m)))
    for k in nat:
        if m <= k:
            if k <= n:
                mk: real(m) <= real(k) = L.real_of_nat_le
                kn: real(k) <= real(n) = L.real_of_nat_le
                up: real(k) <= real(k) + 1 = linarith
                for x in real:
                    if x in real_closed_interval(real(k), real(k) + 1):
                        bx: real(k) <= x and x <= real(k) + 1 = L.in_real_closed_interval
                        bx1: real(m) <= x and x <= real(n) + 1 = by(arith, bx, mk, kn)
                        xin: x in real_closed_interval(real(m), real(n) + 1) = L.in_real_closed_interval
                for x in real_closed_interval(real(k), real(k) + 1):
                    x1: x in real_closed_interval(real(m), real(n) + 1) = xin
                sub: real_closed_interval(real(k), real(k) + 1) <= real_closed_interval(real(m), real(n) + 1) = L.subsetI
                for x in real:
                    if x in real_closed_interval(real(k), real(k) + 1):
                        x2: x in real_closed_interval(real(m), real(n) + 1) = xin
                        dx: has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(real(m), real(n) + 1))) = hd
                        dk: has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(real(k), real(k) + 1))) = L.has_real_derivative_within_subset(dx, sub)
                mv: any(x in real_closed_interval(real(k), real(k) + 1) and g(real(k) + 1) - g(real(k)) == f(x) * (real(k) + 1 - real(k)) for x in real) = L.real_mvt_very_simple(up, dk)
                x = choose(mv)
                xk: x in real_closed_interval(real(k), real(k) + 1) = auto
                bd: real(k) <= x and x <= real(k) + 1 = by(L.in_real_closed_interval, xk)
                val: g(real(k) + 1) - g(real(k)) == f(x) * (real(k) + 1 - real(k)) = auto
                val1: f(x) * (real(k) + 1 - real(k)) == f(x) = ring
                lo: real(k) <= x = L.conjD1(bd)
                hi: x <= real(n) + 1 = linarith
                fx: f(real(k)) <= f(x) = inc
                k1 = L.real_of_nat_add(k, 1)
                cast: real(k) + 1 == real(k + 1) = by(L.real_one_def, k1)
                le0: f(real(k)) <= g(real(k) + 1) - g(real(k)) = by(linarith, fx, val, val1)
                le: f(real(k)) <= g(real(k + 1)) - g(real(k)) = by(cast, le0)
    s1: sum(nat_interval(m, n), lambda k: f(real(k))) <= sum(nat_interval(m, n), lambda k: g(real(k + 1)) - g(real(k))) = L.sum_le_natseg
    n1 = L.real_of_nat_add(n, 1)
    c1: real(n) + 1 == real(n + 1) = by(L.real_one_def, n1)
    s2: (sum(nat_interval(m, n), lambda k: g(real(k + 1)) - g(real(k))) == IF(m <= n, g(real(n + 1)) - g(real(m)), 0)
         == g(real(n + 1)) - g(real(m)) == g(real(n) + 1) - g(real(m))) = by(L.sum_diffs_alt, L.if_P, c1)
    return by(linarith, s1, s2)


@theorem(theory="realseries")
def real_sum_integral_lbound_increasing(f: Fn[real, real], g: Fn[real, real], m: nat, n: nat):
    given(hmn=m <= n,
          hd=all(implies(x in real_closed_interval(of_nat(m) - 1, of_nat(n)), has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(of_nat(m) - 1, of_nat(n))))) for x in real),
          inc=all(all(implies(of_nat(m) - 1 <= x, implies(x <= y, implies(y <= of_nat(n), f(x) <= f(y)))) for y in real) for x in real))
    show(g(of_nat(n)) - g(of_nat(m) - 1) <= sum(nat_interval(m, n), lambda k: f(of_nat(k))))
    for k in nat:
        if m <= k:
            if k <= n:
                mk: real(m) <= real(k) = L.real_of_nat_le
                kn: real(k) <= real(n) = L.real_of_nat_le
                up: real(k) - 1 <= real(k) = linarith
                for x in real:
                    if x in real_closed_interval(real(k) - 1, real(k)):
                        bx: real(k) - 1 <= x and x <= real(k) = L.in_real_closed_interval
                        bx1: real(m) - 1 <= x and x <= real(n) = by(arith, bx, mk, kn)
                        xin: x in real_closed_interval(real(m) - 1, real(n)) = L.in_real_closed_interval
                for x in real_closed_interval(real(k) - 1, real(k)):
                    x1: x in real_closed_interval(real(m) - 1, real(n)) = xin
                sub: real_closed_interval(real(k) - 1, real(k)) <= real_closed_interval(real(m) - 1, real(n)) = L.subsetI
                for x in real:
                    if x in real_closed_interval(real(k) - 1, real(k)):
                        x2: x in real_closed_interval(real(m) - 1, real(n)) = xin
                        dx: has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(real(m) - 1, real(n)))) = hd
                        dk: has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(real(k) - 1, real(k)))) = L.has_real_derivative_within_subset(dx, sub)
                mv: any(x in real_closed_interval(real(k) - 1, real(k)) and g(real(k)) - g(real(k) - 1) == f(x) * (real(k) - (real(k) - 1)) for x in real) = L.real_mvt_very_simple(up, dk)
                x = choose(mv)
                xk: x in real_closed_interval(real(k) - 1, real(k)) = auto
                bd: real(k) - 1 <= x and x <= real(k) = by(L.in_real_closed_interval, xk)
                val: g(real(k)) - g(real(k) - 1) == f(x) * (real(k) - (real(k) - 1)) = auto
                val1: f(x) * (real(k) - (real(k) - 1)) == f(x) = ring
                lo: real(m) - 1 <= x = linarith
                hi: x <= real(k) = L.conjD2(bd)
                fx: f(x) <= f(real(k)) = inc
                k1 = L.real_of_nat_add(k, 1)
                cast: real(k) + 1 == real(k + 1) = by(L.real_one_def, k1)
                shift: real(k) == real(k + 1) - 1 = by(linarith, cast)
                gk: g(real(k)) == g(real(k + 1) - 1) == g(real(k + 1) - 1) = by(shift, auto)
                le: g(real(k + 1) - 1) - g(real(k) - 1) <= f(real(k)) = by(linarith, fx, val, val1, gk)
    s1: sum(nat_interval(m, n), lambda k: g(real(k + 1) - 1) - g(real(k) - 1)) <= sum(nat_interval(m, n), lambda k: f(real(k))) = L.sum_le_natseg
    n1 = L.real_of_nat_add(n, 1)
    c1: real(n) + 1 == real(n + 1) = by(L.real_one_def, n1)
    c2: real(n) == real(n + 1) - 1 = by(linarith, c1)
    s2: (sum(nat_interval(m, n), lambda k: g(real(k + 1) - 1) - g(real(k) - 1)) == IF(m <= n, g(real(n + 1) - 1) - g(real(m) - 1), 0)
         == g(real(n + 1) - 1) - g(real(m) - 1) == g(real(n)) - g(real(m) - 1)) = by(L.sum_diffs_alt, L.if_P, c2)
    return by(linarith, s1, s2)


@theorem(theory="realseries")
def closed_real_interval_subset_real_segment(a: real, b: real):
    show(real_closed_interval(a, b) <= closed_real_segment(a, b))
    for x in real_closed_interval(a, b):
        bx: a <= x and x <= b = L.in_real_closed_interval
        ab: a <= b = by(linarith, bx)
        sg: closed_real_segment(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(a, b) = by(L.closed_real_segment_interval, L.if_P)
        x_in: x in closed_real_segment(a, b) = by(sg, x in real_closed_interval(a, b))
    return L.subsetI


@theorem(theory="realseries")
def is_realinterval_closed_segment(a: real, b: real):
    show(is_realinterval(closed_real_segment(a, b)))
    for u in real:
        for v in real:
            i0: is_realinterval({x for x in real if u <= x and x <= v}) = L.is_realinterval_clauses_8
            iv: is_realinterval(real_closed_interval(u, v)) = by(L.real_closed_interval_def, i0)
    if a <= b:
        i1: is_realinterval(real_closed_interval(a, b)) = iv
        s1: closed_real_segment(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(a, b) = by(L.closed_real_segment_interval, L.if_P)
        return by(s1, i1)
    else:
        i2: is_realinterval(real_closed_interval(b, a)) = iv
        s2: closed_real_segment(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(b, a) = by(L.closed_real_segment_interval, L.if_not_P)
        return by(s2, i2)
