# ruff: noqa: F722, F821, F841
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


# Integral bounds of sums, decreasing case. The lower bound is the increasing upper bound for
# `-f` and `-g`; the increasing lower bound is stored after the decreasing upper bound, so that
# one repeats the mean value argument.


@theorem(theory="realseries")
def real_sum_integral_ubound_decreasing(f: Fn[real, real], g: Fn[real, real], m: nat, n: nat):
    given(hmn=m <= n,
          hd=all(implies(x in real_closed_interval(of_nat(m) - 1, of_nat(n)), has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(of_nat(m) - 1, of_nat(n))))) for x in real),
          dec=all(all(implies(of_nat(m) - 1 <= x, implies(x <= y, implies(y <= of_nat(n), f(y) <= f(x)))) for y in real) for x in real))
    show(sum(nat_interval(m, n), lambda k: f(of_nat(k))) <= g(of_nat(n)) - g(of_nat(m) - 1))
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
                fx: f(real(k)) <= f(x) = dec
                k1 = L.real_of_nat_add(k, 1)
                cast: real(k) + 1 == real(k + 1) = by(L.real_one_def, k1)
                shift: real(k) == real(k + 1) - 1 = by(linarith, cast)
                gk: g(real(k)) == g(real(k + 1) - 1) == g(real(k + 1) - 1) = by(shift, auto)
                le: f(real(k)) <= g(real(k + 1) - 1) - g(real(k) - 1) = by(linarith, fx, val, val1, gk)
    s1: sum(nat_interval(m, n), lambda k: f(real(k))) <= sum(nat_interval(m, n), lambda k: g(real(k + 1) - 1) - g(real(k) - 1)) = L.sum_le_natseg
    n1 = L.real_of_nat_add(n, 1)
    c1: real(n) + 1 == real(n + 1) = by(L.real_one_def, n1)
    c2: real(n) == real(n + 1) - 1 = by(linarith, c1)
    s2: (sum(nat_interval(m, n), lambda k: g(real(k + 1) - 1) - g(real(k) - 1)) == IF(m <= n, g(real(n + 1) - 1) - g(real(m) - 1), 0)
         == g(real(n + 1) - 1) - g(real(m) - 1) == g(real(n)) - g(real(m) - 1)) = by(L.sum_diffs_alt, L.if_P, c2)
    return by(linarith, s1, s2)


@theorem(theory="realseries")
def real_sum_integral_lbound_decreasing(f: Fn[real, real], g: Fn[real, real], m: nat, n: nat):
    given(hmn=m <= n,
          hd=all(implies(x in real_closed_interval(of_nat(m), of_nat(n) + 1), has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(of_nat(m), of_nat(n) + 1)))) for x in real),
          dec=all(all(implies(of_nat(m) <= x, implies(x <= y, implies(y <= of_nat(n) + 1, f(y) <= f(x)))) for y in real) for x in real))
    show(g(of_nat(n) + 1) - g(of_nat(m)) <= sum(nat_interval(m, n), lambda k: f(of_nat(k))))
    for x in real:
        if x in real_closed_interval(real(m), real(n) + 1):
            dx: has_real_derivative(g, f(x), within(atreal(x), real_closed_interval(real(m), real(n) + 1))) = hd
            dn: has_real_derivative(lambda y: -g(y), -f(x), within(atreal(x), real_closed_interval(real(m), real(n) + 1))) = L.has_real_derivative_neg(dx)
    for x in real:
        for y in real:
            if real(m) <= x:
                if x <= y:
                    if y <= real(n) + 1:
                        fxy: f(y) <= f(x) = dec
                        inc: -f(x) <= -f(y) = by(linarith, fxy)
    b: sum(nat_interval(m, n), lambda k: -f(real(k))) <= -g(real(n) + 1) - -g(real(m)) = L.real_sum_integral_ubound_increasing(f=lambda x: -f(x), g=lambda x: -g(x))
    s: sum(nat_interval(m, n), lambda k: -f(real(k))) == -sum(nat_interval(m, n), lambda k: f(real(k))) = L.sum_neg
    return by(linarith, b, s)


# Taylor's theorem. With `x` fixed, `y ↦ sum {0..n} (λi. f i y * (x - y) ^ i / i!)` has the
# telescoping derivative `f (n + 1) y * (x - y) ^ n / n!`. Rolle's theorem for that sum plus
# `K * (x - y) ^ (n + 1) / (n + 1)!`, with `K` chosen so that both ends agree, gives the
# Lagrange form of the remainder on either side of `x`.

NEW = [
    ("real_differentiable_bound", {"name": "taylor_fact_pos", "ty": "thm", "vars": {"n": "nat"}, "prop": "(0::real) < of_nat (fact n)"}),
    ("taylor_fact_pos", {"name": "taylor_fact_add1", "ty": "thm", "vars": {"n": "nat"}, "prop": "(of_nat::nat ⇒ real) (fact (n + 1)) = of_nat (n + 1) * of_nat (fact n)"}),
    ("taylor_fact_add1", {"name": "taylor_quotient", "ty": "thm",
                        "vars": {"F": "real", "G": "real", "a": "real", "b": "real", "k": "real", "p": "real", "q": "real"},
                        "prop": "0 < F ⟶ 0 < G ⟶ G = k * F ⟶ (a * (k * p * -1) + b * q) / G = b * q / G - a * p / F"}),
    ("taylor_quotient", {"name": "taylor_coefficient_exists", "ty": "thm", "vars": {"F": "real", "d": "real", "p": "real"},
                         "prop": "0 < F ⟶ ¬(p = 0) ⟶ (∃K. K * p / F = d)"}),
    ("taylor_coefficient_exists", {"name": "taylor_coefficient_unique", "ty": "thm",
                                   "vars": {"F": "real", "G": "real", "a": "real", "b": "real", "p": "real", "q": "real"},
                                   "prop": "0 < F ⟶ ¬(p = 0) ⟶ a * p / F + (0 * q / G - b * p / F) = 0 ⟶ a = b"}),
    ("taylor_coefficient_unique", {"name": "taylor_error_le", "ty": "thm",
                                   "vars": {"B": "real", "F": "real", "c": "real", "d": "real", "k": "nat"},
                                   "prop": "0 < F ⟶ abs c ≤ B ⟶ abs (c * d ^ k / F) ≤ B * abs d ^ k / F"}),
    ("taylor_error_le", {"name": "taylor_derivative_ext", "ty": "thm",
                         "vars": {"f": "real ⇒ real", "f1": "real", "g": "real ⇒ real", "net": "real net"},
                         "prop": "(∀y. g y = f y) ⟶ has_real_derivative f f1 net ⟶ has_real_derivative g f1 net"}),
    ("taylor_derivative_ext", {"name": "taylor_term_derivative", "ty": "thm",
                                 "vars": {"g": "real ⇒ real", "g1": "real", "m": "nat", "s": "real set", "t": "real", "x": "real"},
                                 "prop": "has_real_derivative g g1 (within (atreal t) s) ⟶ has_real_derivative (λy. g y * (x - y) ^ (m + 1) / of_nat (fact (m + 1))) (g1 * (x - t) ^ (m + 1) / of_nat (fact (m + 1)) - g t * (x - t) ^ m / of_nat (fact m)) (within (atreal t) s)"}),
    ("taylor_term_derivative", {"name": "taylor_sum_derivative", "ty": "thm",
                                "vars": {"f": "nat ⇒ real ⇒ real", "n": "nat", "s": "real set", "t": "real", "x": "real"},
                                "prop": "(∀i. i ≤ n ⟶ has_real_derivative (f i) (f (i + 1) t) (within (atreal t) s)) ⟶ has_real_derivative (λy. sum ({0..n}) (λi. f i y * (x - y) ^ i / of_nat (fact i))) (f (n + 1) t * (x - t) ^ n / of_nat (fact n)) (within (atreal t) s)"}),
    ("taylor_sum_derivative", {"name": "taylor_remainder_self", "ty": "thm", "vars": {"c": "real", "n": "nat", "x": "real"},
                               "prop": "c * (x - x) ^ (n + 1) / of_nat (fact (n + 1)) = 0"}),
    ("taylor_remainder_self", {"name": "taylor_sum_self", "ty": "thm",
                               "vars": {"f": "nat ⇒ real ⇒ real", "n": "nat", "x": "real"},
                               "prop": "sum ({0..n}) (λi. f i x * (x - x) ^ i / of_nat (fact i)) = f 0 x"}),
    ("taylor_sum_self", {"name": "taylor_sum_cong", "ty": "thm",
                         "vars": {"f": "nat ⇒ real ⇒ real", "n": "nat", "p": "real", "q": "real", "x": "real"},
                         "prop": "p = q ⟶ sum ({0..n}) (λi. f i p * (x - p) ^ i / of_nat (fact i)) = sum ({0..n}) (λi. f i q * (x - q) ^ i / of_nat (fact i))"}),
    ("taylor_sum_cong", {"name": "taylor_mvt_interval", "ty": "thm",
                         "vars": {"a": "real", "f": "nat ⇒ real ⇒ real", "n": "nat", "u": "real", "v": "real", "x": "real"},
                         "prop": "u < v ⟶ a = u ∧ x = v ∨ a = v ∧ x = u ⟶ (∀i. ∀t. t ∈ real_closed_interval u v ⟶ i ≤ n ⟶ has_real_derivative (f i) (f (i + 1) t) (within (atreal t) (real_closed_interval u v))) ⟶ (∃t. t ∈ real_closed_interval u v ∧ f 0 x = sum ({0..n}) (λi. f i a * (x - a) ^ i / of_nat (fact i)) + f (n + 1) t * (x - a) ^ (n + 1) / of_nat (fact (n + 1)))"}),
    ("real_taylor_mvt_neg", {"name": "taylor_bound_interval", "ty": "thm",
                             "vars": {"B": "real", "f": "nat ⇒ real ⇒ real", "n": "nat", "s": "real set", "u": "real", "v": "real", "w": "real", "z": "real"},
                             "prop": "is_realinterval s ⟶ (∀i. ∀x. x ∈ s ⟶ i ≤ n ⟶ has_real_derivative (f i) (f (i + 1) x) (within (atreal x) s)) ⟶ (∀x. x ∈ s ⟶ abs (f (n + 1) x) ≤ B) ⟶ u ∈ s ⟶ v ∈ s ⟶ u < v ⟶ w = u ∧ z = v ∨ w = v ∧ z = u ⟶ abs (f 0 z - sum ({0..n}) (λi. f i w * (z - w) ^ i / of_nat (fact i))) ≤ B * abs (z - w) ^ (n + 1) / of_nat (fact (n + 1))"}),
]


@theorem(theory="realseries")
def taylor_fact_pos(n: nat):
    show(real(0) < real(fact(n)))
    a: 0 < fact(n) = L.fact_lt
    b: real(nat(0)) < real(fact(n)) = L.real_of_nat_lt
    c: 0 == real(nat(0)) = L.real_zero_def
    return by(linarith, b, c)


@theorem(theory="realseries")
def taylor_fact_add1(n: nat):
    show(real(fact(n + 1)) == real(n + 1) * real(fact(n)))
    sn: n + 1 == Suc(n) = auto
    fs: fact(n + 1) == fact(Suc(n)) == Suc(n) * fact(n) == (n + 1) * fact(n) = by(sn, L.fact_def_2, sn)
    chain: real(fact(n + 1)) == real((n + 1) * fact(n)) == real(n + 1) * real(fact(n)) = by(fs, L.real_of_nat_mul)


@theorem(theory="realseries")
def taylor_quotient(F: real, G: real, a: real, b: real, k: real, p: real, q: real):
    given(hF=0 < F, hG=0 < G, hk=G == k * F)
    show((a * (k * p * -1) + b * q) / G == b * q / G - a * p / F)
    nF: ~(F == 0) = by(arith, hF)
    nG: ~(G == 0) = by(arith, hG)
    iF: real_inverse(F) * F == 1 = L.real_mul_linv
    iG: real_inverse(G) * G == 1 = L.real_mul_linv
    iK: real_inverse(G) * (k * F) == real_inverse(G) * G == 1 = by(hk, iG)
    r1: real_inverse(F) * (real_inverse(G) * (k * F)) == (real_inverse(F) * F) * (k * real_inverse(G)) = ring
    r2: (real_inverse(F) == real_inverse(F) * 1 == real_inverse(F) * (real_inverse(G) * (k * F))
         == (real_inverse(F) * F) * (k * real_inverse(G)) == 1 * (k * real_inverse(G)) == k * real_inverse(G)) = by(L.real_mul_rid, iK, r1, iF, L.real_mul_lid)
    m: (a * (k * p * -1) + b * q) * real_inverse(G) == b * q * real_inverse(G) - a * p * (k * real_inverse(G)) = ring
    chain: ((a * (k * p * -1) + b * q) / G == (a * (k * p * -1) + b * q) * real_inverse(G)
            == b * q * real_inverse(G) - a * p * (k * real_inverse(G)) == b * q * real_inverse(G) - a * p * real_inverse(F)
            == b * q / G - a * p / F) = by(L.real_divide_def, m, r2, (L.real_divide_def(x=b * q, y=G), L.real_divide_def(x=a * p, y=F)))


@theorem(theory="realseries")
def taylor_coefficient_exists(F: real, d: real, p: real):
    given(hF=0 < F, hp=~(p == 0))
    show(any(K * p / F == d for K in real))
    c: d * F / p * p == d * F = L.real_div_rmul
    c1: d * F == d * F / p * p = by(linarith, c)
    e: d == d * F / p * p / F = by(L.real_eq_rdiv_eq, c1)
    e1: d * F / p * p / F == d = by(linarith, e)
    return by(witness=d * F / p)


@theorem(theory="realseries")
def taylor_coefficient_unique(F: real, G: real, a: real, b: real, p: real, q: real):
    given(hF=0 < F, hp=~(p == 0), h=a * p / F + (0 * q / G - b * p / F) == 0)
    show(a == b)
    nF: ~(F == 0) = by(arith, hF)
    z: 0 * q / G == 0 / G == 0 * real_inverse(G) == 0 = by(L.real_mul_lzero, L.real_divide_def, L.real_mul_lzero)
    e: a * p / F == b * p / F = by(linarith, h, z)
    c1: a * p / F * F == a * p = L.real_div_rmul
    c2: b * p / F * F == b * p = L.real_div_rmul
    c3: a * p == a * p / F * F == b * p / F * F == b * p = by(c1, e, c2)
    r: (a - b) * p == a * p - b * p = ring
    r1: (a - b) * p == 0 = by(linarith, r, c3)
    d: a - b == 0 or p == 0 = by(L.real_entire, r1)
    d1: a - b == 0 = by(auto, d, hp)
    return by(linarith, d1)


@theorem(theory="realseries")
def taylor_error_le(B: real, F: real, c: real, d: real, k: nat):
    given(hF=0 < F, hc=abs(c) <= B)
    show(abs(c * power(d, k) / F) <= B * power(abs(d), k) / F)
    F0: F >= 0 = by(linarith, hF)
    aF: abs(F) == F = L.real_abs_pos_eq
    e: abs(c * power(d, k) / F) == abs(c * power(d, k)) / abs(F) == abs(c) * abs(power(d, k)) / F == abs(c) * power(abs(d), k) / F = by(L.real_abs_div, (L.real_abs_mul, aF), L.real_abs_pow)
    p0: 0 <= abs(d) = L.real_abs_pos
    p1: 0 <= power(abs(d), k) = L.real_pow_le
    nF: ~(F == 0) = by(arith, hF)
    le0: power(abs(d), k) * abs(c) <= power(abs(d), k) * B = L.real_le_lmul(p1, hc)
    co1: power(abs(d), k) * abs(c) == abs(c) * power(abs(d), k) = ring
    co2: power(abs(d), k) * B == B * power(abs(d), k) = ring
    le: abs(c) * power(abs(d), k) <= B * power(abs(d), k) = by(linarith, le0, co1, co2)
    c1: B * power(abs(d), k) / F * F == B * power(abs(d), k) = L.real_div_rmul
    le1: abs(c) * power(abs(d), k) <= B * power(abs(d), k) / F * F = by(linarith, le, c1)
    le2: abs(c) * power(abs(d), k) / F <= B * power(abs(d), k) / F = by(L.real_le_ldiv_eq, le1)
    return by(e, le2)


@theorem(theory="realseries")
def taylor_derivative_ext(f: Fn[real, real], f1: real, g: Fn[real, real], net: "real net"):
    given(h=all(g(y) == f(y) for y in real), hf=has_real_derivative(f, f1, net))
    show(has_real_derivative(g, f1, net))
    e: g == f = L.extension
    return by(e, hf)


@theorem(theory="realseries")
def taylor_term_derivative(g: Fn[real, real], g1: real, m: nat, s: Set[real], t: real, x: real):
    given(hg=has_real_derivative(g, g1, within(atreal(t), s)))
    show(has_real_derivative(lambda y: g(y) * power(x - y, m + 1) / real(fact(m + 1)),
                             g1 * power(x - t, m + 1) / real(fact(m + 1)) - g(t) * power(x - t, m) / real(fact(m)),
                             within(atreal(t), s)))
    c0: has_real_derivative(lambda y: x, 0, within(atreal(t), s)) = L.has_real_derivative_const
    i0: has_real_derivative(lambda y: y, 1, within(atreal(t), s)) = L.has_real_derivative_id
    d1: has_real_derivative(lambda y: x - y, 0 - 1, within(atreal(t), s)) = L.has_real_derivative_sub(c0, i0)
    neg: real(0) - 1 == -real(1) = linarith
    d0: has_real_derivative(lambda y: x - y, -real(1), within(atreal(t), s)) = by(neg, d1)
    n1: m + 1 - 1 == m = auto
    p0: has_real_derivative(lambda y: power(x - y, m + 1), real(m + 1) * power(x - t, m + 1 - 1) * -real(1), within(atreal(t), s)) = L.has_real_derivative_pow_within(d0)
    p1: has_real_derivative(lambda y: power(x - y, m + 1), real(m + 1) * power(x - t, m) * -real(1), within(atreal(t), s)) = by(n1, p0)
    m0: has_real_derivative(lambda y: g(y) * power(x - y, m + 1), g(t) * (real(m + 1) * power(x - t, m) * -real(1)) + g1 * power(x - t, m + 1), within(atreal(t), s)) = L.has_real_derivative_mul_within(hg, p1)
    q0: has_real_derivative(lambda y: g(y) * power(x - y, m + 1) / real(fact(m + 1)), (g(t) * (real(m + 1) * power(x - t, m) * -real(1)) + g1 * power(x - t, m + 1)) / real(fact(m + 1)), within(atreal(t), s)) = L.has_real_derivative_cdiv_within(m0)
    fp: 0 < real(fact(m)) = L.taylor_fact_pos
    fq: 0 < real(fact(m + 1)) = L.taylor_fact_pos
    fs: real(fact(m + 1)) == real(m + 1) * real(fact(m)) = L.taylor_fact_add1
    v: (g(t) * (real(m + 1) * power(x - t, m) * -real(1)) + g1 * power(x - t, m + 1)) / real(fact(m + 1)) == g1 * power(x - t, m + 1) / real(fact(m + 1)) - g(t) * power(x - t, m) / real(fact(m)) = L.taylor_quotient(fp, fq, fs)
    return by(v, q0)


@theorem(theory="realseries")
def taylor_sum_derivative(f: Fn[nat, real, real], n: nat, s: Set[real], t: real, x: real):
    given(h=all(implies(i <= n, has_real_derivative(f(i), f(i + 1, t), within(atreal(t), s))) for i in nat))
    show(has_real_derivative(lambda y: sum(nat_interval(0, n), lambda i: f(i, y) * power(x - y, i) / real(fact(i))),
                             f(n + 1, t) * power(x - t, n) / real(fact(n)), within(atreal(t), s)))
    match n:
        case 0:
            z0: 0 <= 0 = auto
            d: has_real_derivative(f(0), f(0 + 1, t), within(atreal(t), s)) = h
            f0: real(fact(0)) == real(nat(1)) == 1 = by(L.fact_def_1, L.real_one_def)
            for y in real:
                p: f(0, y) * power(x - y, 0) / real(fact(0)) == f(0, y) * 1 / 1 == f(0, y) * 1 == f(0, y) = by((L.real_nat_power_def_1, f0), L.real_div_1, L.real_mul_rid)
                e: sum(nat_interval(0, 0), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) == f(0, y) * power(x - y, 0) / real(fact(0)) == f(0, y) = by(L.sum_sing_natseg, p)
            d1: has_real_derivative(lambda y: sum(nat_interval(0, 0), lambda i: f(i, y) * power(x - y, i) / real(fact(i))), f(0 + 1, t), within(atreal(t), s)) = L.taylor_derivative_ext(e, d)
            v: f(0 + 1, t) * power(x - t, 0) / real(fact(0)) == f(0 + 1, t) * 1 / 1 == f(0 + 1, t) * 1 == f(0 + 1, t) = by((L.real_nat_power_def_1, f0), L.real_div_1, L.real_mul_rid)
            return by(v, d1)
        case Suc(m):
            for i in nat:
                if i <= m:
                    im: i <= m + 1 = linarith
                    hi: has_real_derivative(f(i), f(i + 1, t), within(atreal(t), s)) = h
            ih = taylor_sum_derivative(f, m, s, t, x)
            mm: m + 1 <= m + 1 = linarith
            d: has_real_derivative(f(m + 1), f(m + 1 + 1, t), within(atreal(t), s)) = h
            d1 = L.taylor_term_derivative(d, m=m, x=x)
            a: has_real_derivative(lambda y: sum(nat_interval(0, m), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + f(m + 1, y) * power(x - y, m + 1) / real(fact(m + 1)),
                                   f(m + 1, t) * power(x - t, m) / real(fact(m)) + (f(m + 1 + 1, t) * power(x - t, m + 1) / real(fact(m + 1)) - f(m + 1, t) * power(x - t, m) / real(fact(m))),
                                   within(atreal(t), s)) = L.has_real_derivative_add(ih, d1)
            v: f(m + 1, t) * power(x - t, m) / real(fact(m)) + (f(m + 1 + 1, t) * power(x - t, m + 1) / real(fact(m + 1)) - f(m + 1, t) * power(x - t, m) / real(fact(m))) == f(m + 1 + 1, t) * power(x - t, m + 1) / real(fact(m + 1)) = linarith
            a1: has_real_derivative(lambda y: sum(nat_interval(0, m), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + f(m + 1, y) * power(x - y, m + 1) / real(fact(m + 1)),
                                    f(m + 1 + 1, t) * power(x - t, m + 1) / real(fact(m + 1)), within(atreal(t), s)) = by(v, a)
            m0: 0 < m + 1 = linarith
            m1: 0 <= m + 1 = linarith
            n1: m + 1 - 1 == m = auto
            for y in real:
                e0: sum(nat_interval(0, m + 1), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) == sum(nat_interval(0, m + 1 - 1), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + f(m + 1, y) * power(x - y, m + 1) / real(fact(m + 1)) = L.sum_clauses_right(m0, m1)
                e: sum(nat_interval(0, m + 1), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) == sum(nat_interval(0, m + 1 - 1), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + f(m + 1, y) * power(x - y, m + 1) / real(fact(m + 1)) == sum(nat_interval(0, m), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + f(m + 1, y) * power(x - y, m + 1) / real(fact(m + 1)) = by(e0, n1)
            return L.taylor_derivative_ext(e, a1)


@theorem(theory="realseries")
def taylor_remainder_self(c: real, n: nat, x: real):
    show(c * power(x - x, n + 1) / real(fact(n + 1)) == 0)
    xx: x - x == 0 = L.real_sub_refl
    n0: 0 < n + 1 = linarith
    n1: ~(n + 1 == 0) = by(auto, L.less_lesseq, n0)
    zz: real(0) == 0 and ~(n + 1 == 0) = by(auto, n1)
    p: power(real(0), n + 1) == 0 = by(L.real_pow_eq_0, zz)
    chain: c * power(x - x, n + 1) / real(fact(n + 1)) == c * 0 / real(fact(n + 1)) == 0 * real_inverse(real(fact(n + 1))) == 0 = by((xx, p), (L.real_mul_rzero, L.real_divide_def), L.real_mul_lzero)


@theorem(theory="realseries")
def taylor_sum_self(f: Fn[nat, real, real], n: nat, x: real):
    show(sum(nat_interval(0, n), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) == f(0, x))
    match n:
        case 0:
            f0: real(fact(0)) == real(nat(1)) == 1 = by(L.fact_def_1, L.real_one_def)
            p: f(0, x) * power(x - x, 0) / real(fact(0)) == f(0, x) * 1 / 1 == f(0, x) * 1 == f(0, x) = by((L.real_nat_power_def_1, f0), L.real_div_1, L.real_mul_rid)
            e: sum(nat_interval(0, 0), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) == f(0, x) * power(x - x, 0) / real(fact(0)) == f(0, x) = by(L.sum_sing_natseg, p)
        case Suc(m):
            ih = taylor_sum_self(f, m, x)
            m0: 0 < m + 1 = linarith
            m1: 0 <= m + 1 = linarith
            n1: m + 1 - 1 == m = auto
            e0: sum(nat_interval(0, m + 1), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) == sum(nat_interval(0, m + 1 - 1), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) + f(m + 1, x) * power(x - x, m + 1) / real(fact(m + 1)) = L.sum_clauses_right(m0, m1)
            e1: sum(nat_interval(0, m + 1), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) == sum(nat_interval(0, m + 1 - 1), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) + f(m + 1, x) * power(x - x, m + 1) / real(fact(m + 1)) == sum(nat_interval(0, m), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) + f(m + 1, x) * power(x - x, m + 1) / real(fact(m + 1)) = by(e0, n1)
            z = L.taylor_remainder_self(c=f(m + 1, x), n=m, x=x)
            return by(linarith, e1, z, ih)


@theorem(theory="realseries")
def taylor_sum_cong(f: Fn[nat, real, real], n: nat, p: real, q: real, x: real):
    given(h=p == q)
    show(sum(nat_interval(0, n), lambda i: f(i, p) * power(x - p, i) / real(fact(i))) == sum(nat_interval(0, n), lambda i: f(i, q) * power(x - q, i) / real(fact(i))))
    for i in nat:
        if i in nat_interval(0, n):
            t: f(i, p) * power(x - p, i) / real(fact(i)) == f(i, q) * power(x - q, i) / real(fact(i)) == f(i, q) * power(x - q, i) / real(fact(i)) = by(h, auto)
    return L.sum_eq(t)


@theorem(theory="realseries")
def taylor_mvt_interval(a: real, f: Fn[nat, real, real], n: nat, u: real, v: real, x: real):
    given(huv=u < v, hax=(a == u and x == v) or (a == v and x == u),
          hd=all(all(implies(t in real_closed_interval(u, v), implies(i <= n, has_real_derivative(f(i), f(i + 1, t), within(atreal(t), real_closed_interval(u, v))))) for t in real) for i in nat))
    show(any(t in real_closed_interval(u, v) and f(0, x) == sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) + f(n + 1, t) * power(x - a, n + 1) / real(fact(n + 1)) for t in real))
    fp: 0 < real(fact(n)) = L.taylor_fact_pos
    fq: 0 < real(fact(n + 1)) = L.taylor_fact_pos
    if a == u and x == v:
        au: a == u = L.conjD1
        xv: x == v = L.conjD2
        n1: ~(x - a == 0) = by(arith, huv, au, xv)
    elif a == v and x == u:
        av: a == v = L.conjD1
        xu: x == u = L.conjD2
        n1: ~(x - a == 0) = by(arith, huv, av, xu)
    p1: ~(power(x - a, n + 1) == 0) = L.real_pow_nz
    ex: any(K * power(x - a, n + 1) / real(fact(n + 1)) == f(0, x) - sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) for K in real) = L.taylor_coefficient_exists(fq, p1)
    K = choose(ex)
    hK: K * power(x - a, n + 1) / real(fact(n + 1)) == f(0, x) - sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i)))
    for t in real:
        if t in real_closed_interval(u, v):
            for i in nat:
                if i <= n:
                    di: has_real_derivative(f(i), f(i + 1, t), within(atreal(t), real_closed_interval(u, v))) = hd
            ds: has_real_derivative(lambda y: sum(nat_interval(0, n), lambda i: f(i, y) * power(x - y, i) / real(fact(i))), f(n + 1, t) * power(x - t, n) / real(fact(n)), within(atreal(t), real_closed_interval(u, v))) = L.taylor_sum_derivative(di)
            kc: has_real_derivative(lambda y: K, 0, within(atreal(t), real_closed_interval(u, v))) = L.has_real_derivative_const
            dk: has_real_derivative(lambda y: K * power(x - y, n + 1) / real(fact(n + 1)), 0 * power(x - t, n + 1) / real(fact(n + 1)) - K * power(x - t, n) / real(fact(n)), within(atreal(t), real_closed_interval(u, v))) = L.taylor_term_derivative(kc)
            dp: has_real_derivative(lambda y: sum(nat_interval(0, n), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + K * power(x - y, n + 1) / real(fact(n + 1)),
                                    f(n + 1, t) * power(x - t, n) / real(fact(n)) + (0 * power(x - t, n + 1) / real(fact(n + 1)) - K * power(x - t, n) / real(fact(n))),
                                    within(atreal(t), real_closed_interval(u, v))) = L.has_real_derivative_add(ds, dk)
    s0: sum(nat_interval(0, n), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) == f(0, x) = L.taylor_sum_self
    s1 = L.taylor_remainder_self(c=K, n=n, x=x)
    for p in real:
        for q in real:
            if p == q:
                c1: sum(nat_interval(0, n), lambda i: f(i, p) * power(x - p, i) / real(fact(i))) == sum(nat_interval(0, n), lambda i: f(i, q) * power(x - q, i) / real(fact(i))) = L.taylor_sum_cong
                c2: K * power(x - p, n + 1) / real(fact(n + 1)) == K * power(x - q, n + 1) / real(fact(n + 1)) == K * power(x - q, n + 1) / real(fact(n + 1)) = by(p == q, auto)
                cong: sum(nat_interval(0, n), lambda i: f(i, p) * power(x - p, i) / real(fact(i))) + K * power(x - p, n + 1) / real(fact(n + 1)) == sum(nat_interval(0, n), lambda i: f(i, q) * power(x - q, i) / real(fact(i))) + K * power(x - q, n + 1) / real(fact(n + 1)) = by(linarith, c1, c2)
    ends: (sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) + K * power(x - a, n + 1) / real(fact(n + 1))
           == sum(nat_interval(0, n), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) + K * power(x - x, n + 1) / real(fact(n + 1))) = by(linarith, s0, s1, hK)
    if a == u and x == v:
        au: a == u = L.conjD1
        xv: x == v = L.conjD2
        eu: (sum(nat_interval(0, n), lambda i: f(i, u) * power(x - u, i) / real(fact(i))) + K * power(x - u, n + 1) / real(fact(n + 1))
             == sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) + K * power(x - a, n + 1) / real(fact(n + 1))) = cong
        ev: (sum(nat_interval(0, n), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) + K * power(x - x, n + 1) / real(fact(n + 1))
             == sum(nat_interval(0, n), lambda i: f(i, v) * power(x - v, i) / real(fact(i))) + K * power(x - v, n + 1) / real(fact(n + 1))) = cong
        uv: (sum(nat_interval(0, n), lambda i: f(i, u) * power(x - u, i) / real(fact(i))) + K * power(x - u, n + 1) / real(fact(n + 1))
             == sum(nat_interval(0, n), lambda i: f(i, v) * power(x - v, i) / real(fact(i))) + K * power(x - v, n + 1) / real(fact(n + 1))) = by(linarith, eu, ends, ev)
    elif a == v and x == u:
        av: a == v = L.conjD1
        xu: x == u = L.conjD2
        eu: (sum(nat_interval(0, n), lambda i: f(i, u) * power(x - u, i) / real(fact(i))) + K * power(x - u, n + 1) / real(fact(n + 1))
             == sum(nat_interval(0, n), lambda i: f(i, x) * power(x - x, i) / real(fact(i))) + K * power(x - x, n + 1) / real(fact(n + 1))) = cong
        ev: (sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) + K * power(x - a, n + 1) / real(fact(n + 1))
             == sum(nat_interval(0, n), lambda i: f(i, v) * power(x - v, i) / real(fact(i))) + K * power(x - v, n + 1) / real(fact(n + 1))) = cong
        uv: (sum(nat_interval(0, n), lambda i: f(i, u) * power(x - u, i) / real(fact(i))) + K * power(x - u, n + 1) / real(fact(n + 1))
             == sum(nat_interval(0, n), lambda i: f(i, v) * power(x - v, i) / real(fact(i))) + K * power(x - v, n + 1) / real(fact(n + 1))) = by(linarith, eu, ends, ev)
    same: sum(nat_interval(0, n), lambda i: f(i, u) * power(x - u, i) / real(fact(i))) + K * power(x - u, n + 1) / real(fact(n + 1)) == sum(nat_interval(0, n), lambda i: f(i, v) * power(x - v, i) / real(fact(i))) + K * power(x - v, n + 1) / real(fact(n + 1))
    ro: any(t in real_open_interval(u, v) and f(n + 1, t) * power(x - t, n) / real(fact(n)) + (0 * power(x - t, n + 1) / real(fact(n + 1)) - K * power(x - t, n) / real(fact(n))) == 0 for t in real) = L.real_rolle_simple(huv, same, dp, f=lambda y: sum(nat_interval(0, n), lambda i: f(i, y) * power(x - y, i) / real(fact(i))) + K * power(x - y, n + 1) / real(fact(n + 1)))
    t = choose(ro)
    to: t in real_open_interval(u, v) = auto
    tb: u < t and t < v = L.in_real_open_interval
    t0: f(n + 1, t) * power(x - t, n) / real(fact(n)) + (0 * power(x - t, n + 1) / real(fact(n + 1)) - K * power(x - t, n) / real(fact(n))) == 0 = auto
    if a == u and x == v:
        xv: x == v = L.conjD2
        n2: ~(x - t == 0) = by(arith, tb, xv)
    elif a == v and x == u:
        xu: x == u = L.conjD2
        n2: ~(x - t == 0) = by(arith, tb, xu)
    p2: ~(power(x - t, n) == 0) = L.real_pow_nz
    eK: f(n + 1, t) == K = L.taylor_coefficient_unique(fp, p2, t0)
    tb1: u <= t and t <= v = by(arith, tb)
    tc: t in real_closed_interval(u, v) = L.in_real_closed_interval
    val0: f(0, x) == sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) + K * power(x - a, n + 1) / real(fact(n + 1)) = by(linarith, hK)
    kk: f(n + 1, t) * power(x - a, n + 1) / real(fact(n + 1)) == K * power(x - a, n + 1) / real(fact(n + 1)) == K * power(x - a, n + 1) / real(fact(n + 1)) = by(eK, auto)
    val: f(0, x) == sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / real(fact(i))) + f(n + 1, t) * power(x - a, n + 1) / real(fact(n + 1)) = by(linarith, kk, val0)
    both = L.conjI(tc, val)
    return by(witness=t)


@theorem(theory="realseries")
def real_taylor_mvt_pos(a: real, f: Fn[nat, real, real], n: nat, x: real):
    given(hax=a < x,
          hd=all(all(implies(t in real_closed_interval(a, x), implies(i <= n, has_real_derivative(f(i), f(i + 1, t), within(atreal(t), real_closed_interval(a, x))))) for t in real) for i in nat))
    show(any(t in real_closed_interval(a, x) and f(0, x) == sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / of_nat(fact(i))) + f(n + 1, t) * power(x - a, n + 1) / of_nat(fact(n + 1)) for t in real))
    o: (a == a and x == x) or (a == x and x == a) = auto
    return L.taylor_mvt_interval(hax, o, hd)


@theorem(theory="realseries")
def real_taylor_mvt_neg(a: real, f: Fn[nat, real, real], n: nat, x: real):
    given(hax=x < a,
          hd=all(all(implies(t in real_closed_interval(x, a), implies(i <= n, has_real_derivative(f(i), f(i + 1, t), within(atreal(t), real_closed_interval(x, a))))) for t in real) for i in nat))
    show(any(t in real_closed_interval(x, a) and f(0, x) == sum(nat_interval(0, n), lambda i: f(i, a) * power(x - a, i) / of_nat(fact(i))) + f(n + 1, t) * power(x - a, n + 1) / of_nat(fact(n + 1)) for t in real))
    o: (a == x and x == a) or (a == a and x == x) = auto
    return L.taylor_mvt_interval(hax, o, hd)


@theorem(theory="realseries")
def taylor_bound_interval(B: real, f: Fn[nat, real, real], n: nat, s: Set[real], u: real, v: real, w: real, z: real):
    given(hs=is_realinterval(s),
          hd=all(all(implies(x in s, implies(i <= n, has_real_derivative(f(i), f(i + 1, x), within(atreal(x), s)))) for x in real) for i in nat),
          hB=all(implies(x in s, abs(f(n + 1, x)) <= B) for x in real),
          us=u in s, vs=v in s, huv=u < v, o=(w == u and z == v) or (w == v and z == u))
    show(abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)))
    hs1: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def, hs)
    fq: 0 < real(fact(n + 1)) = L.taylor_fact_pos
    for y in real_closed_interval(u, v):
        yb: u <= y and y <= v = L.in_real_closed_interval
        y1: u <= y = L.conjD1(yb)
        y2: y <= v = L.conjD2(yb)
        sub0: y in s = hs1
    sub: real_closed_interval(u, v) <= s = L.subsetI
    for i in nat:
        for t in real:
            if t in real_closed_interval(u, v):
                if i <= n:
                    ts: t in s = L.subsetE(sub)
                    dt: has_real_derivative(f(i), f(i + 1, t), within(atreal(t), s)) = hd
                    dc: has_real_derivative(f(i), f(i + 1, t), within(atreal(t), real_closed_interval(u, v))) = L.has_real_derivative_within_subset(dt, sub)
    ex: any(t in real_closed_interval(u, v) and f(0, z) == sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i))) + f(n + 1, t) * power(z - w, n + 1) / real(fact(n + 1)) for t in real) = L.taylor_mvt_interval
    t = choose(ex)
    tc: t in real_closed_interval(u, v) = auto
    tv: f(0, z) == sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i))) + f(n + 1, t) * power(z - w, n + 1) / real(fact(n + 1)) = auto
    ts1: t in s = L.subsetE(sub, tc)
    tB: abs(f(n + 1, t)) <= B = hB
    er: abs(f(n + 1, t) * power(z - w, n + 1) / real(fact(n + 1))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)) = L.taylor_error_le(fq, tB)
    td: f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i))) == f(n + 1, t) * power(z - w, n + 1) / real(fact(n + 1)) = by(linarith, tv)
    chain: abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) == abs(f(n + 1, t) * power(z - w, n + 1) / real(fact(n + 1))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)) = by(td, er)


@theorem(theory="realseries")
def real_taylor(B: real, f: Fn[nat, real, real], n: nat, s: Set[real]):
    given(hs=is_realinterval(s),
          hd=all(all(implies(x in s, implies(i <= n, has_real_derivative(f(i), f(i + 1, x), within(atreal(x), s)))) for x in real) for i in nat),
          hB=all(implies(x in s, abs(f(n + 1, x)) <= B) for x in real))
    show(all(all(implies(w in s, implies(z in s, abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)))) for z in real) for w in real))
    fq: 0 < real(fact(n + 1)) = L.taylor_fact_pos
    for w in real:
        for z in real:
            if w in s:
                if z in s:
                    if w < z:
                        o1: (w == w and z == z) or (w == z and z == w) = auto
                        r1: abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)) = L.taylor_bound_interval(u=w, v=z)
                    else:
                        if z < w:
                            o2: (w == z and z == w) or (w == w and z == z) = auto
                            r2: abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)) = L.taylor_bound_interval(u=z, v=w)
                        else:
                            eq: w == z = linarith
                            wB: abs(f(n + 1, w)) <= B = hB
                            er: abs(f(n + 1, w) * power(z - w, n + 1) / real(fact(n + 1))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)) = L.taylor_error_le(fq, wB)
                            s0: sum(nat_interval(0, n), lambda i: f(i, z) * power(z - z, i) / real(fact(i))) == f(0, z) = L.taylor_sum_self
                            eS: sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i))) == sum(nat_interval(0, n), lambda i: f(i, z) * power(z - z, i) / real(fact(i))) = L.taylor_sum_cong
                            s1: sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i))) == sum(nat_interval(0, n), lambda i: f(i, z) * power(z - z, i) / real(fact(i))) == f(0, z) = by(eS, s0)
                            ab: 0 <= abs(f(n + 1, w) * power(z - w, n + 1) / real(fact(n + 1))) = L.real_abs_pos
                            z1: f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i))) == 0 = by(linarith, s1)
                            z2: abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) == abs(real(0)) == 0 = by(z1, L.real_abs_0)
                            r3: abs(f(0, z) - sum(nat_interval(0, n), lambda i: f(i, w) * power(z - w, i) / real(fact(i)))) <= B * power(abs(z - w), n + 1) / real(fact(n + 1)) = by(linarith, z2, ab, er)


# Segments.

NEW += [
    ("open_real_segment", {"name": "closed_real_segment_ordered", "ty": "thm", "vars": {"p": "real", "q": "real"},
                           "prop": "p ≤ q ⟶ closed_real_segment p q = real_closed_interval p q"}),
    ("closed_real_segment_ordered", {"name": "closed_real_segment_sym", "ty": "thm", "vars": {"p": "real", "q": "real"},
                                     "prop": "closed_real_segment p q = closed_real_segment q p"}),
]


@theorem(theory="realseries")
def closed_real_segment_ordered(p: real, q: real):
    given(hpq=p <= q)
    show(closed_real_segment(p, q) == real_closed_interval(p, q))
    for x in real:
        if p <= x and x <= q:
            if p < q:
                # u = (x - p) / (q - p)
                d: 0 < q - p = linarith
                nd: ~(q - p == 0) = by(arith, d)
                c: (x - p) / (q - p) * (q - p) == x - p = L.real_div_rmul
                r: (1 - (x - p) / (q - p)) * p + (x - p) / (q - p) * q == p + (x - p) / (q - p) * (q - p) = ring
                e: x == (1 - (x - p) / (q - p)) * p + (x - p) / (q - p) * q = by(linarith, c, r)
                l0: 0 * (q - p) == 0 = L.real_mul_lzero
                l1: 0 * (q - p) <= x - p = linarith
                l: 0 <= (x - p) / (q - p) = by(L.real_le_rdiv_eq, l1)
                h0: 1 * (q - p) == q - p = L.real_mul_lid
                h1: x - p <= 1 * (q - p) = linarith
                h: (x - p) / (q - p) <= 1 = by(L.real_le_ldiv_eq, h1)
                al: x == (1 - (x - p) / (q - p)) * p + (x - p) / (q - p) * q and 0 <= (x - p) / (q - p) and (x - p) / (q - p) <= 1 = by(auto, e, l, h)
                f1: any(x == (1 - u) * p + u * q and 0 <= u and u <= 1 for u in real) = by(witness=(x - p) / (q - p))
            else:
                xp: x == p = linarith
                t4: (1 - (p - p)) * p + (p - p) * q == p = ring
                t0: x == (1 - (p - p)) * p + (p - p) * q = by(linarith, xp, t4)
                t1: 0 <= p - p = linarith
                t2: p - p <= 1 = linarith
                t3: x == (1 - (p - p)) * p + (p - p) * q and 0 <= p - p and p - p <= 1 = by(auto, t0, t1, t2)
                f1: any(x == (1 - u) * p + u * q and 0 <= u and u <= 1 for u in real) = by(witness=p - p)
        if any(x == (1 - u) * p + u * q and 0 <= u and u <= 1 for u in real):
            ex: any(x == (1 - u) * p + u * q and 0 <= u and u <= 1 for u in real)
            u = choose(ex)
            xu: x == (1 - u) * p + u * q = auto
            u0: 0 <= u = auto
            u1: u <= 1 = auto
            qp: 0 <= q - p = linarith
            v1: 0 <= 1 - u = linarith
            m0: 0 <= u * (q - p) = L.real_le_mul
            m1: 0 <= (1 - u) * (q - p) = L.real_le_mul
            r0: (1 - u) * p + u * q == p + u * (q - p) = ring
            r1: (1 - u) * p + u * q == q - (1 - u) * (q - p) = ring
            b0: p <= x = by(linarith, xu, r0, m0)
            b1: x <= q = by(linarith, xu, r1, m1)
            bwd: p <= x and x <= q = L.conjI(b0, b1)
        both: any(x == (1 - u) * p + u * q and 0 <= u and u <= 1 for u in real) == (p <= x and x <= q) = L.iffI
        mem: (x in closed_real_segment(p, q)) == any(x == (1 - u) * p + u * q and 0 <= u and u <= 1 for u in real) == (p <= x and x <= q) == (x in real_closed_interval(p, q)) = by((L.closed_real_segment_def, L.member_collect), both, L.in_real_closed_interval)
    return L.set_equal_iff


@theorem(theory="realseries")
def closed_real_segment_sym(p: real, q: real):
    show(closed_real_segment(p, q) == closed_real_segment(q, p))
    # Swapping the endpoints replaces u by 1 - u.
    for a in real:
        for b in real:
            for x in closed_real_segment(a, b):
                mem: (x in closed_real_segment(a, b)) == any(x == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real) = by((L.closed_real_segment_def, L.member_collect))
                ex: any(x == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real) = mem
                u = choose(ex)
                xu: x == (1 - u) * a + u * b = auto
                u0: 0 <= u = auto
                u1: u <= 1 = auto
                r0: (1 - u) * a + u * b == (1 - (1 - u)) * b + (1 - u) * a = ring
                w: x == (1 - (1 - u)) * b + (1 - u) * a = by(linarith, xu, r0)
                w0: 0 <= 1 - u = linarith
                w1: 1 - u <= 1 = linarith
                w2: x == (1 - (1 - u)) * b + (1 - u) * a and 0 <= 1 - u and 1 - u <= 1 = by(auto, w, w0, w1)
                ex1: any(x == (1 - u) * b + u * a and 0 <= u and u <= 1 for u in real) = by(witness=1 - u)
                swap: x in closed_real_segment(b, a) = by(L.closed_real_segment_def, L.member_collect)
    s1: closed_real_segment(p, q) <= closed_real_segment(q, p) = L.subsetI
    s2: closed_real_segment(q, p) <= closed_real_segment(p, q) = L.subsetI
    return L.subset_antisym


@theorem(theory="realseries")
def open_real_segment_interval(a: real, b: real):
    show(open_real_segment(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)))
    if a <= b:
        c1: closed_real_segment(a, b) == real_closed_interval(a, b) = L.closed_real_segment_ordered
        i1: IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(a, b) = L.if_P
        r1: (open_real_segment(a, b) == diff(closed_real_segment(a, b), {a, b}) == diff(real_closed_interval(a, b), {a, b})
             == real_open_interval(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a))) = by(L.open_real_segment_def, c1, L.real_open_closed_interval, i1)
    else:
        ba: b <= a = linarith
        c2: closed_real_segment(b, a) == real_closed_interval(b, a) = L.closed_real_segment_ordered
        c3: closed_real_segment(a, b) == closed_real_segment(b, a) == real_closed_interval(b, a) = by(L.closed_real_segment_sym(p=a, q=b), c2)
        for x in real:
            xa: (x in {a}) == (x == a or false) = by((L.member_insert, L.member_empty_simp))
            xb: (x in {b}) == (x == b or false) = by((L.member_insert, L.member_empty_simp))
            xab: (x in {a, b}) == (x == a or x in {b}) = L.member_insert
            xba: (x in {b, a}) == (x == b or x in {a}) = L.member_insert
            pw: (x in {a, b}) == (x in {b, a}) = by(auto, xa, xb, xab, xba)
        pair: {a, b} == {b, a} = L.set_equal_iff
        i2: IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(b, a) = L.if_not_P
        r2: (open_real_segment(a, b) == diff(closed_real_segment(a, b), {a, b}) == diff(real_closed_interval(b, a), {b, a})
             == real_open_interval(b, a) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a))) = by(L.open_real_segment_def, (c3, pair), L.real_open_closed_interval, i2)


@theorem(theory="realseries")
def closed_real_segment_interval(a: real, b: real):
    show(closed_real_segment(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)))
    if a <= b:
        c1: closed_real_segment(a, b) == real_closed_interval(a, b) = L.closed_real_segment_ordered
        i1: IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(a, b) = L.if_P
        r1: closed_real_segment(a, b) == real_closed_interval(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) = by(c1, i1)
    else:
        ba: b <= a = linarith
        c2: closed_real_segment(b, a) == real_closed_interval(b, a) = L.closed_real_segment_ordered
        i2: IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(b, a) = L.if_not_P
        r2: closed_real_segment(a, b) == closed_real_segment(b, a) == real_closed_interval(b, a) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) = by(L.closed_real_segment_sym(p=a, q=b), c2, i2)


# Intervals and segments. In a proof below `sg` (`og`) is the interval form of the segment.


@theorem(theory="realseries")
def is_real_interval_contains_segment(s: Set[real]):
    show(is_realinterval(s) == all(all(implies(a in s, implies(b in s, closed_real_segment(a, b) <= s)) for b in real) for a in real))
    if is_realinterval(s):
        hs: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = L.is_realinterval_def
        for a in real:
            for b in real:
                if a in s:
                    if b in s:
                        if a <= b:
                            for x in real_closed_interval(a, b):
                                xb: a <= x and x <= b = L.in_real_closed_interval
                                x0: a <= x = L.conjD1(xb)
                                x1: x <= b = L.conjD2(xb)
                                xs: x in s = hs
                            sub: real_closed_interval(a, b) <= s = L.subsetI
                            sg: closed_real_segment(a, b) == real_closed_interval(a, b) = L.closed_real_segment_ordered
                            fin: closed_real_segment(a, b) <= s = by(sg, sub)
                        else:
                            for x in real_closed_interval(b, a):
                                xb: b <= x and x <= a = L.in_real_closed_interval
                                x0: b <= x = L.conjD1(xb)
                                x1: x <= a = L.conjD2(xb)
                                xs: x in s = hs
                            sub: real_closed_interval(b, a) <= s = L.subsetI
                            sg: closed_real_segment(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(b, a) = by(L.closed_real_segment_interval, L.if_not_P)
                            fin: closed_real_segment(a, b) <= s = by(sg, sub)
    if all(all(implies(a in s, implies(b in s, closed_real_segment(a, b) <= s)) for b in real) for a in real):
        for a in real:
            for b in real:
                for c in real:
                    if a in s:
                        if b in s:
                            if a <= c:
                                if c <= b:
                                    ab: a <= b = linarith
                                    sg: closed_real_segment(a, b) == real_closed_interval(a, b) = L.closed_real_segment_ordered
                                    cb: a <= c and c <= b = auto
                                    c0: c in real_closed_interval(a, b) = L.in_real_closed_interval
                                    c1: c in closed_real_segment(a, b) = by(sg, c0)
                                    sub: closed_real_segment(a, b) <= s = auto
                                    cs: c in s = L.subsetE(sub, c1)
        back: is_realinterval(s) = L.is_realinterval_def
    return L.iffI


@theorem(theory="realseries")
def is_realinterval_contains_segment_imp(s: Set[real]):
    given(h=is_realinterval(s))
    show(all(all((closed_real_segment(a, b) <= s) == (a in s and b in s) for b in real) for a in real))
    e: all(all((closed_real_segment(a, b) <= s) == (a in s and b in s) for b in real) for a in real) = by(L.is_realinterval_contains_segment_eq, h)


@theorem(theory="realseries")
def is_closed_real_segment(a: real, b: real, x: real):
    show((x in closed_real_segment(a, b)) == ((a <= x and x <= b) or (b <= x and x <= a)))
    if a <= b:
        sg: closed_real_segment(a, b) == real_closed_interval(a, b) = L.closed_real_segment_ordered
        i: (x in closed_real_segment(a, b)) == (x in real_closed_interval(a, b)) == (a <= x and x <= b) = by(sg, L.in_real_closed_interval)
        if b <= x and x <= a:
            o: a <= x and x <= b = by(arith)
        r: (x in closed_real_segment(a, b)) == ((a <= x and x <= b) or (b <= x and x <= a)) = by(auto, i, o)
    else:
        sg: closed_real_segment(a, b) == IF(a <= b, real_closed_interval(a, b), real_closed_interval(b, a)) == real_closed_interval(b, a) = by(L.closed_real_segment_interval, L.if_not_P)
        i: (x in closed_real_segment(a, b)) == (x in real_closed_interval(b, a)) == (b <= x and x <= a) = by(sg, L.in_real_closed_interval)
        if a <= x and x <= b:
            o: b <= x and x <= a = by(arith)
        r: (x in closed_real_segment(a, b)) == ((a <= x and x <= b) or (b <= x and x <= a)) = by(auto, i, o)


@theorem(theory="realseries")
def open_real_interval_subset_real_segment(a: real, b: real):
    show(real_open_interval(a, b) <= open_real_segment(a, b))
    for x in real_open_interval(a, b):
        xb: a < x and x < b = L.in_real_open_interval
        ab: a <= b = by(linarith, xb)
        og: open_real_segment(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(a, b) = by(L.open_real_segment_interval, L.if_P)
        xo: x in open_real_segment(a, b) = by(og, x in real_open_interval(a, b))
    return L.subsetI


@theorem(theory="realseries")
def is_realinterval_open_segment(a: real, b: real):
    show(is_realinterval(open_real_segment(a, b)))
    if a <= b:
        i1: is_realinterval(real_open_interval(a, b)) = L.is_realinterval_open_interval
        og: open_real_segment(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(a, b) = by(L.open_real_segment_interval, L.if_P)
        return by(og, i1)
    else:
        i2: is_realinterval(real_open_interval(b, a)) = L.is_realinterval_open_interval
        og: open_real_segment(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(b, a) = by(L.open_real_segment_interval, L.if_not_P)
        return by(og, i2)


@theorem(theory="realseries")
def is_open_real_segment(a: real, b: real, x: real):
    show((x in open_real_segment(a, b)) == ((a < x and x < b) or (b < x and x < a)))
    if a <= b:
        og: open_real_segment(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(a, b) = by(L.open_real_segment_interval, L.if_P)
        i: (x in open_real_segment(a, b)) == (x in real_open_interval(a, b)) == (a < x and x < b) = by(og, L.in_real_open_interval)
        if b < x and x < a:
            o: a < x and x < b = by(arith)
        r: (x in open_real_segment(a, b)) == ((a < x and x < b) or (b < x and x < a)) = by(auto, i, o)
    else:
        og: open_real_segment(a, b) == IF(a <= b, real_open_interval(a, b), real_open_interval(b, a)) == real_open_interval(b, a) = by(L.open_real_segment_interval, L.if_not_P)
        i: (x in open_real_segment(a, b)) == (x in real_open_interval(b, a)) == (b < x and x < a) = by(og, L.in_real_open_interval)
        if a < x and x < b:
            o: b < x and x < a = by(arith)
        r: (x in open_real_segment(a, b)) == ((a < x and x < b) or (b < x and x < a)) = by(auto, i, o)


# The mean value bound: a function whose derivative is bounded by ``B`` on an interval is
# ``B``-Lipschitz there.

NEW += [
    ("has_real_derivative_series", {"name": "real_differentiable_bound_ordered", "ty": "thm",
                                    "vars": {"B": "real", "f": "real ⇒ real", "f1": "real ⇒ real", "s": "real set", "u": "real", "v": "real"},
                                    "prop": "is_realinterval s ⟶ (∀x. x ∈ s ⟶ has_real_derivative f (f1 x) (within (atreal x) s) ∧ abs (f1 x) ≤ B) ⟶ u ∈ s ⟶ v ∈ s ⟶ u ≤ v ⟶ abs (f v - f u) ≤ B * (v - u)"}),
]


@theorem(theory="realseries")
def real_differentiable_bound_ordered(B: real, f: Fn[real, real], f1: Fn[real, real], s: Set[real], u: real, v: real):
    given(hs=is_realinterval(s),
          h=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s)) and abs(f1(x)) <= B) for x in real),
          us=u in s, vs=v in s, uv=u <= v)
    show(abs(f(v) - f(u)) <= B * (v - u))
    hs1: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def, hs)
    for y in real_closed_interval(u, v):
        yb: u <= y and y <= v = L.in_real_closed_interval
        y1: u <= y = L.conjD1(yb)
        y2: y <= v = L.conjD2(yb)
        sub0: y in s = hs1
    sub: real_closed_interval(u, v) <= s = L.subsetI
    for t in real:
        if t in real_closed_interval(u, v):
            ts: t in s = L.subsetE(sub)
            both: has_real_derivative(f, f1(t), within(atreal(t), s)) and abs(f1(t)) <= B = h
            dt = L.conjD1(both)
            dc: has_real_derivative(f, f1(t), within(atreal(t), real_closed_interval(u, v))) = L.has_real_derivative_within_subset(dt, sub)
    ex: any(x in real_closed_interval(u, v) and f(v) - f(u) == f1(x) * (v - u) for x in real) = L.real_mvt_very_simple
    x = choose(ex)
    xc: x in real_closed_interval(u, v) = auto
    e: f(v) - f(u) == f1(x) * (v - u) = auto
    xs: x in s = L.subsetE(sub, xc)
    bx: has_real_derivative(f, f1(x), within(atreal(x), s)) and abs(f1(x)) <= B = h
    b: abs(f1(x)) <= B = L.conjD2(bx)
    n: 0 <= v - u = by(linarith, uv)
    a: abs(v - u) == v - u = by(arith, n)
    m: abs(f1(x) * (v - u)) == abs(f1(x)) * abs(v - u) = L.real_abs_mul
    le: (v - u) * abs(f1(x)) <= (v - u) * B = L.real_le_lmul(n, b)
    r: (abs(f(v) - f(u)) == abs(f1(x) * (v - u)) == abs(f1(x)) * abs(v - u) == abs(f1(x)) * (v - u) == (v - u) * abs(f1(x)) <= (v - u) * B == B * (v - u)) = by(e, m, a, L.real_mult_comm, le, L.real_mult_comm)
    return r


@theorem(theory="realseries")
def real_differentiable_bound(B: real, f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s),
          h=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s)) and abs(f1(x)) <= B) for x in real))
    show(all(all(implies(x in s, implies(y in s, abs(f(x) - f(y)) <= B * abs(x - y))) for y in real) for x in real))
    for x in real:
        for y in real:
            if x in s:
                if y in s:
                    if x <= y:
                        b: abs(f(y) - f(x)) <= B * (y - x) = L.real_differentiable_bound_ordered
                        a: abs(x - y) == y - x = arith
                        c: B * abs(x - y) == B * (y - x) == B * (y - x) = by(a, L.eq_refl)
                        r: abs(f(x) - f(y)) <= B * abs(x - y) = by(arith, b, c)
                    else:
                        yx: y <= x = linarith
                        b: abs(f(x) - f(y)) <= B * (x - y) = L.real_differentiable_bound_ordered
                        a: abs(x - y) == x - y = by(arith, yx)
                        c: B * abs(x - y) == B * (x - y) == B * (x - y) = by(a, L.eq_refl)
                        r: abs(f(x) - f(y)) <= B * abs(x - y) = by(arith, b, c)
                    rr: abs(f(x) - f(y)) <= B * abs(x - y) = auto
    return auto


# Limits at plus and minus infinity: along the naturals, and by the substitution 1 / x.


@theorem(theory="realseries")
def reallim_posinfinity_sequentially(f: Fn[real, real], l: real):
    given(h=tendsto_real(f, l, at_posinfinity))
    show(tendsto_real(lambda n: f(of_nat(n)), l, sequentially))
    k: all(implies(0 < e, any(all(implies(x >= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real) = by(L.reallim_at_posinfinity, h)
    for e in real:
        if 0 < e:
            ex: any(all(implies(x >= b, abs(f(x) - l) < e) for x in real) for b in real) = k
            b, hb = choose(ex)
            ev: eventually(lambda n: b <= of_nat(n), sequentially) = L.arch_eventually_le
            for n in nat:
                if b <= of_nat(n):
                    g: of_nat(n) >= b = linarith
                    c: abs(f(of_nat(n)) - l) < e = by(hb, g)
            r: eventually(lambda n: abs(f(of_nat(n)) - l) < e, sequentially) = L.eventually_mono
    return L.tendsto_real_def


@theorem(theory="realseries")
def reallim_zero_posinfinity(f: Fn[real, real], l: real):
    given(h=tendsto_real(lambda x: f(1 / x), l, atreal(0)))
    show(tendsto_real(f, l, at_posinfinity))
    k: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(1 / x) - l) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal, h)
    for e in real:
        if 0 < e:
            ex: any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(1 / x) - l) < e)) for x in real) for d in real) = k
            d, cd = choose(ex)
            d0: 0 < d = L.conjD1(cd)
            hd: all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(1 / x) - l) < e)) for x in real) = L.conjD2(cd)
            p: 0 < 2 / d = by(blast, d0)
            for x in real:
                if x >= 2 / d:
                    xb: x >= 2 / d = auto
                    x0: 0 < x = linarith(p, xb)
                    y0: 0 < 1 / x = by(blast, x0)
                    y1: 1 / x < d = by(blast, x0, d0, xb)
                    a0: 0 < abs(1 / x - 0) = linarith(y0)
                    a1: abs(1 / x - 0) < d = linarith(y0, y1)
                    q: abs(f(1 / (1 / x)) - l) < e = by(hd(1 / x), a0, a1)
                    i: 1 / (1 / x) == x = by(blast, x0)
                    c: abs(f(x) - l) < e = by(i, q)
            r: any(all(implies(x >= b, abs(f(x) - l) < e) for x in real) for b in real) = by(witness=2 / d)
    return L.reallim_at_posinfinity


@theorem(theory="realseries")
def reallim_zero_neginfinity(f: Fn[real, real], l: real):
    given(h=tendsto_real(lambda x: f(1 / x), l, atreal(0)))
    show(tendsto_real(f, l, at_neginfinity))
    k: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(1 / x) - l) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal, h)
    for e in real:
        if 0 < e:
            ex: any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(1 / x) - l) < e)) for x in real) for d in real) = k
            d, cd = choose(ex)
            d0: 0 < d = L.conjD1(cd)
            hd: all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(1 / x) - l) < e)) for x in real) = L.conjD2(cd)
            p: 0 < 2 / d = by(blast, d0)
            for x in real:
                if x <= -(2 / d):
                    xb: x <= -(2 / d) = auto
                    x0: x < 0 = linarith(p, xb)
                    y0: 1 / x < 0 = by(blast, x0)
                    y1: -d < 1 / x = by(blast, x0, d0, xb)
                    a0: 0 < abs(1 / x - 0) = linarith(y0)
                    a1: abs(1 / x - 0) < d = linarith(y0, y1)
                    q: abs(f(1 / (1 / x)) - l) < e = by(hd(1 / x), a0, a1)
                    i: 1 / (1 / x) == x = by(blast, x0)
                    c: abs(f(x) - l) < e = by(i, q)
            r: any(all(implies(x <= b, abs(f(x) - l) < e) for x in real) for b in real) = by(witness=-(2 / d))
    return L.reallim_at_neginfinity
