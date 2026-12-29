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


# Convex functions: the basic closure rules.

from typing import TypeVar  # noqa: E402

a = TypeVar("a")  # the type variable of the stored statements

NEW += [
    ("real_convex_on_empty", {"name": "real_convex_comb_in", "ty": "thm",
                              "vars": {"s": "real set", "u": "real", "v": "real", "x": "real", "y": "real"},
                              "prop": "is_realinterval s ⟶ x ∈ s ⟶ y ∈ s ⟶ 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ u * x + v * y ∈ s"}),
    ("real_convex_comb_in", {"name": "real_convex_onI", "ty": "thm",
                             "vars": {"f": "real ⇒ real", "s": "real set"},
                             "prop": "(∀x. ∀y. ∀u. ∀v. x ∈ s ⟶ y ∈ s ⟶ 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ f (u * x + v * y) ≤ u * f x + v * f y) ⟶ real_convex_on f s"}),
    ("real_convex_onI", {"name": "real_convex_onD", "ty": "thm",
                         "vars": {"f": "real ⇒ real", "s": "real set", "u": "real", "v": "real", "x": "real", "y": "real"},
                         "prop": "real_convex_on f s ⟶ x ∈ s ⟶ y ∈ s ⟶ 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ f (u * x + v * y) ≤ u * f x + v * f y"}),
]


@theorem(theory="realseries")
def real_convex_comb_in(s: Set[real], u: real, v: real, x: real, y: real):
    given(hs=is_realinterval(s), xs=x in s, ys=y in s, u0=0 <= u, v0=0 <= v, uv=u + v == 1)
    show(u * x + v * y in s)
    hs1: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def, hs)
    for a in real:
        for b in real:
            for p in real:
                for q in real:
                    if a in s:
                        if b in s:
                            if a <= b:
                                if 0 <= p:
                                    if 0 <= q:
                                        if p + q == 1:
                                            d: 0 <= b - a = by(linarith, a <= b)
                                            m1: (b - a) * 0 <= (b - a) * q = L.real_le_lmul(d, 0 <= q)
                                            m2: (b - a) * 0 <= (b - a) * p = L.real_le_lmul(d, 0 <= p)
                                            z: (b - a) * 0 == 0 = ring
                                            e0: p * a + q * b == (p + q) * a + q * (b - a) = ring
                                            e1: (p + q) * a == 1 * a == a = by(p + q == 1, ring)
                                            e2: q * (b - a) == (b - a) * q = ring
                                            lo: a <= p * a + q * b = linarith(m1, z, e0, e1, e2)
                                            f0: p * a + q * b == (p + q) * b - p * (b - a) = ring
                                            f1: (p + q) * b == 1 * b == b = by(p + q == 1, ring)
                                            f2: p * (b - a) == (b - a) * p = ring
                                            hi: p * a + q * b <= b = linarith(m2, z, f0, f1, f2)
                                            r: p * a + q * b in s = hs1
    ord: all(all(all(all(implies(a in s, implies(b in s, implies(a <= b, implies(0 <= p, implies(0 <= q, implies(p + q == 1, p * a + q * b in s)))))) for q in real) for p in real) for b in real) for a in real) = by(auto)
    if x <= y:
        r1: u * x + v * y in s = ord
    else:
        yx: y <= x = linarith
        vu: v + u == 1 = linarith(uv)
        r2: v * y + u * x in s = ord
        c: v * y + u * x == u * x + v * y = ring
        r3: u * x + v * y in s = by(c, r2)


@theorem(theory="realseries")
def real_convex_onI(f: Fn[real, real], s: Set[real]):
    given(h=all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real))
    show(real_convex_on(f, s))
    return by(L.real_convex_on_def, h)


@theorem(theory="realseries")
def real_convex_onD(f: Fn[real, real], s: Set[real], u: real, v: real, x: real, y: real):
    given(hf=real_convex_on(f, s), xs=x in s, ys=y in s, u0=0 <= u, v0=0 <= v, uv=u + v == 1)
    show(f(u * x + v * y) <= u * f(x) + v * f(y))
    h: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_convex_on_def, hf)
    return by(h, xs, ys, u0, v0, uv)


@theorem(theory="realseries")
def real_convex_on_eq(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), h=all(implies(x in s, f(x) == g(x)) for x in real), hf=real_convex_on(f, s))
    show(real_convex_on(g, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        c: u * x + v * y in s = L.real_convex_comb_in(hs, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                        le: f(u * x + v * y) <= u * f(x) + v * f(y) = L.real_convex_onD(hf, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                        e1: f(x) == g(x) = h
                                        e2: f(y) == g(y) = h
                                        e3: f(u * x + v * y) == g(u * x + v * y) = h(u * x + v * y)
                                        r: g(u * x + v * y) <= u * g(x) + v * g(y) = by(le, e1, e2, e3)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_on_sing(f: Fn[real, real], a: real):
    show(real_convex_on(f, {a}))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in {a}:
                        if y in {a}:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xa: x == a = by(blast, x in {a})
                                        ya: y == a = by(blast, y in {a})
                                        d0: (u + v) * a == 1 * a = by(u + v == 1)
                                        d1: u * a + v * a == (u + v) * a = ring
                                        d2: 1 * a == a = ring
                                        e1: u * a + v * a == a = linarith(d0, d1, d2)
                                        g0: (u + v) * f(a) == 1 * f(a) = by(u + v == 1)
                                        g1: u * f(a) + v * f(a) == (u + v) * f(a) = ring
                                        g2: 1 * f(a) == f(a) = ring
                                        e2: u * f(a) + v * f(a) == f(a) = linarith(g0, g1, g2)
                                        e3: f(u * a + v * a) == f(a) = by(e1)
                                        le: f(u * a + v * a) <= u * f(a) + v * f(a) = linarith(e2, e3)
                                        r: f(u * x + v * y) <= u * f(x) + v * f(y) = by(le, xa, ya)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_on_subset(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(hf=real_convex_on(f, t), st=s <= t)
    show(real_convex_on(f, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xt: x in t = L.subsetE(st)
                                        yt: y in t = L.subsetE(st)
                                        r: f(u * x + v * y) <= u * f(x) + v * f(y) = L.real_convex_onD(hf, xt, yt, 0 <= u, 0 <= v, u + v == 1)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_on_const(c: real, s: Set[real]):
    show(real_convex_on(lambda x: c, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        g0: (u + v) * c == 1 * c = by(u + v == 1)
                                        g1: u * c + v * c == (u + v) * c = ring
                                        g2: 1 * c == c = ring
                                        r: c <= u * c + v * c = linarith(g0, g1, g2)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_add(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_convex_on(f, s), hg=real_convex_on(g, s))
    show(real_convex_on(lambda x: f(x) + g(x), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        a: f(u * x + v * y) <= u * f(x) + v * f(y) = L.real_convex_onD(hf, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                        b: g(u * x + v * y) <= u * g(x) + v * g(y) = L.real_convex_onD(hg, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                        e: u * (f(x) + g(x)) + v * (f(y) + g(y)) == (u * f(x) + v * f(y)) + (u * g(x) + v * g(y)) = ring
                                        r: f(u * x + v * y) + g(u * x + v * y) <= u * (f(x) + g(x)) + v * (f(y) + g(y)) = linarith(a, b, e)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_on_sum(f: Fn[a, real, real], s: Set[a], t: Set[real]):
    given(hs=finite(s), h=all(implies(i in s, real_convex_on(f(i), t)) for i in a))
    show(real_convex_on(lambda x: sum(s, lambda i: f(i, x)), t))
    base_fn: (lambda x: sum(Set[a](), lambda i: f(i, x))) == (lambda x: real(0)) = by(L.sum_empty)
    c0: real_convex_on(lambda x: real(0), t) = L.real_convex_on_const
    b0: real_convex_on(lambda x: sum(Set[a](), lambda i: f(i, x)), t) = by(base_fn, c0)
    for y in a:
        for r in type(s):
            if implies(all(implies(i in r, real_convex_on(f(i), t)) for i in a), real_convex_on(lambda x: sum(r, lambda i: f(i, x)), t)):
                if ~(y in r):
                    if finite(r):
                        if all(implies(i in insert(y, r), real_convex_on(f(i), t)) for i in a):
                            for i in a:
                                if i in r:
                                    iin: i in insert(y, r) = auto
                                    ci: real_convex_on(f(i), t) = auto
                            ih: real_convex_on(lambda x: sum(r, lambda i: f(i, x)), t) = auto
                            yin: y in insert(y, r) = auto
                            cy: real_convex_on(f(y), t) = auto
                            add: real_convex_on(lambda x: f(y, x) + sum(r, lambda i: f(i, x)), t) = L.real_convex_add(cy, ih)
                            for x in real:
                                pt: sum(insert(y, r), lambda i: f(i, x)) == f(y, x) + sum(r, lambda i: f(i, x)) = by(L.sum_insert, L.if_not_P)
                            fn: (lambda x: sum(insert(y, r), lambda i: f(i, x))) == (lambda x: f(y, x) + sum(r, lambda i: f(i, x))) = L.extension
                            g2: real_convex_on(lambda x: sum(insert(y, r), lambda i: f(i, x)), t) = by(fn, add)
    back: implies(all(implies(i in s, real_convex_on(f(i), t)) for i in a), real_convex_on(lambda x: sum(s, lambda i: f(i, x)), t)) = induct(L.finite_induct_strong, s)
    return auto


@theorem(theory="realseries")
def real_convex_compose(f: Fn[real, real], g: Fn[real, real], s: Set[real], t: Set[real]):
    given(hf=real_convex_on(f, s), hg=real_convex_on(g, t), hs=is_realinterval(s), ht=is_realinterval(t),
          im=image(f, s) <= t,
          mono=all(all(implies(x in t, implies(y in t, implies(x <= y, g(x) <= g(y)))) for y in real) for x in real))
    show(real_convex_on(comp_fun(g, f), s))
    for p in real:
        if p in s:
            ri: f(p) == f(p) and p in s = auto
            ex: any(f(p) == f(q) and q in s for q in real) = by(witness=p)
            m: f(p) in image(f, s) = by(L.in_image, ex)
            mt: f(p) in t = L.subsetE(im)
    into: all(implies(p in s, f(p) in t) for p in real) = auto
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        c: u * x + v * y in s = L.real_convex_comb_in(hs, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                        fx: f(x) in t = into
                                        fy: f(y) in t = into
                                        fc: f(u * x + v * y) in t = into(u * x + v * y)
                                        d: u * f(x) + v * f(y) in t = L.real_convex_comb_in(ht, fx, fy, 0 <= u, 0 <= v, u + v == 1)
                                        le: f(u * x + v * y) <= u * f(x) + v * f(y) = L.real_convex_onD(hf, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                        m: g(f(u * x + v * y)) <= g(u * f(x) + v * f(y)) = mono(f(u * x + v * y), u * f(x) + v * f(y))
                                        n: g(u * f(x) + v * f(y)) <= u * g(f(x)) + v * g(f(y)) = L.real_convex_onD(hg, fx, fy, 0 <= u, 0 <= v, u + v == 1)
                                        r: g(f(u * x + v * y)) <= u * g(f(x)) + v * g(f(y)) = linarith(m, n)
    k: real_convex_on(lambda x: g(f(x)), s) = L.real_convex_onI
    e: comp_fun(g, f) == (lambda x: g(f(x))) = L.comp_fun_def
    return by(e, k)


@theorem(theory="realseries")
def real_convex_lower(f: Fn[real, real], s: Set[real], u: real, v: real, x: real, y: real):
    given(hf=real_convex_on(f, s), xs=x in s, ys=y in s, u0=0 <= u, v0=0 <= v, uv=u + v == 1)
    show(f(u * x + v * y) <= max(f(x), f(y)))
    le: f(u * x + v * y) <= u * f(x) + v * f(y) = L.real_convex_onD(hf, xs, ys, u0, v0, uv)
    a: f(x) <= max(f(x), f(y)) = arith
    b: f(y) <= max(f(x), f(y)) = arith
    m1: u * f(x) <= u * max(f(x), f(y)) = L.real_le_lmul(u0, a)
    m2: v * f(y) <= v * max(f(x), f(y)) = L.real_le_lmul(v0, b)
    g0: (u + v) * max(f(x), f(y)) == 1 * max(f(x), f(y)) = by(uv)
    g1: u * max(f(x), f(y)) + v * max(f(x), f(y)) == (u + v) * max(f(x), f(y)) = ring
    g2: 1 * max(f(x), f(y)) == max(f(x), f(y)) = ring
    return linarith(le, m1, m2, g0, g1, g2)


@theorem(theory="realseries")
def real_convex_lower_real_segment(f: Fn[real, real], s: Set[real], a: real, b: real, x: real):
    given(hf=real_convex_on(f, s), hab=a in s, hb=b in s, hx=x in closed_real_segment(a, b))
    show(f(x) <= max(f(a), f(b)))
    ex: any(x == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real) = by(L.closed_real_segment_def, L.member_collect, hx)
    u, hu = choose(ex)
    u0: 0 <= u = by(blast, hu)
    u1: u <= 1 = by(blast, hu)
    e: x == (1 - u) * a + u * b = by(blast, hu)
    w0: 0 <= 1 - u = linarith(u1)
    wv: 1 - u + u == 1 = ring
    r: f((1 - u) * a + u * b) <= max(f(a), f(b)) = L.real_convex_lower(hf, hab, hb, w0, u0, wv)
    return by(e, r)


@theorem(theory="realseries")
def real_convex_distance(a: real, s: Set[real]):
    show(real_convex_on(lambda x: abs(a - x), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        g0: (u + v) * a == 1 * a = by(u + v == 1)
                                        g1: 1 * a == a = ring
                                        g2: u * (a - x) + v * (a - y) == (u + v) * a - (u * x + v * y) = ring
                                        e: a - (u * x + v * y) == u * (a - x) + v * (a - y) = linarith(g0, g1, g2)
                                        t: abs(u * (a - x) + v * (a - y)) <= abs(u * (a - x)) + abs(v * (a - y)) = arith
                                        au: abs(u) == u = by(arith, 0 <= u)
                                        av: abs(v) == v = by(arith, 0 <= v)
                                        m1: abs(u * (a - x)) == u * abs(a - x) = by(L.real_abs_mul, au)
                                        m2: abs(v * (a - y)) == v * abs(a - y) = by(L.real_abs_mul, av)
                                        c: abs(a - (u * x + v * y)) == abs(u * (a - x) + v * (a - y)) = by(e)
                                        r: abs(a - (u * x + v * y)) <= u * abs(a - x) + v * abs(a - y) = linarith(c, t, m1, m2)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_local_global_minimum(f: Fn[real, real], s: Set[real], t: Set[real], x: real):
    given(hf=real_convex_on(f, s), xt=x in t, op=real_open(t), ts=t <= s,
          low=all(implies(y in t, f(x) <= f(y)) for y in real))
    show(all(implies(y in s, f(x) <= f(y)) for y in real))
    od: all(implies(p in t, any(0 < e and all(implies(abs(q - p) < e, q in t) for q in real) for e in real)) for p in real) = by(L.real_open_def, op)
    ex: any(0 < e and all(implies(abs(q - x) < e, q in t) for q in real) for e in real) = od
    e, he = choose(ex)
    e0: 0 < e = L.conjD1(he)
    near: all(implies(abs(q - x) < e, q in t) for q in real) = L.conjD2(he)
    xs: x in s = L.subsetE(ts)
    for y in real:
        if y in s:
            d = abs(y - x)
            d0: 0 <= d = L.real_abs_pos
            dp: 0 < d + 1 = linarith(d0)
            q = e / (d + 1)
            q0: 0 < q = by(blast, e0, dp)
            mex: any(0 < l and l < 1 and l < q for l in real) = L.real_down2
            l, hl = choose(mex)
            l0: 0 < l = by(blast, hl)
            l1: l < 1 = by(blast, hl)
            lq: l < q = by(blast, hl)
            qd: q * (d + 1) == e = by(blast, dp)
            m1: (d + 1) * l <= (d + 1) * q = by(L.real_le_lmul, dp, lq)
            m2: (d + 1) * l == l * d + l = ring
            m3: (d + 1) * q == q * (d + 1) = ring
            ld: l * d < e = linarith(m1, m2, m3, qd, l0)
            w0: 0 <= 1 - l = linarith(l1)
            l0w: 0 <= l = linarith(l0)
            wv: 1 - l + l == 1 = ring
            z = (1 - l) * x + l * y
            zx: z - x == l * (y - x) = ring
            al: abs(l) == l = by(arith, l0w)
            a0: abs(z - x) == abs(l * (y - x)) = by(zx)
            am: abs(l * (y - x)) == abs(l) * abs(y - x) = L.real_abs_mul
            az: abs(z - x) == l * d = by(a0, am, al)
            zn: abs(z - x) < e = linarith(az, ld)
            zt: z in t = near
            a1: f(x) <= f(z) = low
            a2: f(z) <= (1 - l) * f(x) + l * f(y) = L.real_convex_onD(hf, xs, y in s, w0, l0w, wv)
            a3: (1 - l) * f(x) + l * f(y) == f(x) + l * (f(y) - f(x)) = ring
            a4: l * 0 <= l * (f(y) - f(x)) = by(linarith, a1, a2, a3)
            r: f(x) <= f(y) = by(blast, a4, l0)
    return auto


# Jensen's inequality, by induction on the finite set, and the arithmetic-geometric mean
# inequality, by Bernoulli's inequality.

NEW += [
    ("real_convex_distance", {"name": "real_bernoulli_power", "ty": "thm", "vars": {"n": "nat", "t": "real"},
                              "prop": "0 ≤ t ⟶ of_nat (n + 1) * t - of_nat n ≤ t ^ (n + 1)"}),
    ("real_bernoulli_power", {"name": "real_agm_step", "ty": "thm", "vars": {"a": "real", "b": "real", "n": "nat", "y": "real"},
                              "prop": "¬(n = 0) ⟶ 0 ≤ a ⟶ 0 ≤ y ⟶ of_nat (n + 1) * b = of_nat n * a + y ⟶ y * a ^ n ≤ b ^ (n + 1)"}),
]


@theorem(theory="realseries")
def real_bernoulli_power(n: nat, t: real):
    given(t0=0 <= t)
    show(real(n + 1) * t - real(n) <= power(t, n + 1))
    match n:
        case 0:
            ea: power(t, nat(0) + 1) == power(t, nat(0)) * power(t, 1) = L.real_pow_add
            eb: power(t, nat(0)) == 1 = auto
            ec: power(t, 1) == t = L.real_pow_1
            ed: power(t, nat(0)) * power(t, 1) == 1 * t = by(eb, ec)
            ee: 1 * t == t = ring
            e: power(t, nat(0) + 1) == t = by(ea, ed, ee)
            c1: real(nat(0) + 1) == 1 = auto
            c0: real(nat(0)) == 0 = by(L.real_zero_def)
            d: real(nat(0) + 1) * t == 1 * t = by(c1)
            d1: 1 * t == t = ring
            r: real(nat(0) + 1) * t - real(nat(0)) <= power(t, nat(0) + 1) = linarith(d, d1, e, c0)
        case Suc(m):
            ih: real(m + 1) * t - real(m) <= power(t, m + 1) = real_bernoulli_power(m, t)
            mul: t * (real(m + 1) * t - real(m)) <= t * power(t, m + 1) = L.real_le_lmul(t0, ih)
            sm: Suc(m) == m + 1 = auto
            pa: power(t, m + 1 + 1) == power(t, m + 1) * power(t, 1) = L.real_pow_add
            p1: power(t, 1) == t = L.real_pow_1
            p2: power(t, m + 1) * power(t, 1) == power(t, m + 1) * t = by(p1)
            p3: power(t, m + 1) * t == t * power(t, m + 1) = ring
            p0: power(t, m + 1 + 1) == t * power(t, m + 1) = by(pa, p2, p3)
            p: power(t, Suc(m) + 1) == t * power(t, m + 1) = by(sm, p0)
            k1 = L.real_of_nat_add(m, 1)
            c1: real(m + 1) == real(m) + 1 = by(L.real_one_def, k1)
            c2: real(Suc(m)) == real(m) + 1 = by(sm, c1)
            k2 = L.real_of_nat_add(Suc(m), 1)
            c3: real(Suc(m) + 1) == real(Suc(m)) + 1 = by(L.real_one_def, k2)
            zm: nat(0) <= m + 1 = auto
            m00: real(nat(0)) <= real(m + 1) = by(L.real_of_nat_le, zm)
            z0: 0 == real(nat(0)) = L.real_zero_def
            m0: 0 <= real(m + 1) = linarith(m00, z0)
            sq: 0 <= (t - 1) * (t - 1) = L.real_le_square
            prod: (t - 1) * (t - 1) * 0 <= (t - 1) * (t - 1) * real(m + 1) = L.real_le_lmul(sq, m0)
            z: (t - 1) * (t - 1) * 0 == 0 = ring
            am: (t - 1) * (t - 1) * real(m + 1) == (t - 1) * (t - 1) * (real(m) + 1) = by(c1)
            d1: real(Suc(m) + 1) == real(m) + 1 + 1 = linarith(c3, c2)
            d2: real(Suc(m) + 1) * t == (real(m) + 1 + 1) * t = by(d1)
            d3: t * (real(m + 1) * t - real(m)) == t * ((real(m) + 1) * t - real(m)) = by(c1)
            id: t * ((real(m) + 1) * t - real(m)) - ((real(m) + 1 + 1) * t - (real(m) + 1)) == (t - 1) * (t - 1) * (real(m) + 1) = ring
            r: real(Suc(m) + 1) * t - real(Suc(m)) <= power(t, Suc(m) + 1) = linarith(mul, p, prod, z, am, d2, d3, id, c2)


@theorem(theory="realseries")
def real_agm_step(a: real, b: real, n: nat, y: real):
    given(hn=~(n == 0), a0=0 <= a, y0=0 <= y, e=real(n + 1) * b == real(n) * a + y)
    show(y * power(a, n) <= power(b, n + 1))
    zn: nat(0) <= n = auto
    n00: real(nat(0)) <= real(n) = by(L.real_of_nat_le, zn)
    z0: 0 == real(nat(0)) = L.real_zero_def
    n0: 0 <= real(n) = linarith(n00, z0)
    k1 = L.real_of_nat_add(n, 1)
    c: real(n + 1) == real(n) + 1 = by(L.real_one_def, k1)
    m1: 0 <= real(n) * a = L.real_le_mul(n0, a0)
    nb: 0 <= real(n + 1) * b = linarith(m1, y0, e)
    pos: 0 < real(n + 1) = linarith(n0, c)
    if ~(0 <= b):
        bn: b < 0 = linarith
        nn: real(n + 1) * b < 0 = by(blast, pos, bn)
        _: False = linarith(nn, nb)
    b0: 0 <= b = auto
    if a == 0:
        pz: power(a, n) == 0 = by(L.real_pow_eq_0, a == 0, hn)
        z1: y * power(a, n) == y * 0 = by(pz)
        z: y * power(a, n) == 0 = linarith(z1)
        bp: 0 <= power(b, n + 1) = L.real_pow_le(b0)
        r: y * power(a, n) <= power(b, n + 1) = linarith(z, bp)
    else:
        ap: 0 < a = by(arith, a0, ~(a == 0))
        q = b / a
        q0: 0 <= q = by(blast, b0, ap)
        qa: q * a == b = by(blast, ap)
        bern: real(n + 1) * q - real(n) <= power(q, n + 1) = L.real_bernoulli_power
        an: 0 <= power(a, n + 1) = L.real_pow_le(a0)
        mul: power(a, n + 1) * (real(n + 1) * q - real(n)) <= power(a, n + 1) * power(q, n + 1) = L.real_le_lmul(an, bern)
        pm: power(a, n + 1) * power(q, n + 1) == power(q * a, n + 1) = by(L.real_pow_mul, ring)
        pa: power(a, n + 1) == power(a, n) * power(a, 1) = L.real_pow_add
        p1: power(a, 1) == a = L.real_pow_1
        p2: power(a, n) * power(a, 1) == power(a, n) * a = by(p1)
        ps: power(a, n + 1) == power(a, n) * a = by(pa, p2)
        l0: power(a, n + 1) * (real(n + 1) * q - real(n)) == (power(a, n) * a) * (real(n + 1) * q - real(n)) = by(ps)
        l1: (power(a, n) * a) * (real(n + 1) * q - real(n)) == power(a, n) * (real(n + 1) * (q * a) - real(n) * a) = ring
        l2a: real(n + 1) * (q * a) == real(n + 1) * b = by(qa)
        l2: real(n + 1) * (q * a) - real(n) * a == y = linarith(l2a, e)
        l3a: power(a, n) * (real(n + 1) * (q * a) - real(n) * a) == power(a, n) * y = by(l2)
        l3b: power(a, n) * y == y * power(a, n) = ring
        rq: power(q * a, n + 1) == power(b, n + 1) = by(qa)
        r: y * power(a, n) <= power(b, n + 1) = linarith(mul, pm, l0, l1, l3a, l3b, rq)


@theorem(theory="realseries")
def real_convex_on_imp_jensen(f: Fn[real, real], s: Set[real], k: Set[a], u: Fn[a, real], x: Fn[a, real]):
    given(hf=real_convex_on(f, s), hs=is_realinterval(s), hk=finite(k),
          h=all(implies(i in k, 0 <= u(i) and x(i) in s) for i in a), hu=sum(k, u) == 1)
    show(f(sum(k, lambda i: u(i) * x(i))) <= sum(k, lambda i: u(i) * f(x(i))))
    for w in Fn[a, real]:
        if all(implies(i in Set[a](), 0 <= w(i) and x(i) in s) for i in a):
            if sum(Set[a](), w) == 1:
                z: sum(Set[a](), w) == 0 = L.sum_empty
                _: False = linarith(z, sum(Set[a](), w) == 1)
                res: sum(Set[a](), lambda i: w(i) * x(i)) in s and f(sum(Set[a](), lambda i: w(i) * x(i))) <= sum(Set[a](), lambda i: w(i) * f(x(i))) = auto
    b0: all(implies(all(implies(i in Set[a](), 0 <= w(i) and x(i) in s) for i in a), implies(sum(Set[a](), w) == 1, sum(Set[a](), lambda i: w(i) * x(i)) in s and f(sum(Set[a](), lambda i: w(i) * x(i))) <= sum(Set[a](), lambda i: w(i) * f(x(i))))) for w in Fn[a, real]) = auto
    for y in a:
        for r in type(k):
            if all(implies(all(implies(i in r, 0 <= w(i) and x(i) in s) for i in a), implies(sum(r, w) == 1, sum(r, lambda i: w(i) * x(i)) in s and f(sum(r, lambda i: w(i) * x(i))) <= sum(r, lambda i: w(i) * f(x(i))))) for w in Fn[a, real]):
                if ~(y in r):
                    if finite(r):
                        ih: all(implies(all(implies(i in r, 0 <= w(i) and x(i) in s) for i in a), implies(sum(r, w) == 1, sum(r, lambda i: w(i) * x(i)) in s and f(sum(r, lambda i: w(i) * x(i))) <= sum(r, lambda i: w(i) * f(x(i))))) for w in Fn[a, real]) = auto
                        for w in Fn[a, real]:
                            if all(implies(i in insert(y, r), 0 <= w(i) and x(i) in s) for i in a):
                                if sum(insert(y, r), w) == 1:
                                    hw: all(implies(i in insert(y, r), 0 <= w(i) and x(i) in s) for i in a) = auto
                                    yin: y in insert(y, r) = auto
                                    wy: 0 <= w(y) and x(y) in s = hw
                                    w0: 0 <= w(y) = L.conjD1(wy)
                                    xy: x(y) in s = L.conjD2(wy)
                                    for i in a:
                                        if i in r:
                                            iin: i in insert(y, r) = auto
                                            wi: 0 <= w(i) and x(i) in s = hw
                                            wi0: 0 <= w(i) = L.conjD1(wi)
                                    wr: all(implies(i in r, 0 <= w(i)) for i in a) = auto
                                    for i in a:
                                        if i in r:
                                            iin2: i in insert(y, r) = auto
                                            wi2: 0 <= w(i) and x(i) in s = hw
                                            wis: x(i) in s = L.conjD2(wi2)
                                    wxs: all(implies(i in r, x(i) in s) for i in a) = auto
                                    sp: 0 <= sum(r, w) = L.sum_pos_le
                                    s1: sum(insert(y, r), w) == w(y) + sum(r, w) = by(L.sum_insert, L.if_not_P)
                                    s2: sum(insert(y, r), lambda i: w(i) * x(i)) == w(y) * x(y) + sum(r, lambda i: w(i) * x(i)) = by(L.sum_insert, L.if_not_P)
                                    s3: sum(insert(y, r), lambda i: w(i) * f(x(i))) == w(y) * f(x(y)) + sum(r, lambda i: w(i) * f(x(i))) = by(L.sum_insert, L.if_not_P)
                                    total: w(y) + sum(r, w) == 1 = linarith(s1, sum(insert(y, r), w) == 1)
                                    if w(y) == 1:
                                        rz: sum(r, w) == 0 = linarith(total, w(y) == 1)
                                        fr: finite(r) = auto
                                        allz: all(implies(i in r, w(i) == 0) for i in a) = L.sum_pos_eq_0(fr, wr, rz)
                                        for i in a:
                                            if i in r:
                                                wz: w(i) == 0 = allz
                                                t1a: w(i) * x(i) == 0 * x(i) = by(wz)
                                                t1b: 0 * x(i) == 0 = ring
                                                t1: w(i) * x(i) == 0 = linarith(t1a, t1b)
                                        for i in a:
                                            if i in r:
                                                wz: w(i) == 0 = allz
                                                t2a: w(i) * f(x(i)) == 0 * f(x(i)) = by(wz)
                                                t2b: 0 * f(x(i)) == 0 = ring
                                                t2: w(i) * f(x(i)) == 0 = linarith(t2a, t2b)
                                        z1: sum(r, lambda i: w(i) * x(i)) == 0 = L.sum_eq_0
                                        z2: sum(r, lambda i: w(i) * f(x(i))) == 0 = L.sum_eq_0
                                        o1a: w(y) * x(y) == 1 * x(y) = by(w(y) == 1)
                                        o1b: 1 * x(y) == x(y) = ring
                                        one1: w(y) * x(y) == x(y) = linarith(o1a, o1b)
                                        o2a: w(y) * f(x(y)) == 1 * f(x(y)) = by(w(y) == 1)
                                        o2b: 1 * f(x(y)) == f(x(y)) = ring
                                        one2: w(y) * f(x(y)) == f(x(y)) = linarith(o2a, o2b)
                                        v1: sum(insert(y, r), lambda i: w(i) * x(i)) == x(y) = linarith(s2, z1, one1)
                                        v2: sum(insert(y, r), lambda i: w(i) * f(x(i))) == f(x(y)) = linarith(s3, z2, one2)
                                        m: sum(insert(y, r), lambda i: w(i) * x(i)) in s = by(v1, xy)
                                        fe: f(sum(insert(y, r), lambda i: w(i) * x(i))) == f(x(y)) = by(v1)
                                        le: f(sum(insert(y, r), lambda i: w(i) * x(i))) <= sum(insert(y, r), lambda i: w(i) * f(x(i))) = linarith(fe, v2)
                                        res: sum(insert(y, r), lambda i: w(i) * x(i)) in s and f(sum(insert(y, r), lambda i: w(i) * x(i))) <= sum(insert(y, r), lambda i: w(i) * f(x(i))) = by(auto, m, le)
                                    else:
                                        q = 1 - w(y)
                                        q0: 0 < q = linarith(total, sp, ~(w(y) == 1))
                                        qne: ~(q == 0) = by(arith, q0)
                                        c = real_inverse(q)
                                        cq: c * q == 1 = L.real_mul_linv
                                        c0: 0 <= c = by(blast, q0)
                                        v = lambda i: c * w(i)
                                        for i in a:
                                            if i in r:
                                                wi0: 0 <= w(i) = wr
                                                xs: x(i) in s = wxs
                                                vp: 0 <= c * w(i) = L.real_le_mul(c0, wi0)
                                                both: 0 <= v(i) and x(i) in s = by(auto, vp, xs)
                                        hv: all(implies(i in r, 0 <= v(i) and x(i) in s) for i in a) = auto
                                        sv0: sum(r, lambda i: c * w(i)) == c * sum(r, w) = L.sum_lmul
                                        rq: sum(r, w) == q = linarith(total)
                                        sv: sum(r, v) == 1 = by(sv0, rq, cq)
                                        both: sum(r, lambda i: v(i) * x(i)) in s and f(sum(r, lambda i: v(i) * x(i))) <= sum(r, lambda i: v(i) * f(x(i))) = by(ih(v), hv, sv)
                                        z = sum(r, lambda i: v(i) * x(i))
                                        zs: z in s = L.conjD1(both)
                                        zle: f(z) <= sum(r, lambda i: v(i) * f(x(i))) = L.conjD2(both)
                                        for i in a:
                                            if i in r:
                                                t1a: q * (c * w(i) * x(i)) == (c * q) * (w(i) * x(i)) = ring
                                                t1c: (c * q) * (w(i) * x(i)) == 1 * (w(i) * x(i)) = by(cq)
                                                t1d: 1 * (w(i) * x(i)) == w(i) * x(i) = ring
                                                t1b: (c * q) * (w(i) * x(i)) == w(i) * x(i) = linarith(t1c, t1d)
                                                t1: q * (v(i) * x(i)) == w(i) * x(i) = by(auto, t1a, t1b)
                                        for i in a:
                                            if i in r:
                                                t2a: q * (c * w(i) * f(x(i))) == (c * q) * (w(i) * f(x(i))) = ring
                                                t2c: (c * q) * (w(i) * f(x(i))) == 1 * (w(i) * f(x(i))) = by(cq)
                                                t2d: 1 * (w(i) * f(x(i))) == w(i) * f(x(i)) = ring
                                                t2b: (c * q) * (w(i) * f(x(i))) == w(i) * f(x(i)) = linarith(t2c, t2d)
                                                t2: q * (v(i) * f(x(i))) == w(i) * f(x(i)) = by(auto, t2a, t2b)
                                        l1: q * z == sum(r, lambda i: q * (v(i) * x(i))) = by(L.sum_lmul)
                                        l2: sum(r, lambda i: q * (v(i) * x(i))) == sum(r, lambda i: w(i) * x(i)) = L.sum_eq
                                        k1: q * sum(r, lambda i: v(i) * f(x(i))) == sum(r, lambda i: q * (v(i) * f(x(i)))) = by(L.sum_lmul)
                                        k2: sum(r, lambda i: q * (v(i) * f(x(i)))) == sum(r, lambda i: w(i) * f(x(i))) = L.sum_eq
                                        q0le: 0 <= q = linarith(q0)
                                        wq: w(y) + q == 1 = linarith
                                        v1: sum(insert(y, r), lambda i: w(i) * x(i)) == w(y) * x(y) + q * z = linarith(s2, l1, l2)
                                        m0: w(y) * x(y) + q * z in s = L.real_convex_comb_in(hs, xy, zs, w0, q0le, wq)
                                        m: sum(insert(y, r), lambda i: w(i) * x(i)) in s = by(v1, m0)
                                        cv: f(w(y) * x(y) + q * z) <= w(y) * f(x(y)) + q * f(z) = L.real_convex_onD(hf, xy, zs, w0, q0le, wq)
                                        qz: q * f(z) <= q * sum(r, lambda i: v(i) * f(x(i))) = L.real_le_lmul(q0le, zle)
                                        fe: f(sum(insert(y, r), lambda i: w(i) * x(i))) == f(w(y) * x(y) + q * z) = by(v1)
                                        le: f(sum(insert(y, r), lambda i: w(i) * x(i))) <= sum(insert(y, r), lambda i: w(i) * f(x(i))) = linarith(fe, cv, qz, k1, k2, s3)
                                        res: sum(insert(y, r), lambda i: w(i) * x(i)) in s and f(sum(insert(y, r), lambda i: w(i) * x(i))) <= sum(insert(y, r), lambda i: w(i) * f(x(i))) = by(auto, m, le)
    back: all(implies(all(implies(i in k, 0 <= w(i) and x(i) in s) for i in a), implies(sum(k, w) == 1, sum(k, lambda i: w(i) * x(i)) in s and f(sum(k, lambda i: w(i) * x(i))) <= sum(k, lambda i: w(i) * f(x(i))))) for w in Fn[a, real]) = induct(L.finite_induct_strong, k)
    both: sum(k, lambda i: u(i) * x(i)) in s and f(sum(k, lambda i: u(i) * x(i))) <= sum(k, lambda i: u(i) * f(x(i))) = by(back(u), h, hu)
    return L.conjD2(both)


@theorem(theory="realseries")
def agm_sqrt(x: real, y: real):
    given(x0=0 <= x, y0=0 <= y)
    show(sqrt(x * y) <= (x + y) / 2)
    p: 0 <= x * y = L.real_le_mul(x0, y0)
    s: power(sqrt(x * y), 2) == x * y = L.sqrt_pow_2(p)
    sq: 0 <= (x - y) * (x - y) = L.real_le_square
    m = (x + y) / 2
    m0: 0 <= m = linarith(x0, y0)
    e: power(m, 2) - x * y == (x - y) * (x - y) / 4 = ring
    le: power(sqrt(x * y), 2) <= power(m, 2) = linarith(s, e, sq)
    two: ~(nat(2) == 0) = auto
    return L.real_pow_le2_rev(two, m0, le)


@theorem(theory="realseries")
def agm(k: Set[a], n: nat, x: Fn[a, real]):
    given(hk=has_size(k, n), hn=~(n == 0), h=all(implies(i in k, 0 <= x(i)) for i in a))
    show(product(k, x) <= power(sum(k, x) / real(n), n))
    size: finite(k) and card(k) == n = by(L.has_size_def, hk)
    fk: finite(k) = L.conjD1(size)
    ck: card(k) == n = L.conjD2(size)
    if all(implies(i in Set[a](), 0 <= x(i)) for i in a) and ~(Set[a]() == Set[a]()):
        _: False = auto
    b0: implies(all(implies(i in Set[a](), 0 <= x(i)) for i in a) and ~(Set[a]() == Set[a]()), product(Set[a](), x) <= power(sum(Set[a](), x) / real(card(Set[a]())), card(Set[a]()))) = auto
    for y in a:
        for r in type(k):
            if implies(all(implies(i in r, 0 <= x(i)) for i in a) and ~(r == Set[a]()), product(r, x) <= power(sum(r, x) / real(card(r)), card(r))):
                if ~(y in r):
                    if finite(r):
                        if all(implies(i in insert(y, r), 0 <= x(i)) for i in a) and ~(insert(y, r) == Set[a]()):
                            hw: all(implies(i in insert(y, r), 0 <= x(i)) for i in a) = auto
                            yin: y in insert(y, r) = auto
                            y0: 0 <= x(y) = hw
                            pi: product(insert(y, r), x) == x(y) * product(r, x) = by(L.product_insert, L.if_not_P)
                            si: sum(insert(y, r), x) == x(y) + sum(r, x) = by(L.sum_insert, L.if_not_P)
                            ci: card(insert(y, r)) == card(r) + 1 = by(L.card_insert, L.if_not_P, auto)
                            if r == Set[a]():
                                cz0: card(Set[a]()) == 0 = L.card_empty
                                cz: card(r) == 0 = by(r == Set[a](), cz0)
                                pz0: product(Set[a](), x) == 1 = L.product_empty
                                pz: product(r, x) == 1 = by(r == Set[a](), pz0)
                                sz0: sum(Set[a](), x) == 0 = L.sum_empty
                                sz: sum(r, x) == 0 = by(r == Set[a](), sz0)
                                c1: card(insert(y, r)) == 1 = by(ci, cz, auto)
                                c2: real(card(insert(y, r))) == 1 = by(c1, auto)
                                d0: sum(insert(y, r), x) == x(y) = linarith(si, sz)
                                d1: sum(insert(y, r), x) / real(card(insert(y, r))) == x(y) / 1 = by(d0, c2)
                                d2: x(y) / 1 == x(y) = L.real_div_1
                                d: sum(insert(y, r), x) / real(card(insert(y, r))) == x(y) = by(d1, d2)
                                p1: product(insert(y, r), x) == x(y) * 1 = by(pi, pz)
                                p2: x(y) * 1 == x(y) = ring
                                p3: power(x(y), 1) == x(y) = L.real_pow_1
                                p4: power(sum(insert(y, r), x) / real(card(insert(y, r))), card(insert(y, r))) == power(x(y), 1) = by(d, c1)
                                res: product(insert(y, r), x) <= power(sum(insert(y, r), x) / real(card(insert(y, r))), card(insert(y, r))) = linarith(p1, p2, p3, p4)
                            else:
                                for i in a:
                                    if i in r:
                                        iin: i in insert(y, r) = auto
                                        xi: 0 <= x(i) = hw
                                wr: all(implies(i in r, 0 <= x(i)) for i in a) = auto
                                ih: product(r, x) <= power(sum(r, x) / real(card(r)), card(r)) = auto
                                m = card(r)
                                fr: finite(r) = auto
                                rne: ~(r == Set[a]()) = auto
                                m0: ~(m == 0) = by(L.card_eq_0, fr, rne)
                                lt: 0 < m = by(arith, m0)
                                lt2: real(nat(0)) < real(m) = L.real_of_nat_lt
                                z0: 0 == real(nat(0)) = L.real_zero_def
                                rm: 0 < real(m) = linarith(lt2, z0)
                                k1 = L.real_of_nat_add(m, 1)
                                cm: real(m + 1) == real(m) + 1 = by(L.real_one_def, k1)
                                rm1: 0 < real(m + 1) = linarith(rm, cm)
                                A = sum(r, x) / real(m)
                                sp: 0 <= sum(r, x) = L.sum_pos_le
                                A0: 0 <= A = by(blast, sp, rm)
                                mA: real(m) * A == sum(r, x) = by(blast, rm)
                                B = (x(y) + sum(r, x)) / real(m + 1)
                                mB: real(m + 1) * B == x(y) + sum(r, x) = by(blast, rm1)
                                e: real(m + 1) * B == real(m) * A + x(y) = linarith(mA, mB)
                                step: x(y) * power(A, m) <= power(B, m + 1) = L.real_agm_step(m0, A0, y0, e)
                                mono: x(y) * product(r, x) <= x(y) * power(A, m) = L.real_le_lmul(y0, ih)
                                d: sum(insert(y, r), x) / real(card(insert(y, r))) == B = by(si, ci)
                                le: x(y) * product(r, x) <= power(B, m + 1) = linarith(mono, step)
                                res: product(insert(y, r), x) <= power(sum(insert(y, r), x) / real(card(insert(y, r))), card(insert(y, r))) = by(pi, d, ci, le)
    back: implies(all(implies(i in k, 0 <= x(i)) for i in a) and ~(k == Set[a]()), product(k, x) <= power(sum(k, x) / real(card(k)), card(k))) = induct(L.finite_induct_strong, k)
    if k == Set[a]():
        z0: card(Set[a]()) == 0 = L.card_empty
        z: card(k) == 0 = by(k == Set[a](), z0)
        _: False = by(auto, z, ck, hn)
    ne: ~(k == Set[a]()) = auto
    r: product(k, x) <= power(sum(k, x) / real(card(k)), card(k)) = by(back, h, ne)
    return by(ck, r)


# Secant and derivative tests for convexity.

NEW += [
    ("has_real_derivative_increasing_imp", {"name": "is_realinterval_limit_point", "ty": "thm",
                                            "vars": {"d": "real", "s": "real set", "x": "real"},
                                            "prop": "is_realinterval s ⟶ ¬(∃a. s = {a}) ⟶ x ∈ s ⟶ 0 < d ⟶ (∃z. z ∈ s ∧ 0 < abs (z - x) ∧ abs (z - x) < d)"}),
    ("real_convex_on_continuous", {"name": "real_segment_param_in", "ty": "thm",
                                   "vars": {"a": "real", "b": "real", "u": "real"},
                                   "prop": "0 ≤ u ⟶ u ≤ 1 ⟶ (1 - u) * a + u * b ∈ closed_real_segment a b"}),
    ("real_segment_param_in", {"name": "real_segment_paramE", "ty": "thm",
                               "vars": {"a": "real", "b": "real", "x": "real"},
                               "prop": "x ∈ closed_real_segment a b ⟶ (∃u. x = (1 - u) * a + u * b ∧ 0 ≤ u ∧ u ≤ 1)"}),
    ("real_segment_paramE", {"name": "real_div_le_div_cross", "ty": "thm",
                             "vars": {"p": "real", "q": "real", "r": "real", "t": "real"},
                             "prop": "0 < q ⟶ 0 < t ⟶ p / q ≤ r / t ⟷ p * t ≤ r * q"}),
    ("real_convex_on_right_secant", {"name": "real_derivative_within_quotient", "ty": "thm",
                                     "vars": {"e": "real", "f": "real ⇒ real", "f1": "real", "s": "real set", "x": "real"},
                                     "prop": "has_real_derivative f f1 (within (atreal x) s) ⟶ 0 < e ⟶ (∃d. 0 < d ∧ (∀y. y ∈ s ⟶ 0 < abs (y - x) ⟶ abs (y - x) < d ⟶ abs ((f y - f x) / (y - x) - f1) < e))"}),
]


@theorem(theory="realseries")
def real_segment_param_in(a: real, b: real, u: real):
    given(u0=0 <= u, u1=u <= 1)
    show((1 - u) * a + u * b in closed_real_segment(a, b))
    ex: any((1 - u) * a + u * b == (1 - w) * a + w * b and 0 <= w and w <= 1 for w in real) = by(witness=u)
    return by(L.closed_real_segment_def, L.member_collect, ex)


@theorem(theory="realseries")
def real_segment_paramE(a: real, b: real, x: real):
    given(hx=x in closed_real_segment(a, b))
    show(any(x == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real))
    return by(L.closed_real_segment_def, L.member_collect, hx)


@theorem(theory="realseries")
def real_div_le_div_cross(p: real, q: real, r: real, t: real):
    given(q0=0 < q, t0=0 < t)
    show((p / q <= r / t) == (p * t <= r * q))
    a1: (p / q <= r / t) == (p <= r / t * q) = L.real_le_ldiv_eq
    e: r / t * q == r * q / t = auto
    a2: (p <= r * q / t) == (p * t <= r * q) = L.real_le_rdiv_eq
    return by(a1, e, a2)


@theorem(theory="realseries")
def real_convex_on_left_secant_mul(f: Fn[real, real], s: Set[real]):
    show(real_convex_on(f, s) == all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a)))) for x in real) for b in real) for a in real))
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        for a in real:
            for b in real:
                for x in real:
                    if a in s:
                        if b in s:
                            if x in closed_real_segment(a, b):
                                ex: any(x == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real) = L.real_segment_paramE
                                u, hu = choose(ex)
                                e: x == (1 - u) * a + u * b = by(blast, hu)
                                u0: 0 <= u = by(blast, hu)
                                u1: u <= 1 = by(blast, hu)
                                w0: 0 <= 1 - u = linarith(u1)
                                wv: 1 - u + u == 1 = ring
                                le: f((1 - u) * a + u * b) <= (1 - u) * f(a) + u * f(b) = L.real_convex_onD(cvx, a in s, b in s, w0, u0, wv)
                                fe: f(x) == f((1 - u) * a + u * b) = by(e)
                                r0: (1 - u) * f(a) + u * f(b) == f(a) + u * (f(b) - f(a)) = ring
                                le2: f(x) - f(a) <= u * (f(b) - f(a)) = linarith(le, fe, r0)
                                n0: 0 <= abs(b - a) = L.real_abs_pos
                                m: abs(b - a) * (f(x) - f(a)) <= abs(b - a) * (u * (f(b) - f(a))) = L.real_le_lmul(n0, le2)
                                d0: x - a == (1 - u) * a + u * b - a = by(e)
                                d1: (1 - u) * a + u * b - a == u * (b - a) = ring
                                d: x - a == u * (b - a) = by(d0, d1)
                                au: abs(u) == u = by(arith, u0)
                                ab: abs(u * (b - a)) == abs(u) * abs(b - a) = L.real_abs_mul
                                ax: abs(x - a) == u * abs(b - a) = by(d, ab, au)
                                c1: abs(b - a) * (f(x) - f(a)) == (f(x) - f(a)) * abs(b - a) = ring
                                c2: abs(b - a) * (u * (f(b) - f(a))) == (f(b) - f(a)) * (u * abs(b - a)) = ring
                                c3: (f(b) - f(a)) * (u * abs(b - a)) == (f(b) - f(a)) * abs(x - a) = by(ax)
                                r: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = linarith(m, c1, c2, c3)
    if all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a)))) for x in real) for b in real) for a in real):
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            h: all(all(all(implies(a in s, implies(b in s, implies(z in closed_real_segment(a, b), (f(z) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(z - a)))) for z in real) for b in real) for a in real) = auto
                                            v1: v <= 1 = linarith
                                            uv: u == 1 - v = linarith
                                            zin: (1 - v) * x + v * y in closed_real_segment(x, y) = L.real_segment_param_in
                                            z = u * x + v * y
                                            ze: z == (1 - v) * x + v * y = by(uv)
                                            zs: z in closed_real_segment(x, y) = by(ze, zin)
                                            sec: (f(z) - f(x)) * abs(y - x) <= (f(y) - f(x)) * abs(z - x) = h
                                            if y == x:
                                                d00: z == u * x + v * x = by(y == x)
                                                d01: u * x + v * x == (u + v) * x = ring
                                                d0: z == (u + v) * x = by(d00, d01)
                                                d1: (u + v) * x == 1 * x = by(u + v == 1)
                                                d2: 1 * x == x = ring
                                                zx: z == x = by(d0, d1, d2)
                                                f1: f(z) == f(x) = by(zx)
                                                f2: f(y) == f(x) = by(y == x)
                                                g0: (u + v) * f(x) == 1 * f(x) = by(u + v == 1)
                                                g1: u * f(x) + v * f(x) == (u + v) * f(x) = ring
                                                g2: 1 * f(x) == f(x) = ring
                                                g3: v * f(y) == v * f(x) = by(f2)
                                                r1: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(f1, g0, g1, g2, g3)
                                            else:
                                                p: 0 < abs(y - x) = by(arith, ~(y == x))
                                                d0: z - x == (1 - v) * x + v * y - x = by(ze)
                                                d1: (1 - v) * x + v * y - x == v * (y - x) = ring
                                                d: z - x == v * (y - x) = by(d0, d1)
                                                av: abs(v) == v = by(arith, 0 <= v)
                                                ab: abs(v * (y - x)) == abs(v) * abs(y - x) = L.real_abs_mul
                                                az: abs(z - x) == v * abs(y - x) = by(d, ab, av)
                                                c3: (f(y) - f(x)) * abs(z - x) == (f(y) - f(x)) * (v * abs(y - x)) = by(az)
                                                c4: (f(y) - f(x)) * (v * abs(y - x)) == (v * (f(y) - f(x))) * abs(y - x) = ring
                                                le: (f(z) - f(x)) * abs(y - x) <= (v * (f(y) - f(x))) * abs(y - x) = linarith(sec, c3, c4)
                                                k: f(z) - f(x) <= v * (f(y) - f(x)) = L.real_le_rcancel_imp(p, le)
                                                g0: (u + v) * f(x) == 1 * f(x) = by(u + v == 1)
                                                g1: u * f(x) + v * f(x) == (u + v) * f(x) = ring
                                                g2: 1 * f(x) == f(x) = ring
                                                g4: v * (f(y) - f(x)) == v * f(y) - v * f(x) = ring
                                                r2: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(k, g0, g1, g2, g4)
                                            r: f(u * x + v * y) <= u * f(x) + v * f(y) = auto
        cv: real_convex_on(f, s) = L.real_convex_onI
    return auto


@theorem(theory="realseries")
def real_convex_on_right_secant_mul(f: Fn[real, real], s: Set[real]):
    show(real_convex_on(f, s) == all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a)))) for x in real) for b in real) for a in real))
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        for a in real:
            for b in real:
                for x in real:
                    if a in s:
                        if b in s:
                            if x in closed_real_segment(a, b):
                                ex: any(x == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real) = L.real_segment_paramE
                                u, hu = choose(ex)
                                e: x == (1 - u) * a + u * b = by(blast, hu)
                                u0: 0 <= u = by(blast, hu)
                                u1: u <= 1 = by(blast, hu)
                                w0: 0 <= 1 - u = linarith(u1)
                                wv: 1 - u + u == 1 = ring
                                le: f((1 - u) * a + u * b) <= (1 - u) * f(a) + u * f(b) = L.real_convex_onD(cvx, a in s, b in s, w0, u0, wv)
                                fe: f(x) == f((1 - u) * a + u * b) = by(e)
                                r0: (1 - u) * f(a) + u * f(b) == f(b) - (1 - u) * (f(b) - f(a)) = ring
                                le2: (1 - u) * (f(b) - f(a)) <= f(b) - f(x) = linarith(le, fe, r0)
                                n0: 0 <= abs(b - a) = L.real_abs_pos
                                m: abs(b - a) * ((1 - u) * (f(b) - f(a))) <= abs(b - a) * (f(b) - f(x)) = L.real_le_lmul(n0, le2)
                                d0: b - x == b - ((1 - u) * a + u * b) = by(e)
                                d1: b - ((1 - u) * a + u * b) == (1 - u) * (b - a) = ring
                                d: b - x == (1 - u) * (b - a) = by(d0, d1)
                                au: abs(1 - u) == 1 - u = by(arith, w0)
                                ab: abs((1 - u) * (b - a)) == abs(1 - u) * abs(b - a) = L.real_abs_mul
                                ax: abs(b - x) == (1 - u) * abs(b - a) = by(d, ab, au)
                                c1: abs(b - a) * (f(b) - f(x)) == (f(b) - f(x)) * abs(b - a) = ring
                                c2: abs(b - a) * ((1 - u) * (f(b) - f(a))) == (f(b) - f(a)) * ((1 - u) * abs(b - a)) = ring
                                c3: (f(b) - f(a)) * ((1 - u) * abs(b - a)) == (f(b) - f(a)) * abs(b - x) = by(ax)
                                r: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = linarith(m, c1, c2, c3)
    if all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a)))) for x in real) for b in real) for a in real):
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            h: all(all(all(implies(a in s, implies(b in s, implies(z in closed_real_segment(a, b), (f(b) - f(a)) * abs(b - z) <= (f(b) - f(z)) * abs(b - a)))) for z in real) for b in real) for a in real) = auto
                                            v1: v <= 1 = linarith
                                            uv: u == 1 - v = linarith
                                            zin: (1 - v) * x + v * y in closed_real_segment(x, y) = L.real_segment_param_in
                                            z = u * x + v * y
                                            ze: z == (1 - v) * x + v * y = by(uv)
                                            zs: z in closed_real_segment(x, y) = by(ze, zin)
                                            sec: (f(y) - f(x)) * abs(y - z) <= (f(y) - f(z)) * abs(y - x) = h
                                            if y == x:
                                                d00: z == u * x + v * x = by(y == x)
                                                d01: u * x + v * x == (u + v) * x = ring
                                                d0: z == (u + v) * x = by(d00, d01)
                                                d1: (u + v) * x == 1 * x = by(u + v == 1)
                                                d2: 1 * x == x = ring
                                                zx: z == x = by(d0, d1, d2)
                                                f1: f(z) == f(x) = by(zx)
                                                f2: f(y) == f(x) = by(y == x)
                                                g0: (u + v) * f(x) == 1 * f(x) = by(u + v == 1)
                                                g1: u * f(x) + v * f(x) == (u + v) * f(x) = ring
                                                g2: 1 * f(x) == f(x) = ring
                                                g3: v * f(y) == v * f(x) = by(f2)
                                                r1: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(f1, g0, g1, g2, g3)
                                            else:
                                                p: 0 < abs(y - x) = by(arith, ~(y == x))
                                                d0: y - z == y - ((1 - v) * x + v * y) = by(ze)
                                                d1: y - ((1 - v) * x + v * y) == (1 - v) * (y - x) = ring
                                                d2: (1 - v) * (y - x) == u * (y - x) = by(uv)
                                                d: y - z == u * (y - x) = by(d0, d1, d2)
                                                au: abs(u) == u = by(arith, 0 <= u)
                                                ab: abs(u * (y - x)) == abs(u) * abs(y - x) = L.real_abs_mul
                                                az: abs(y - z) == u * abs(y - x) = by(d, ab, au)
                                                c3: (f(y) - f(x)) * abs(y - z) == (f(y) - f(x)) * (u * abs(y - x)) = by(az)
                                                c4: (f(y) - f(x)) * (u * abs(y - x)) == (u * (f(y) - f(x))) * abs(y - x) = ring
                                                le: (u * (f(y) - f(x))) * abs(y - x) <= (f(y) - f(z)) * abs(y - x) = linarith(sec, c3, c4)
                                                k: u * (f(y) - f(x)) <= f(y) - f(z) = L.real_le_rcancel_imp(p, le)
                                                g0: (u + v) * f(y) == 1 * f(y) = by(u + v == 1)
                                                g1: u * f(y) + v * f(y) == (u + v) * f(y) = ring
                                                g2: 1 * f(y) == f(y) = ring
                                                g4: u * (f(y) - f(x)) == u * f(y) - u * f(x) = ring
                                                r2: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(k, g0, g1, g2, g4)
                                            r: f(u * x + v * y) <= u * f(x) + v * f(y) = auto
        cv: real_convex_on(f, s) = L.real_convex_onI
    return auto


@theorem(theory="realseries")
def real_convex_on_left_secant(f: Fn[real, real], s: Set[real]):
    show(real_convex_on(f, s) == all(all(all(implies(a in s, implies(b in s, implies(x in open_real_segment(a, b), (f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a)))) for x in real) for b in real) for a in real))
    m = L.real_convex_on_left_secant_mul(f=f, s=s)
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        sm: all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a)))) for x in real) for b in real) for a in real) = by(m, cvx)
        for a in real:
            for b in real:
                for x in real:
                    if a in s:
                        if b in s:
                            if x in open_real_segment(a, b):
                                o: (a < x and x < b) or (b < x and x < a) = by(L.is_open_real_segment, x in open_real_segment(a, b))
                                c: (a <= x and x <= b) or (b <= x and x <= a) = by(arith, o)
                                xc: x in closed_real_segment(a, b) = by(L.is_closed_real_segment, c)
                                le: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = sm
                                p1: 0 < abs(x - a) = by(arith, o)
                                p2: 0 < abs(b - a) = by(arith, o)
                                q: ((f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a)) == ((f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a)) = L.real_div_le_div_cross(p1, p2)
                                r: (f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a) = by(q, le)
    if all(all(all(implies(a in s, implies(b in s, implies(x in open_real_segment(a, b), (f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a)))) for x in real) for b in real) for a in real):
        h: all(all(all(implies(a in s, implies(b in s, implies(x in open_real_segment(a, b), (f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a)))) for x in real) for b in real) for a in real) = auto
        for a in real:
            for b in real:
                for x in real:
                    if a in s:
                        if b in s:
                            if x in closed_real_segment(a, b):
                                c: (a <= x and x <= b) or (b <= x and x <= a) = by(L.is_closed_real_segment, x in closed_real_segment(a, b))
                                if x == a:
                                    z0: f(x) == f(a) = by(x == a)
                                    z1: f(x) - f(a) == 0 = linarith(z0)
                                    z2: abs(x - a) == 0 = by(x == a, auto)
                                    z3a: (f(x) - f(a)) * abs(b - a) == 0 * abs(b - a) = by(z1)
                                    z3b: 0 * abs(b - a) == 0 = ring
                                    z3: (f(x) - f(a)) * abs(b - a) == 0 = by(z3a, z3b)
                                    z4a: (f(b) - f(a)) * abs(x - a) == (f(b) - f(a)) * 0 = by(z2)
                                    z4b: (f(b) - f(a)) * 0 == 0 = ring
                                    z4: (f(b) - f(a)) * abs(x - a) == 0 = by(z4a, z4b)
                                    r1: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = linarith(z3, z4)
                                else:
                                    if x == b:
                                        e1: (f(x) - f(a)) * abs(b - a) == (f(b) - f(a)) * abs(x - a) = by(x == b)
                                        r2: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = linarith(e1)
                                    else:
                                        o: (a < x and x < b) or (b < x and x < a) = by(arith, c, ~(x == a), ~(x == b))
                                        xo: x in open_real_segment(a, b) = by(L.is_open_real_segment, o)
                                        le: (f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a) = h
                                        p1: 0 < abs(x - a) = by(arith, o)
                                        p2: 0 < abs(b - a) = by(arith, o)
                                        q: ((f(x) - f(a)) / abs(x - a) <= (f(b) - f(a)) / abs(b - a)) == ((f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a)) = L.real_div_le_div_cross(p1, p2)
                                        r3: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = by(q, le)
                                    r4: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = auto
                                r: (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a) = auto
        sm2: all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(x) - f(a)) * abs(b - a) <= (f(b) - f(a)) * abs(x - a)))) for x in real) for b in real) for a in real) = auto
        cv: real_convex_on(f, s) = by(m, sm2)
    return auto


@theorem(theory="realseries")
def real_convex_on_right_secant(f: Fn[real, real], s: Set[real]):
    show(real_convex_on(f, s) == all(all(all(implies(a in s, implies(b in s, implies(x in open_real_segment(a, b), (f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x)))) for x in real) for b in real) for a in real))
    m = L.real_convex_on_right_secant_mul(f=f, s=s)
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        sm: all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a)))) for x in real) for b in real) for a in real) = by(m, cvx)
        for a in real:
            for b in real:
                for x in real:
                    if a in s:
                        if b in s:
                            if x in open_real_segment(a, b):
                                o: (a < x and x < b) or (b < x and x < a) = by(L.is_open_real_segment, x in open_real_segment(a, b))
                                c: (a <= x and x <= b) or (b <= x and x <= a) = by(arith, o)
                                xc: x in closed_real_segment(a, b) = by(L.is_closed_real_segment, c)
                                le: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = sm
                                p1: 0 < abs(b - a) = by(arith, o)
                                p2: 0 < abs(b - x) = by(arith, o)
                                q: ((f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x)) == ((f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a)) = L.real_div_le_div_cross(p1, p2)
                                r: (f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x) = by(q, le)
    if all(all(all(implies(a in s, implies(b in s, implies(x in open_real_segment(a, b), (f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x)))) for x in real) for b in real) for a in real):
        h: all(all(all(implies(a in s, implies(b in s, implies(x in open_real_segment(a, b), (f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x)))) for x in real) for b in real) for a in real) = auto
        for a in real:
            for b in real:
                for x in real:
                    if a in s:
                        if b in s:
                            if x in closed_real_segment(a, b):
                                c: (a <= x and x <= b) or (b <= x and x <= a) = by(L.is_closed_real_segment, x in closed_real_segment(a, b))
                                if x == a:
                                    e1: (f(b) - f(a)) * abs(b - x) == (f(b) - f(x)) * abs(b - a) = by(x == a)
                                    r1: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = linarith(e1)
                                else:
                                    if x == b:
                                        z0: f(x) == f(b) = by(x == b)
                                        z1: f(b) - f(x) == 0 = linarith(z0)
                                        z2: abs(b - x) == 0 = by(x == b, auto)
                                        z3a: (f(b) - f(x)) * abs(b - a) == 0 * abs(b - a) = by(z1)
                                        z3b: 0 * abs(b - a) == 0 = ring
                                        z3: (f(b) - f(x)) * abs(b - a) == 0 = by(z3a, z3b)
                                        z4a: (f(b) - f(a)) * abs(b - x) == (f(b) - f(a)) * 0 = by(z2)
                                        z4b: (f(b) - f(a)) * 0 == 0 = ring
                                        z4: (f(b) - f(a)) * abs(b - x) == 0 = by(z4a, z4b)
                                        r2: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = linarith(z3, z4)
                                    else:
                                        o: (a < x and x < b) or (b < x and x < a) = by(arith, c, ~(x == a), ~(x == b))
                                        xo: x in open_real_segment(a, b) = by(L.is_open_real_segment, o)
                                        le: (f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x) = h
                                        p1: 0 < abs(b - a) = by(arith, o)
                                        p2: 0 < abs(b - x) = by(arith, o)
                                        q: ((f(b) - f(a)) / abs(b - a) <= (f(b) - f(x)) / abs(b - x)) == ((f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a)) = L.real_div_le_div_cross(p1, p2)
                                        r3: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = by(q, le)
                                    r4: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = auto
                                r: (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a) = auto
        sm2: all(all(all(implies(a in s, implies(b in s, implies(x in closed_real_segment(a, b), (f(b) - f(a)) * abs(b - x) <= (f(b) - f(x)) * abs(b - a)))) for x in real) for b in real) for a in real) = auto
        cv: real_convex_on(f, s) = by(m, sm2)
    return auto


@theorem(theory="realseries")
def real_derivative_within_quotient(e: real, f: Fn[real, real], f1: real, s: Set[real], x: real):
    given(hf=has_real_derivative(f, f1, within(atreal(x), s)), e0=0 < e)
    show(any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) - f1) < e))) for y in real) for d in real))
    t: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(L.has_real_derivative_withinreal, hf)
    k: all(implies(0 < e2, any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) - f1) < e2))) for y in real) for d in real)) for e2 in real) = by(L.reallim_withinreal, t)
    return by(k, e0)


@theorem(theory="realseries")
def real_convex_lower_real_interval(f: Fn[real, real], a: real, b: real, x: real):
    given(hf=real_convex_on(f, real_closed_interval(a, b)), hx=x in real_closed_interval(a, b))
    show(f(x) <= max(f(a), f(b)))
    bx: a <= x and x <= b = by(L.in_real_closed_interval, hx)
    ab: a <= b = by(linarith, bx)
    aa: a <= a and a <= b = by(auto, ab)
    ia: a in real_closed_interval(a, b) = by(L.in_real_closed_interval, aa)
    bb: a <= b and b <= b = by(auto, ab)
    ib: b in real_closed_interval(a, b) = by(L.in_real_closed_interval, bb)
    sub: real_closed_interval(a, b) <= closed_real_segment(a, b) = L.closed_real_interval_subset_real_segment
    xs: x in closed_real_segment(a, b) = L.subsetE(sub, hx)
    return L.real_convex_lower_real_segment(hf, ia, ib, xs)


@theorem(theory="realseries")
def real_convex_on_derivative_secant_imp(f: Fn[real, real], f1: real, s: Set[real], x: real, y: real):
    given(hf=real_convex_on(f, s), seg=closed_real_segment(x, y) <= s,
          hd=has_real_derivative(f, f1, within(atreal(x), s)))
    show(f1 * (y - x) <= f(y) - f(x))
    xs: x in s = L.subsetE(seg, L.ends_in_real_segment1(a=x, b=y))
    ys: y in s = L.subsetE(seg, L.ends_in_real_segment2(a=x, b=y))
    if y == x:
        z1: f1 * (y - x) == f1 * 0 = by(y == x, auto)
        z2: f1 * 0 == 0 = ring
        z3: f(y) == f(x) = by(y == x)
        r1: f1 * (y - x) <= f(y) - f(x) = linarith(z1, z2, z3)
    else:
        if ~(f1 * (y - x) <= f(y) - f(x)):
            gap = f1 * (y - x) - (f(y) - f(x))
            g0: 0 < gap = linarith(~(f1 * (y - x) <= f(y) - f(x)))
            n0: 0 < abs(y - x) = by(arith, ~(y == x))
            e = gap / (2 * abs(y - x))
            e0: 0 < e = by(blast, g0, n0)
            ex: any(0 < d and all(implies(z in s, implies(0 < abs(z - x), implies(abs(z - x) < d, abs((f(z) - f(x)) / (z - x) - f1) < e))) for z in real) for d in real) = L.real_derivative_within_quotient(hd, e0)
            d, hdd = choose(ex)
            d0: 0 < d = L.conjD1(hdd)
            near: all(implies(z in s, implies(0 < abs(z - x), implies(abs(z - x) < d, abs((f(z) - f(x)) / (z - x) - f1) < e))) for z in real) = L.conjD2(hdd)
            np: 0 < abs(y - x) + 1 = linarith(n0)
            q0 = d / (abs(y - x) + 1)
            qp: 0 < q0 = by(blast, d0, np)
            one: 0 < 1 = linarith
            tex: any(0 < t and t < 1 and t < q0 for t in real) = L.real_down2(one, qp)
            t, ht = choose(tex)
            t0: 0 < t = by(blast, ht)
            t1: t < 1 = by(blast, ht)
            tq: t < q0 = by(blast, ht)
            qd: q0 * (abs(y - x) + 1) == d = by(blast, np)
            m1: (abs(y - x) + 1) * t <= (abs(y - x) + 1) * q0 = by(L.real_le_lmul, np, tq)
            m2: (abs(y - x) + 1) * t == t * abs(y - x) + t = ring
            m3: (abs(y - x) + 1) * q0 == q0 * (abs(y - x) + 1) = ring
            td: t * abs(y - x) < d = linarith(m1, m2, m3, qd, t0)
            w0: 0 <= 1 - t = linarith(t1)
            tw: 0 <= t = linarith(t0)
            wv: 1 - t + t == 1 = ring
            z = (1 - t) * x + t * y
            zx: z - x == t * (y - x) = ring
            at: abs(t) == t = by(arith, tw)
            ab: abs(t * (y - x)) == abs(t) * abs(y - x) = L.real_abs_mul
            az: abs(z - x) == t * abs(y - x) = by(zx, ab, at)
            tpos: 0 < t * abs(y - x) = L.real_lt_mul(t0, n0)
            zp: 0 < abs(z - x) = linarith(az, tpos)
            zd: abs(z - x) < d = linarith(az, td)
            t1le: t <= 1 = linarith(t1)
            zi: z in closed_real_segment(x, y) = L.real_segment_param_in(a=x, b=y, u=t)
            zs: z in s = L.subsetE(seg, zi)
            q: abs((f(z) - f(x)) / (z - x) - f1) < e = near(z)
            zne: ~(z - x == 0) = by(arith, zp)
            Q = (f(z) - f(x)) / (z - x)
            qe: Q * (z - x) == f(z) - f(x) = by(blast, zne)
            cv: f(z) <= (1 - t) * f(x) + t * f(y) = L.real_convex_onD(hf, xs, ys, w0, tw, wv)
            r0: (1 - t) * f(x) + t * f(y) == f(x) + t * (f(y) - f(x)) = ring
            le0: f(z) - f(x) <= t * (f(y) - f(x)) = linarith(cv, r0)
            r1: Q * (z - x) == Q * (t * (y - x)) = by(zx)
            r2: Q * (t * (y - x)) == (Q * (y - x)) * t = ring
            r3: t * (f(y) - f(x)) == (f(y) - f(x)) * t = ring
            le1: (Q * (y - x)) * t <= (f(y) - f(x)) * t = linarith(le0, qe, r1, r2, r3)
            le2: Q * (y - x) <= f(y) - f(x) = L.real_le_rcancel_imp(t0, le1)
            dm: abs((Q - f1) * (y - x)) == abs(Q - f1) * abs(y - x) = L.real_abs_mul
            pa: 0 <= abs(y - x) = L.real_abs_pos
            ql: abs(Q - f1) <= e = linarith(q)
            mm: abs(y - x) * abs(Q - f1) <= abs(y - x) * e = L.real_le_lmul(pa, ql)
            c1: abs(y - x) * abs(Q - f1) == abs(Q - f1) * abs(y - x) = ring
            eg: abs(y - x) * e * 2 == gap = by(blast, n0)
            h0: -((Q - f1) * (y - x)) <= abs((Q - f1) * (y - x)) = arith
            h0e: -((Q - f1) * (y - x)) == f1 * (y - x) - Q * (y - x) = ring
            h1: f1 * (y - x) - Q * (y - x) <= abs((Q - f1) * (y - x)) = linarith(h0, h0e)
            _: False = linarith(h1, dm, c1, mm, eg, le2, g0)
        r2: f1 * (y - x) <= f(y) - f(x) = auto
    return auto


@theorem(theory="realseries")
def real_convex_on_secant_derivative_imp(f: Fn[real, real], f1: real, s: Set[real], x: real, y: real):
    given(hf=real_convex_on(f, s), seg=closed_real_segment(x, y) <= s,
          hd=has_real_derivative(f, f1, within(atreal(y), s)))
    show(f(y) - f(x) <= f1 * (y - x))
    sym: closed_real_segment(y, x) == closed_real_segment(x, y) = L.closed_real_segment_sym
    seg2: closed_real_segment(y, x) <= s = by(sym, seg)
    k: f1 * (x - y) <= f(x) - f(y) = L.real_convex_on_derivative_secant_imp(hf, seg2, hd)
    r: f1 * (x - y) == -(f1 * (y - x)) = ring
    return linarith(k, r)


@theorem(theory="realseries")
def real_convex_on_derivative_imp(f: Fn[real, real], f1x: real, f1y: real, s: Set[real], x: real, y: real):
    given(hf=real_convex_on(f, s), seg=closed_real_segment(x, y) <= s,
          hx=has_real_derivative(f, f1x, within(atreal(x), s)),
          hy=has_real_derivative(f, f1y, within(atreal(y), s)))
    show(f1x * (y - x) <= f1y * (y - x))
    a: f1x * (y - x) <= f(y) - f(x) = L.real_convex_on_derivative_secant_imp(hf, seg, hx)
    b: f(y) - f(x) <= f1y * (y - x) = L.real_convex_on_secant_derivative_imp(hf, seg, hy)
    return linarith(a, b)


@theorem(theory="realseries")
def real_convex_on_derivative_increasing_imp(f: Fn[real, real], f1x: real, f1y: real, s: Set[real], x: real, y: real):
    given(hf=real_convex_on(f, s), sub=real_closed_interval(x, y) <= s,
          hx=has_real_derivative(f, f1x, within(atreal(x), s)),
          hy=has_real_derivative(f, f1y, within(atreal(y), s)),
          xy=x < y)
    show(f1x <= f1y)
    le: x <= y = linarith(xy)
    e: closed_real_segment(x, y) == real_closed_interval(x, y) = L.closed_real_segment_ordered(p=x, q=y)
    seg: closed_real_segment(x, y) <= s = by(e, sub)
    k: f1x * (y - x) <= f1y * (y - x) = L.real_convex_on_derivative_imp(hf, seg, hx, hy)
    p: 0 < y - x = linarith(xy)
    return L.real_le_rcancel_imp(p, k)


@theorem(theory="realseries")
def real_convex_on_derivative_secant(f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), hd=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real))
    show(real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real))
    sg: all(implies(a in s, implies(b in s, closed_real_segment(a, b) <= s)) for a in real for b in real) = by(L.is_real_interval_contains_segment, hs)
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        seg: closed_real_segment(x, y) <= s = sg
                        dx: has_real_derivative(f, f1(x), within(atreal(x), s)) = hd
                        r: f1(x) * (y - x) <= f(y) - f(x) = L.real_convex_on_derivative_secant_imp(cvx, seg, dx)
    if all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real):
        h: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            zs: u * x + v * y in s = L.real_convex_comb_in(hs, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                            z = u * x + v * y
                                            a: f1(z) * (x - z) <= f(x) - f(z) = h
                                            b: f1(z) * (y - z) <= f(y) - f(z) = h
                                            ma: u * (f1(z) * (x - z)) <= u * (f(x) - f(z)) = L.real_le_lmul(0 <= u, a)
                                            mb: v * (f1(z) * (y - z)) <= v * (f(y) - f(z)) = L.real_le_lmul(0 <= v, b)
                                            z0: u * (f1(z) * (x - z)) + v * (f1(z) * (y - z)) == f1(z) * (u * x + v * y - (u + v) * z) = ring
                                            z1: (u + v) * z == 1 * z = by(u + v == 1)
                                            z2: 1 * z == u * x + v * y = ring
                                            z3: u * x + v * y - (u + v) * z == 0 = linarith(z1, z2)
                                            z4: f1(z) * (u * x + v * y - (u + v) * z) == f1(z) * 0 = by(z3)
                                            z5: f1(z) * 0 == 0 = ring
                                            w0: u * (f(x) - f(z)) + v * (f(y) - f(z)) == u * f(x) + v * f(y) - (u + v) * f(z) = ring
                                            w1: (u + v) * f(z) == 1 * f(z) = by(u + v == 1)
                                            w2: 1 * f(z) == f(z) = ring
                                            r: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(ma, mb, z0, z4, z5, w0, w1, w2)
        cv: real_convex_on(f, s) = L.real_convex_onI
    return auto


@theorem(theory="realseries")
def real_convex_on_secant_derivative(f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), hd=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real))
    show(real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f(y) - f(x) <= f1(y) * (y - x))) for y in real) for x in real))
    m: real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = L.real_convex_on_derivative_secant(hs, hd)
    if all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real):
        h: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        a: f1(y) * (x - y) <= f(x) - f(y) = h
                        e: f1(y) * (x - y) == -(f1(y) * (y - x)) = ring
                        r: f(y) - f(x) <= f1(y) * (y - x) = linarith(a, e)
        k2: all(all(implies(x in s, implies(y in s, f(y) - f(x) <= f1(y) * (y - x))) for y in real) for x in real) = auto
    if all(all(implies(x in s, implies(y in s, f(y) - f(x) <= f1(y) * (y - x))) for y in real) for x in real):
        g: all(all(implies(x in s, implies(y in s, f(y) - f(x) <= f1(y) * (y - x))) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        a: f(x) - f(y) <= f1(x) * (x - y) = g
                        e: f1(x) * (x - y) == -(f1(x) * (y - x)) = ring
                        r: f1(x) * (y - x) <= f(y) - f(x) = linarith(a, e)
        k1: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = auto
    return by(blast, m)


@theorem(theory="realseries")
def real_convex_on_derivatives(f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), hd=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real))
    show(real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real))
    m: real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = L.real_convex_on_derivative_secant(hs, hd)
    m2: real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f(y) - f(x) <= f1(y) * (y - x))) for y in real) for x in real) = L.real_convex_on_secant_derivative(hs, hd)
    sg: all(implies(a in s, implies(b in s, closed_real_segment(a, b) <= s)) for a in real for b in real) = by(L.is_real_interval_contains_segment, hs)
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        k1: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = by(m, cvx)
        k2: all(all(implies(x in s, implies(y in s, f(y) - f(x) <= f1(y) * (y - x))) for y in real) for x in real) = by(m2, cvx)
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        a: f1(x) * (y - x) <= f(y) - f(x) = k1
                        b: f(y) - f(x) <= f1(y) * (y - x) = k2
                        r: f1(x) * (y - x) <= f1(y) * (y - x) = linarith(a, b)
    if all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real):
        h: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real) = auto
        for p in real:
            for q in real:
                if p in s:
                    if q in s:
                        if p < q:
                            seg: closed_real_segment(p, q) <= s = sg
                            pq: p <= q = linarith
                            es: closed_real_segment(p, q) == real_closed_interval(p, q) = L.closed_real_segment_ordered(p=p, q=q)
                            sub: real_closed_interval(p, q) <= s = by(es, seg)
                            for t in real:
                                if t in real_closed_interval(p, q):
                                    ts: t in s = L.subsetE(sub)
                                    dt: has_real_derivative(f, f1(t), within(atreal(t), s)) = hd
                                    dk: has_real_derivative(f, f1(t), within(atreal(t), real_closed_interval(p, q))) = L.has_real_derivative_within_subset(dt, sub)
                            mv: any(z in real_open_interval(p, q) and f(q) - f(p) == f1(z) * (q - p) for z in real) = L.real_mvt_simple
                            z = choose(mv)
                            zo: z in real_open_interval(p, q) = auto
                            ze: f(q) - f(p) == f1(z) * (q - p) = auto
                            zb: p < z and z < q = by(L.in_real_open_interval, zo)
                            zl: p < z = L.conjD1(zb)
                            zr: z < q = L.conjD2(zb)
                            zc: p <= z and z <= q = by(linarith, zl, zr)
                            zi: z in real_closed_interval(p, q) = by(L.in_real_closed_interval, zc)
                            zs: z in s = L.subsetE(sub, zi)
                            lo: f1(p) * (z - p) <= f1(z) * (z - p) = h
                            pz: 0 < z - p = linarith(zl)
                            lo1: f1(p) <= f1(z) = L.real_le_rcancel_imp(pz, lo)
                            hi: f1(z) * (q - z) <= f1(q) * (q - z) = h
                            qz: 0 < q - z = linarith(zr)
                            hi1: f1(z) <= f1(q) = L.real_le_rcancel_imp(qz, hi)
                            n: 0 <= q - p = linarith(pq)
                            a: (q - p) * f1(p) <= (q - p) * f1(z) = L.real_le_lmul(n, lo1)
                            b: (q - p) * f1(z) <= (q - p) * f1(q) = L.real_le_lmul(n, hi1)
                            c1: (q - p) * f1(p) == f1(p) * (q - p) = ring
                            c2: (q - p) * f1(z) == f1(z) * (q - p) = ring
                            c3: (q - p) * f1(q) == f1(q) * (q - p) = ring
                            left: f1(p) * (q - p) <= f(q) - f(p) = linarith(a, c1, c2, ze)
                            right: f(q) - f(p) <= f1(q) * (q - p) = linarith(b, c2, c3, ze)
                            both: f1(p) * (q - p) <= f(q) - f(p) and f(q) - f(p) <= f1(q) * (q - p) = by(auto, left, right)
        ord: all(all(implies(p in s, implies(q in s, implies(p < q, f1(p) * (q - p) <= f(q) - f(p) and f(q) - f(p) <= f1(q) * (q - p)))) for q in real) for p in real) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        if x < y:
                            o1: f1(x) * (y - x) <= f(y) - f(x) and f(y) - f(x) <= f1(y) * (y - x) = ord
                            r1: f1(x) * (y - x) <= f(y) - f(x) = L.conjD1(o1)
                        else:
                            if y < x:
                                o2: f1(y) * (x - y) <= f(x) - f(y) and f(x) - f(y) <= f1(x) * (x - y) = ord
                                b2: f(x) - f(y) <= f1(x) * (x - y) = L.conjD2(o2)
                                e: f1(x) * (x - y) == -(f1(x) * (y - x)) = ring
                                r2: f1(x) * (y - x) <= f(y) - f(x) = linarith(b2, e)
                            else:
                                xy: x == y = linarith
                                z1: f1(x) * (y - x) == f1(x) * 0 = by(xy, auto)
                                z2: f1(x) * 0 == 0 = ring
                                z3: f(y) == f(x) = by(xy)
                                r3: f1(x) * (y - x) <= f(y) - f(x) = linarith(z1, z2, z3)
                            r4: f1(x) * (y - x) <= f(y) - f(x) = auto
                        r: f1(x) * (y - x) <= f(y) - f(x) = auto
        k3: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f(y) - f(x))) for y in real) for x in real) = auto
        cv: real_convex_on(f, s) = by(m, k3)
    return auto


@theorem(theory="realseries")
def real_convex_on_derivatives_increasing(f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), hd=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real))
    show(real_convex_on(f, s) == all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real))
    m: real_convex_on(f, s) == all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real) = L.real_convex_on_derivatives(hs, hd)
    if all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real):
        h: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s and x <= y:
                        ys: y in s = auto
                        xy: x <= y = auto
                        k: f1(x) * (y - x) <= f1(y) * (y - x) = h(x, y)
                        if x < y:
                            p: 0 < y - x = linarith
                            r1: f1(x) <= f1(y) = L.real_le_rcancel_imp(p, k)
                        else:
                            e: x == y = linarith(xy, ~(x < y))
                            r2: f1(x) <= f1(y) = by(e, L.real_le_refl)
                        r: f1(x) <= f1(y) = auto
        k2: all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real) = auto
    if all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real):
        g: all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        if x <= y:
                            c: y in s and x <= y = by(auto)
                            le: f1(x) <= f1(y) = g
                            n: 0 <= y - x = linarith
                            m1: (y - x) * f1(x) <= (y - x) * f1(y) = L.real_le_lmul(n, le)
                            a1: (y - x) * f1(x) == f1(x) * (y - x) = ring
                            a2: (y - x) * f1(y) == f1(y) * (y - x) = ring
                            r1: f1(x) * (y - x) <= f1(y) * (y - x) = linarith(m1, a1, a2)
                        else:
                            yx: y <= x = linarith
                            c2: x in s and y <= x = by(auto, x in s, yx)
                            le2: f1(y) <= f1(x) = g
                            n2: 0 <= x - y = linarith(yx)
                            m2: (x - y) * f1(y) <= (x - y) * f1(x) = L.real_le_lmul(n2, le2)
                            a3: (x - y) * f1(y) == -(f1(y) * (y - x)) = ring
                            a4: (x - y) * f1(x) == -(f1(x) * (y - x)) = ring
                            r2: f1(x) * (y - x) <= f1(y) * (y - x) = linarith(m2, a3, a4)
                        r: f1(x) * (y - x) <= f1(y) * (y - x) = auto
        k3: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real) = auto
    i1: implies(all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real), all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real)) = auto
    i2: implies(all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real), all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real)) = auto
    e: all(all(implies(x in s, implies(y in s, f1(x) * (y - x) <= f1(y) * (y - x))) for y in real) for x in real) == all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real) = L.iffI(i1, i2)
    return by(m, e)


@theorem(theory="realseries")
def has_real_derivative_increasing_imp(a: real, b: real, f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), hd=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real),
          pos=all(implies(x in s, 0 <= f1(x)) for x in real), ha=a in s, hb=b in s, ab=a <= b)
    show(f(a) <= f(b))
    sg: all(implies(p in s, implies(q in s, closed_real_segment(p, q) <= s)) for p in real for q in real) = by(L.is_real_interval_contains_segment, hs)
    seg: closed_real_segment(a, b) <= s = by(sg, ha, hb)
    es: closed_real_segment(a, b) == real_closed_interval(a, b) = L.closed_real_segment_ordered(p=a, q=b)
    sub: real_closed_interval(a, b) <= s = by(es, seg)
    for t in real:
        if t in real_closed_interval(a, b):
            ts: t in s = L.subsetE(sub)
            dt: has_real_derivative(f, f1(t), within(atreal(t), s)) = hd
            dk: has_real_derivative(f, f1(t), within(atreal(t), real_closed_interval(a, b))) = L.has_real_derivative_within_subset(dt, sub)
    mv: any(z in real_closed_interval(a, b) and f(b) - f(a) == f1(z) * (b - a) for z in real) = L.real_mvt_very_simple
    z = choose(mv)
    zi: z in real_closed_interval(a, b) = auto
    ze: f(b) - f(a) == f1(z) * (b - a) = auto
    zs: z in s = L.subsetE(sub, zi)
    fz: 0 <= f1(z) = pos
    n: 0 <= b - a = linarith(ab)
    p: 0 <= f1(z) * (b - a) = L.real_le_mul(fz, n)
    return linarith(p, ze)


@theorem(theory="realseries")
def has_real_derivative_increasing(f: Fn[real, real], f1: Fn[real, real], s: Set[real]):
    given(h=is_realinterval(s) and ~any(s == {a} for a in real) and all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real))
    show(all(implies(x in s, 0 <= f1(x)) for x in real) == all(all(implies(x in s and y in s and x <= y, f(x) <= f(y)) for y in real) for x in real))
    hs: is_realinterval(s) = by(blast, h)
    ns: ~any(s == {a} for a in real) = by(blast, h)
    hd: all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real) = by(blast, h)
    if all(implies(x in s, 0 <= f1(x)) for x in real):
        pos: all(implies(x in s, 0 <= f1(x)) for x in real) = auto
        for x in real:
            for y in real:
                if x in s and y in s and x <= y:
                    xs: x in s = by(blast)
                    ys: y in s = by(blast)
                    xy: x <= y = by(blast)
                    r: f(x) <= f(y) = L.has_real_derivative_increasing_imp(hs, hd, pos, xs, ys, xy)
    if all(all(implies(x in s and y in s and x <= y, f(x) <= f(y)) for y in real) for x in real):
        mono: all(all(implies(x in s and y in s and x <= y, f(x) <= f(y)) for y in real) for x in real) = auto
        for x in real:
            if x in s:
                if ~(0 <= f1(x)):
                    e = -f1(x)
                    e0: 0 < e = linarith(~(0 <= f1(x)))
                    dx: has_real_derivative(f, f1(x), within(atreal(x), s)) = hd
                    ex: any(0 < d and all(implies(z in s, implies(0 < abs(z - x), implies(abs(z - x) < d, abs((f(z) - f(x)) / (z - x) - f1(x)) < e))) for z in real) for d in real) = L.real_derivative_within_quotient(dx, e0)
                    d, hdd = choose(ex)
                    d0: 0 < d = L.conjD1(hdd)
                    near: all(implies(z in s, implies(0 < abs(z - x), implies(abs(z - x) < d, abs((f(z) - f(x)) / (z - x) - f1(x)) < e))) for z in real) = L.conjD2(hdd)
                    lp: any(z in s and 0 < abs(z - x) and abs(z - x) < d for z in real) = L.is_realinterval_limit_point(hs, ns, x in s, d0)
                    z, hz = choose(lp)
                    zs: z in s = by(blast, hz)
                    zp: 0 < abs(z - x) = by(blast, hz)
                    zd: abs(z - x) < d = by(blast, hz)
                    q: abs((f(z) - f(x)) / (z - x) - f1(x)) < e = near(z)
                    Q = (f(z) - f(x)) / (z - x)
                    zne: ~(z - x == 0) = by(arith, zp)
                    qe: Q * (z - x) == f(z) - f(x) = by(blast, zne)
                    qlt: Q - f1(x) < e = by(arith, q)
                    qneg: Q < 0 = linarith(qlt)
                    if x <= z:
                        cxz: x in s and z in s and x <= z = by(auto, x in s, zs, x <= z)
                        m1: f(x) <= f(z) = mono
                        lt: x < z = by(arith, zne, x <= z)
                        p: 0 < z - x = linarith(lt)
                        nq: (z - x) * Q < 0 = by(blast, p, qneg)
                        c: Q * (z - x) == (z - x) * Q = ring
                        _: False = linarith(nq, c, qe, m1)
                    else:
                        czx: z in s and x in s and z <= x = by(auto, x in s, zs, ~(x <= z))
                        m2: f(z) <= f(x) = mono
                        p2: 0 < x - z = linarith(~(x <= z))
                        nq2: (x - z) * Q < 0 = by(blast, p2, qneg)
                        c2: Q * (z - x) == -((x - z) * Q) = ring
                        _: False = linarith(nq2, c2, qe, m2)
                    ff: False = auto
                r: 0 <= f1(x) = auto
        k: all(implies(x in s, 0 <= f1(x)) for x in real) = auto
    return by(blast)


@theorem(theory="realseries")
def has_real_derivative_strictly_increasing_imp(a: real, b: real, f: Fn[real, real], f1: Fn[real, real]):
    given(h=all(implies(x in real_closed_interval(a, b), has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b)))) for x in real) and all(implies(x in real_open_interval(a, b), 0 < f1(x)) for x in real) and a < b)
    show(f(a) < f(b))
    hd: all(implies(x in real_closed_interval(a, b), has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b)))) for x in real) = by(blast, h)
    pos: all(implies(x in real_open_interval(a, b), 0 < f1(x)) for x in real) = by(blast, h)
    ab: a < b = by(blast, h)
    mv: any(z in real_open_interval(a, b) and f(b) - f(a) == f1(z) * (b - a) for z in real) = L.real_mvt_simple
    z = choose(mv)
    zo: z in real_open_interval(a, b) = auto
    ze: f(b) - f(a) == f1(z) * (b - a) = auto
    fz: 0 < f1(z) = pos
    n: 0 < b - a = linarith(ab)
    p: 0 < f1(z) * (b - a) = L.real_lt_mul(fz, n)
    return linarith(p, ze)


@theorem(theory="realseries")
def real_convex_on_second_derivative(f: Fn[real, real], f1: Fn[real, real], f2: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), ns=~any(s == {a} for a in real),
          hd=all(implies(x in s, has_real_derivative(f, f1(x), within(atreal(x), s))) for x in real),
          hd2=all(implies(x in s, has_real_derivative(f1, f2(x), within(atreal(x), s))) for x in real))
    show(real_convex_on(f, s) == all(implies(x in s, 0 <= f2(x)) for x in real))
    m: real_convex_on(f, s) == all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real) = L.real_convex_on_derivatives_increasing(hs, hd)
    c: is_realinterval(s) and ~any(s == {a} for a in real) and all(implies(x in s, has_real_derivative(f1, f2(x), within(atreal(x), s))) for x in real) = by(blast, hs, ns, hd2)
    k: all(implies(x in s, 0 <= f2(x)) for x in real) == all(all(implies(x in s and y in s and x <= y, f1(x) <= f1(y)) for y in real) for x in real) = L.has_real_derivative_increasing(c)
    e: all(all(implies(x in s, implies(y in s and x <= y, f1(x) <= f1(y))) for y in real) for x in real) == all(all(implies(x in s and y in s and x <= y, f1(x) <= f1(y)) for y in real) for x in real) = by(blast)
    return by(blast, m, k, e)


@theorem(theory="realseries")
def real_convex_on_asym(f: Fn[real, real], s: Set[real]):
    show(real_convex_on(f, s) == all(all(all(all(implies(x in s, implies(y in s, implies(x < y, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y))))))) for v in real) for u in real) for y in real) for x in real))
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if x < y:
                                    if 0 <= u:
                                        if 0 <= v:
                                            if u + v == 1:
                                                r: f(u * x + v * y) <= u * f(x) + v * f(y) = L.real_convex_onD(cvx, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
    if all(all(all(all(implies(x in s, implies(y in s, implies(x < y, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y))))))) for v in real) for u in real) for y in real) for x in real):
        h: all(all(all(all(implies(x in s, implies(y in s, implies(x < y, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y))))))) for v in real) for u in real) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            if x < y:
                                                r1: f(u * x + v * y) <= u * f(x) + v * f(y) = h(x, y, u, v)
                                            else:
                                                if y < x:
                                                    vu: v + u == 1 = linarith
                                                    a: f(v * y + u * x) <= v * f(y) + u * f(x) = h(y, x, v, u)
                                                    c: v * y + u * x == u * x + v * y = ring
                                                    d: f(v * y + u * x) == f(u * x + v * y) = by(c)
                                                    r2: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(a, d)
                                                else:
                                                    yx: y == x = linarith
                                                    d0: u * x + v * x == (u + v) * x = ring
                                                    d1: (u + v) * x == 1 * x = by(u + v == 1)
                                                    d2: 1 * x == x = ring
                                                    zx: u * x + v * x == x = linarith(d0, d1, d2)
                                                    z: u * x + v * y == x = by(yx, zx)
                                                    f1: f(u * x + v * y) == f(x) = by(z)
                                                    g0: (u + v) * f(x) == 1 * f(x) = by(u + v == 1)
                                                    g1: u * f(x) + v * f(x) == (u + v) * f(x) = ring
                                                    g2: 1 * f(x) == f(x) = ring
                                                    g3: v * f(y) == v * f(x) = by(yx)
                                                    r3: f(u * x + v * y) <= u * f(x) + v * f(y) = linarith(f1, g0, g1, g2, g3)
                                                r4: f(u * x + v * y) <= u * f(x) + v * f(y) = auto
                                            r: f(u * x + v * y) <= u * f(x) + v * f(y) = auto
        cv: real_convex_on(f, s) = L.real_convex_onI
    return auto


@theorem(theory="realseries")
def is_realinterval_limit_point(d: real, s: Set[real], x: real):
    given(hs=is_realinterval(s), ns=~any(s == {a} for a in real), xs=x in s, d0=0 < d)
    show(any(z in s and 0 < abs(z - x) and abs(z - x) < d for z in real))
    if ~any(y in s and ~(y == x) for y in real):
        no: all(~(y in s and ~(y == x)) for y in real) = by(L.not_exists, ~any(y in s and ~(y == x) for y in real))
        for y in real:
            if y in s:
                n1: ~(y in s and ~(y == x)) = no
                e1: y == x = by(blast, n1, y in s)
                m: y in {x} = by(blast, e1)
        for y in real:
            if y in {x}:
                e2: y == x = by(blast, y in {x})
                m2: y in s = by(e2, xs)
        iff1: all((y in s) == (y in {x}) for y in real) = by(blast)
        s1: s <= {x} = L.subsetI
        s2: {x} <= s = L.subsetI
        se: s == {x} = L.subset_antisym(s1, s2)
        ex1: any(s == {a} for a in real) = by(witness=x)
        _: False = by(blast, ns, ex1)
    oth: any(y in s and ~(y == x) for y in real) = auto
    y, hy = choose(oth)
    ys: y in s = by(blast, hy)
    yne: ~(y == x) = by(blast, hy)
    n0: 0 < abs(y - x) = by(arith, yne)
    np: 0 < abs(y - x) + 1 = linarith(n0)
    q0 = d / (abs(y - x) + 1)
    qp: 0 < q0 = by(blast, d0, np)
    one: 0 < 1 = linarith
    tex: any(0 < t and t < 1 and t < q0 for t in real) = L.real_down2(one, qp)
    t, ht = choose(tex)
    t0: 0 < t = by(blast, ht)
    t1: t < 1 = by(blast, ht)
    tq: t < q0 = by(blast, ht)
    qd: q0 * (abs(y - x) + 1) == d = by(blast, np)
    tqle: t <= q0 = linarith(tq)
    npo: 0 <= abs(y - x) + 1 = linarith(np)
    m1: (abs(y - x) + 1) * t <= (abs(y - x) + 1) * q0 = L.real_le_lmul(npo, tqle)
    m2: (abs(y - x) + 1) * t == t * abs(y - x) + t = ring
    m3: (abs(y - x) + 1) * q0 == q0 * (abs(y - x) + 1) = ring
    td: t * abs(y - x) < d = linarith(m1, m2, m3, qd, t0)
    w0: 0 <= 1 - t = linarith(t1)
    tw: 0 <= t = linarith(t0)
    wv: 1 - t + t == 1 = ring
    z = (1 - t) * x + t * y
    zs: z in s = L.real_convex_comb_in(hs, xs, ys, w0, tw, wv)
    zx: z - x == t * (y - x) = ring
    at: abs(t) == t = by(arith, tw)
    ab: abs(t * (y - x)) == abs(t) * abs(y - x) = L.real_abs_mul
    az: abs(z - x) == t * abs(y - x) = by(zx, ab, at)
    tpos: 0 < t * abs(y - x) = L.real_lt_mul(t0, n0)
    zp: 0 < abs(z - x) = linarith(az, tpos)
    zd: abs(z - x) < d = linarith(az, td)
    res: z in s and 0 < abs(z - x) and abs(z - x) < d = by(auto, zs, zp, zd)
    return by(witness=z)


# Continuity, midpoint convexity, powers and reciprocals; monotonicity of continuous functions.

NEW += [
    ("open_real_interval_subset_real_segment", {"name": "real_interval_between", "ty": "thm",
                               "vars": {"a": "real", "b": "real", "s": "real set", "t": "real"},
                               "prop": "is_realinterval s ⟶ a ∈ s ⟶ b ∈ s ⟶ a ≤ t ⟶ t ≤ b ⟶ t ∈ s"}),
    ("real_interval_between", {"name": "real_injective_between", "ty": "thm",
                               "vars": {"a": "real", "b": "real", "c": "real", "f": "real ⇒ real", "s": "real set"},
                               "prop": "real_continuous_on f s ⟶ is_realinterval s ⟶ (∀x. ∀y. x ∈ s ⟶ y ∈ s ⟶ f x = f y ⟶ x = y) ⟶ a ∈ s ⟶ c ∈ s ⟶ a < b ⟶ b < c ⟶ f a < f b ∧ f b < f c ∨ f c < f b ∧ f b < f a"}),
    ("real_injective_between", {"name": "real_injective_extend", "ty": "thm",
                                "vars": {"a": "real", "b": "real", "f": "real ⇒ real", "p": "real", "q": "real", "s": "real set"},
                                "prop": "real_continuous_on f s ⟶ is_realinterval s ⟶ (∀x. ∀y. x ∈ s ⟶ y ∈ s ⟶ f x = f y ⟶ x = y) ⟶ p ∈ s ⟶ q ∈ s ⟶ p ≤ a ⟶ a < b ⟶ b ≤ q ⟶ f a < f b ⟷ f p < f q"}),
    ("real_convex_on_imp_jensen", {"name": "real_convex_lipschitz_step", "ty": "thm",
                                   "vars": {"M": "real", "a": "real", "b": "real", "f": "real ⇒ real", "s": "real set", "t": "real", "x": "real", "y": "real"},
                                   "prop": "real_convex_on f s ⟶ a ∈ s ⟶ b ∈ s ⟶ x ∈ s ⟶ y ∈ s ⟶ b = 2 * x - a ⟶ 0 ≤ t ⟶ t ≤ 1 ⟶ y = (1 - t) * x + t * a ⟶ f a - f x ≤ M ⟶ f b - f x ≤ M ⟶ abs (f y - f x) ≤ t * M"}),
]


@theorem(theory="realseries")
def real_interval_between(a: real, b: real, s: Set[real], t: real):
    given(hs=is_realinterval(s), ha=a in s, hb=b in s, at=a <= t, tb=t <= b)
    show(t in s)
    hs1: all(all(all(implies(p in s, implies(q in s, implies(p <= c, implies(c <= q, c in s)))) for c in real) for q in real) for p in real) = by(L.is_realinterval_def, hs)
    return by(hs1, ha, hb, at, tb)


@theorem(theory="realseries")
def real_injective_between(a: real, b: real, c: real, f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hs=is_realinterval(s),
          inj=all(all(implies(x in s, implies(y in s, implies(f(x) == f(y), x == y))) for y in real) for x in real),
          ha=a in s, hc=c in s, ab=a < b, bc=b < c)
    show((f(a) < f(b) and f(b) < f(c)) or (f(c) < f(b) and f(b) < f(a)))
    al: a <= b = linarith(ab)
    bl: b <= c = linarith(bc)
    hb: b in s = L.real_interval_between(hs, ha, hc, al, bl)
    for p in real:
        for q in real:
            if p in s:
                if q in s:
                    for t in real:
                        if t in real_closed_interval(p, q):
                            tb: p <= t and t <= q = by(L.in_real_closed_interval, t in real_closed_interval(p, q))
                            t1: p <= t = L.conjD1(tb)
                            t2: t <= q = L.conjD2(tb)
                            ts: t in s = L.real_interval_between(hs, p in s, q in s, t1, t2)
                    sub: real_closed_interval(p, q) <= s = L.subsetI
                    cpq: real_continuous_on(f, real_closed_interval(p, q)) = L.real_continuous_on_subset(hf, sub)
    cont: all(implies(p in s, implies(q in s, real_continuous_on(f, real_closed_interval(p, q)))) for p in real for q in real) = auto
    cab: real_continuous_on(f, real_closed_interval(a, b)) = by(cont, ha, hb)
    cbc: real_continuous_on(f, real_closed_interval(b, c)) = by(cont, hb, hc)
    if f(a) == f(b):
        e1: a == b = by(inj, ha, hb, f(a) == f(b))
        _: False = linarith(e1, ab)
    nab: ~(f(a) == f(b)) = auto
    if f(b) == f(c):
        e2: b == c = by(inj, hb, hc, f(b) == f(c))
        _: False = linarith(e2, bc)
    nbc: ~(f(b) == f(c)) = auto
    if f(a) < f(b):
        if ~(f(b) < f(c)):
            cb: f(c) < f(b) = by(arith, ~(f(b) < f(c)), nbc)
            m = max(f(a), f(c))
            v = (m + f(b)) / 2
            mlt: m < f(b) = by(arith, f(a) < f(b), cb)
            am: f(a) <= m = arith
            cm: f(c) <= m = arith
            v1: f(a) <= v = linarith(am, mlt)
            v2: v <= f(b) = linarith(mlt)
            v3: f(c) <= v = linarith(cm, mlt)
            vb: v < f(b) = linarith(mlt)
            p1: any(z in real_closed_interval(a, b) and f(z) == v for z in real) = L.real_ivt_increasing(al, cab, v1, v2)
            p2: any(z in real_closed_interval(b, c) and f(z) == v for z in real) = L.real_ivt_decreasing(bl, cbc, v3, v2)
            z, hz = choose(p1)
            w, hw = choose(p2)
            zi: z in real_closed_interval(a, b) = by(blast, hz)
            fz: f(z) == v = by(blast, hz)
            wi: w in real_closed_interval(b, c) = by(blast, hw)
            fw: f(w) == v = by(blast, hw)
            zb: a <= z and z <= b = by(L.in_real_closed_interval, zi)
            wb: b <= w and w <= c = by(L.in_real_closed_interval, wi)
            z1: a <= z = L.conjD1(zb)
            z2: z <= b = L.conjD2(zb)
            w1: b <= w = L.conjD1(wb)
            w2: w <= c = L.conjD2(wb)
            zs: z in s = L.real_interval_between(hs, ha, hb, z1, z2)
            ws: w in s = L.real_interval_between(hs, hb, hc, w1, w2)
            fe: f(z) == f(w) = by(fz, fw)
            zw: z == w = by(inj, zs, ws, fe)
            zeq: z == b = linarith(zw, z2, w1)
            fb: f(z) == f(b) = by(zeq)
            _: False = linarith(fb, fz, vb)
        bc1: f(b) < f(c) = auto
        r1: (f(a) < f(b) and f(b) < f(c)) or (f(c) < f(b) and f(b) < f(a)) = by(blast, f(a) < f(b), bc1)
    else:
        ba: f(b) < f(a) = by(arith, ~(f(a) < f(b)), nab)
        if ~(f(c) < f(b)):
            bc2: f(b) < f(c) = by(arith, ~(f(c) < f(b)), nbc)
            m = min(f(a), f(c))
            v = (m + f(b)) / 2
            mlt: f(b) < m = by(arith, ba, bc2)
            am: m <= f(a) = arith
            cm: m <= f(c) = arith
            v1: v <= f(a) = linarith(am, mlt)
            v2: f(b) <= v = linarith(mlt)
            v3: v <= f(c) = linarith(cm, mlt)
            vb: f(b) < v = linarith(mlt)
            p1: any(z in real_closed_interval(a, b) and f(z) == v for z in real) = L.real_ivt_decreasing(al, cab, v2, v1)
            p2: any(z in real_closed_interval(b, c) and f(z) == v for z in real) = L.real_ivt_increasing(bl, cbc, v2, v3)
            z, hz = choose(p1)
            w, hw = choose(p2)
            zi: z in real_closed_interval(a, b) = by(blast, hz)
            fz: f(z) == v = by(blast, hz)
            wi: w in real_closed_interval(b, c) = by(blast, hw)
            fw: f(w) == v = by(blast, hw)
            zb: a <= z and z <= b = by(L.in_real_closed_interval, zi)
            wb: b <= w and w <= c = by(L.in_real_closed_interval, wi)
            z1: a <= z = L.conjD1(zb)
            z2: z <= b = L.conjD2(zb)
            w1: b <= w = L.conjD1(wb)
            w2: w <= c = L.conjD2(wb)
            zs: z in s = L.real_interval_between(hs, ha, hb, z1, z2)
            ws: w in s = L.real_interval_between(hs, hb, hc, w1, w2)
            fe: f(z) == f(w) = by(fz, fw)
            zw: z == w = by(inj, zs, ws, fe)
            zeq: z == b = linarith(zw, z2, w1)
            fb: f(z) == f(b) = by(zeq)
            _: False = linarith(fb, fz, vb)
        cb1: f(c) < f(b) = auto
        r2: (f(a) < f(b) and f(b) < f(c)) or (f(c) < f(b) and f(b) < f(a)) = by(blast, ba, cb1)
    return auto


@theorem(theory="realseries")
def real_injective_extend(a: real, b: real, f: Fn[real, real], p: real, q: real, s: Set[real]):
    given(hf=real_continuous_on(f, s), hs=is_realinterval(s),
          inj=all(all(implies(x in s, implies(y in s, implies(f(x) == f(y), x == y))) for y in real) for x in real),
          hp=p in s, hq=q in s, pa=p <= a, ab=a < b, bq=b <= q)
    show((f(a) < f(b)) == (f(p) < f(q)))
    aq: a <= q = linarith(ab, bq)
    ha: a in s = L.real_interval_between(hs, hp, hq, pa, aq)
    pb: p <= b = linarith(pa, ab)
    hb: b in s = L.real_interval_between(hs, hp, hq, pb, bq)
    pblt: p < b = linarith(pa, ab)
    if p < a:
        k: (f(p) < f(a) and f(a) < f(b)) or (f(b) < f(a) and f(a) < f(p)) = L.real_injective_between(hf, hs, inj, hp, hb, p < a, ab)
        t1: (f(a) < f(b)) == (f(p) < f(b)) = by(arith, k)
    else:
        e: p == a = linarith(pa, ~(p < a))
        t2: (f(a) < f(b)) == (f(p) < f(b)) = by(e)
    s1: (f(a) < f(b)) == (f(p) < f(b)) = auto
    if b < q:
        k2: (f(p) < f(b) and f(b) < f(q)) or (f(q) < f(b) and f(b) < f(p)) = L.real_injective_between(hf, hs, inj, hp, hq, pblt, b < q)
        t3: (f(p) < f(b)) == (f(p) < f(q)) = by(arith, k2)
    else:
        e2: b == q = linarith(bq, ~(b < q))
        t4: (f(p) < f(b)) == (f(p) < f(q)) = by(e2)
    s2: (f(p) < f(b)) == (f(p) < f(q)) = auto
    return by(s1, s2)


@theorem(theory="realseries")
def real_continuous_injective_iff_monotonic(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hs=is_realinterval(s))
    show(all(all(implies(x in s, implies(y in s, implies(f(x) == f(y), x == y))) for y in real) for x in real) == (all(all(implies(x in s, implies(y in s, implies(x < y, f(x) < f(y)))) for y in real) for x in real) or all(all(implies(x in s, implies(y in s, implies(x < y, f(y) < f(x)))) for y in real) for x in real)))
    if all(all(implies(x in s, implies(y in s, implies(f(x) == f(y), x == y))) for y in real) for x in real):
        inj: all(all(implies(x in s, implies(y in s, implies(f(x) == f(y), x == y))) for y in real) for x in real) = auto
        if ~(all(all(implies(x in s, implies(y in s, implies(x < y, f(x) < f(y)))) for y in real) for x in real) or all(all(implies(x in s, implies(y in s, implies(x < y, f(y) < f(x)))) for y in real) for x in real)):
            nu: ~all(all(implies(x in s, implies(y in s, implies(x < y, f(x) < f(y)))) for y in real) for x in real) = by(blast)
            nd: ~all(all(implies(x in s, implies(y in s, implies(x < y, f(y) < f(x)))) for y in real) for x in real) = by(blast)
            a1: any(any(a in s and b in s and a < b and ~(f(a) < f(b)) for b in real) for a in real) = by(blast, nu)
            a2: any(any(c in s and d in s and c < d and ~(f(d) < f(c)) for d in real) for c in real) = by(blast, nd)
            a, ha = choose(a1)
            b, hb = choose(ha)
            c, hc = choose(a2)
            d, hd = choose(hc)
            as1: a in s = by(blast, hb)
            bs: b in s = by(blast, hb)
            ab: a < b = by(blast, hb)
            nab: ~(f(a) < f(b)) = by(blast, hb)
            cs: c in s = by(blast, hd)
            ds: d in s = by(blast, hd)
            cd: c < d = by(blast, hd)
            ncd: ~(f(d) < f(c)) = by(blast, hd)
            p = min(a, c)
            q = max(b, d)
            if a <= c:
                e1: p == a = arith
                m1: p in s = by(e1, as1)
            else:
                e2: p == c = arith
                m2: p in s = by(e2, cs)
            ps: p in s = auto
            if b <= d:
                e3: q == d = arith
                m3: q in s = by(e3, ds)
            else:
                e4: q == b = arith
                m4: q in s = by(e4, bs)
            qs: q in s = auto
            pa: p <= a = arith
            pc: p <= c = arith
            bq: b <= q = arith
            dq: d <= q = arith
            e5: (f(a) < f(b)) == (f(p) < f(q)) = L.real_injective_extend(hf, hs, inj, ps, qs, pa, ab, bq)
            e6: (f(c) < f(d)) == (f(p) < f(q)) = L.real_injective_extend(hf, hs, inj, ps, qs, pc, cd, dq)
            if f(c) == f(d):
                e7: c == d = by(inj, cs, ds, f(c) == f(d))
                _: False = linarith(e7, cd)
            cd2: f(c) < f(d) = by(arith, ncd, ~(f(c) == f(d)))
            ab2: f(a) < f(b) = by(e5, e6, cd2)
            _: False = by(blast, ab2, nab)
        r: all(all(implies(x in s, implies(y in s, implies(x < y, f(x) < f(y)))) for y in real) for x in real) or all(all(implies(x in s, implies(y in s, implies(x < y, f(y) < f(x)))) for y in real) for x in real) = auto
    if all(all(implies(x in s, implies(y in s, implies(x < y, f(x) < f(y)))) for y in real) for x in real) or all(all(implies(x in s, implies(y in s, implies(x < y, f(y) < f(x)))) for y in real) for x in real):
        um: all(all(implies(x in s, implies(y in s, implies(x < y, f(x) < f(y)))) for y in real) for x in real) or all(all(implies(x in s, implies(y in s, implies(x < y, f(y) < f(x)))) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                if x in s:
                    if y in s:
                        if f(x) == f(y):
                            if ~(x == y):
                                if x < y:
                                    k: f(x) < f(y) or f(y) < f(x) = by(blast, um, x in s, y in s, x < y)
                                    _: False = by(arith, k, f(x) == f(y))
                                else:
                                    yx: y < x = by(arith, ~(x < y), ~(x == y))
                                    k2: f(y) < f(x) or f(x) < f(y) = by(blast, um, x in s, y in s, yx)
                                    _: False = by(arith, k2, f(x) == f(y))
                            r2: x == y = auto
        r3: all(all(implies(x in s, implies(y in s, implies(f(x) == f(y), x == y))) for y in real) for x in real) = auto
    return by(blast)


@theorem(theory="realseries")
def floor_continuous_monotone_floor(f: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), hf=real_continuous_on(f, s),
          h=all(all(implies(x in s, implies(y in s, implies(x <= y, f(x) <= f(y)))) for y in real) for x in real) and all(implies(x in s, implies(integer(f(x)), integer(x))) for x in real))
    show(all(implies(floor(x) in s, implies(x in s, floor(f(floor(x))) == floor(f(x)))) for x in real))
    mono: all(all(implies(x in s, implies(y in s, implies(x <= y, f(x) <= f(y)))) for y in real) for x in real) = by(blast, h)
    ints: all(implies(x in s, implies(integer(f(x)), integer(x))) for x in real) = by(blast, h)
    for x in real:
        if floor(x) in s:
            if x in s:
                sp: integer(floor(x)) and floor(x) <= x and x < floor(x) + 1 = L.floor
                fi: integer(floor(x)) = by(blast, sp)
                fl: floor(x) <= x = by(blast, sp)
                fu: x < floor(x) + 1 = by(blast, sp)
                le: f(floor(x)) <= f(x) = mono(floor(x), x)
                m1: floor(f(floor(x))) <= floor(f(x)) = L.floor_mono
                n = floor(f(x))
                spn: integer(floor(f(x))) and floor(f(x)) <= f(x) and f(x) < floor(f(x)) + 1 = L.floor
                ni: integer(n) = by(blast, spn)
                nl: n <= f(x) = by(blast, spn)
                if ~(floor(f(floor(x))) == floor(f(x))):
                    lt: floor(f(floor(x))) < n = by(arith, m1, ~(floor(f(floor(x))) == floor(f(x))))
                    q: (n <= floor(f(floor(x)))) == (n <= f(floor(x))) = L.real_le_floor(ni)
                    lt2: f(floor(x)) < n = by(arith, q, lt)
                    lo: f(floor(x)) <= n = linarith(lt2)
                    for t in real:
                        if t in real_closed_interval(floor(x), x):
                            tb: floor(x) <= t and t <= x = by(L.in_real_closed_interval, t in real_closed_interval(floor(x), x))
                            t1: floor(x) <= t = L.conjD1(tb)
                            t2: t <= x = L.conjD2(tb)
                            ts: t in s = L.real_interval_between(hs, floor(x) in s, x in s, t1, t2)
                    sub: real_closed_interval(floor(x), x) <= s = L.subsetI
                    cs: real_continuous_on(f, real_closed_interval(floor(x), x)) = L.real_continuous_on_subset(hf, sub)
                    iv: any(c in real_closed_interval(floor(x), x) and f(c) == n for c in real) = L.real_ivt_increasing(fl, cs, lo, nl)
                    c, hc = choose(iv)
                    ci: c in real_closed_interval(floor(x), x) = by(blast, hc)
                    fc: f(c) == n = by(blast, hc)
                    cb: floor(x) <= c and c <= x = by(L.in_real_closed_interval, ci)
                    c1: floor(x) <= c = L.conjD1(cb)
                    c2: c <= x = L.conjD2(cb)
                    cin: c in s = L.real_interval_between(hs, floor(x) in s, x in s, c1, c2)
                    ifc: integer(f(c)) = by(fc, ni)
                    ic: integer(c) = ints(c)
                    cu: c < floor(x) + 1 = linarith(c2, fu)
                    u: integer(floor(x)) and floor(x) <= c and c < floor(x) + 1 = by(auto, fi, c1, cu)
                    u2: integer(c) and c <= c and c < c + 1 = by(auto, ic)
                    e1: floor(c) == floor(x) = L.floor_eqI(fi, c1, cu)
                    e2: floor(c) == c = L.real_floor_refl(ic)
                    ce: c == floor(x) = linarith(e1, e2)
                    fe: f(c) == f(floor(x)) = by(ce)
                    _: False = linarith(fe, fc, lt2)
                r: floor(f(floor(x))) == floor(f(x)) = auto
    return auto


@theorem(theory="realseries")
def real_convex_lipschitz_step(M: real, a: real, b: real, f: Fn[real, real], s: Set[real], t: real, x: real, y: real):
    given(hf=real_convex_on(f, s), ha=a in s, hb=b in s, hx=x in s, hy=y in s, eb=b == 2 * x - a,
          t0=0 <= t, t1=t <= 1, ey=y == (1 - t) * x + t * a, Ma=f(a) - f(x) <= M, Mb=f(b) - f(x) <= M)
    show(abs(f(y) - f(x)) <= t * M)
    w0: 0 <= 1 - t = linarith(t1)
    wv: 1 - t + t == 1 = ring
    c1: f((1 - t) * x + t * a) <= (1 - t) * f(x) + t * f(a) = L.real_convex_onD(hf, hx, ha, w0, t0, wv)
    fy: f(y) == f((1 - t) * x + t * a) = by(ey)
    r1: (1 - t) * f(x) + t * f(a) == f(x) + t * (f(a) - f(x)) = ring
    m1: t * (f(a) - f(x)) <= t * M = L.real_le_lmul(t0, Ma)
    up: f(y) - f(x) <= t * M = linarith(c1, fy, r1, m1)
    pos: 0 < 1 + t = linarith(t0)
    w = real_inverse(1 + t)
    wi: w * (1 + t) == 1 = by(blast, pos)
    w00: 0 <= w = by(blast, pos)
    v00: 0 <= t * w = L.real_le_mul(t0, w00)
    vv1: w + t * w == w * (1 + t) = ring
    vv: w + t * w == 1 = by(vv1, wi)
    k1: w * y + (t * w) * b == w * (y + t * b) = ring
    k2: y + t * b == (1 - t) * x + t * a + t * (2 * x - a) = by(ey, eb)
    k3: (1 - t) * x + t * a + t * (2 * x - a) == (1 + t) * x = ring
    k4: y + t * b == (1 + t) * x = by(k2, k3)
    k5: w * (y + t * b) == w * ((1 + t) * x) = by(k4)
    k6: w * ((1 + t) * x) == (w * (1 + t)) * x = ring
    k7: (w * (1 + t)) * x == 1 * x = by(wi)
    k8: 1 * x == x = ring
    xr: w * y + (t * w) * b == x = by(k1, k5, k6, k7, k8)
    c2: f(w * y + (t * w) * b) <= w * f(y) + (t * w) * f(b) = L.real_convex_onD(hf, hy, hb, w00, v00, vv)
    fx: f(x) == f(w * y + (t * w) * b) = by(xr)
    le: f(x) <= w * f(y) + (t * w) * f(b) = linarith(c2, fx)
    pl: 0 <= 1 + t = linarith(pos)
    m2: (1 + t) * f(x) <= (1 + t) * (w * f(y) + (t * w) * f(b)) = L.real_le_lmul(pl, le)
    r2: (1 + t) * (w * f(y) + (t * w) * f(b)) == (w * (1 + t)) * (f(y) + t * f(b)) = ring
    r3: (w * (1 + t)) * (f(y) + t * f(b)) == 1 * (f(y) + t * f(b)) = by(wi)
    r4: 1 * (f(y) + t * f(b)) == f(y) + t * f(b) = ring
    r5: (1 + t) * f(x) == f(x) + t * f(x) = ring
    m3: t * (f(b) - f(x)) <= t * M = L.real_le_lmul(t0, Mb)
    r6: t * (f(b) - f(x)) == t * f(b) - t * f(x) = ring
    lo: f(x) - f(y) <= t * M = linarith(m2, r2, r3, r4, r5, m3, r6)
    return by(arith, up, lo)


@theorem(theory="realseries")
def real_convex_on_continuous(f: Fn[real, real], s: Set[real]):
    given(op=real_open(s), hf=real_convex_on(f, s))
    show(real_continuous_on(f, s))
    od: all(implies(p in s, any(0 < e and all(implies(abs(q - p) < e, q in s) for q in real) for e in real)) for p in real) = by(L.real_open_def, op)
    for x in real:
        if x in s:
            for e in real:
                if 0 < e:
                    ex: any(0 < r and all(implies(abs(q - x) < r, q in s) for q in real) for r in real) = od
                    r, hr = choose(ex)
                    r0: 0 < r = L.conjD1(hr)
                    near: all(implies(abs(q - x) < r, q in s) for q in real) = L.conjD2(hr)
                    h = r / 2
                    h0: 0 < h = linarith(r0)
                    a = x + h
                    b = x - h
                    da: abs(a - x) < r = by(arith, r0)
                    db: abs(b - x) < r = by(arith, r0)
                    ain: a in s = near
                    bin: b in s = near(b)
                    M = abs(f(a) - f(x)) + abs(f(b) - f(x)) + 1
                    p1: 0 <= abs(f(a) - f(x)) = L.real_abs_pos
                    p2: 0 <= abs(f(b) - f(x)) = L.real_abs_pos
                    M0: 0 < M = linarith(p1, p2)
                    Ma: f(a) - f(x) <= M = by(arith, p2)
                    Mb: f(b) - f(x) <= M = by(arith, p1)
                    q = e * h / M
                    q0: 0 < q = by(blast, 0 < e, h0, M0)
                    dex: any(0 < d and d < h and d < q for d in real) = L.real_down2(h0, q0)
                    d, hd = choose(dex)
                    d0: 0 < d = by(blast, hd)
                    dh: d < h = by(blast, hd)
                    dq: d < q = by(blast, hd)
                    for y in real:
                        if y in s and abs(y - x) < d:
                            ys: y in s = by(blast)
                            yd: abs(y - x) < d = by(blast)
                            t = abs(y - x) / h
                            ay: 0 <= abs(y - x) = L.real_abs_pos
                            t0: 0 <= t = by(blast, ay, h0)
                            th: t * h == abs(y - x) = by(blast, h0)
                            tl0: abs(y - x) <= h = linarith(yd, dh)
                            tl1: t * h <= 1 * h = linarith(th, tl0)
                            t1: t <= 1 = L.real_le_rcancel_imp(h0, tl1)
                            if x <= y:
                                av: abs(y - x) == y - x = by(arith, x <= y)
                                c0: (1 - t) * x + t * a == x + t * h = ring
                                ey: y == (1 - t) * x + t * a = linarith(c0, th, av)
                                eb: b == 2 * x - a = ring
                                k1: abs(f(y) - f(x)) <= t * M = L.real_convex_lipschitz_step(hf, ain, bin, x in s, ys, eb, t0, t1, ey, Ma, Mb)
                            else:
                                av2: abs(y - x) == x - y = by(arith, ~(x <= y))
                                c02: (1 - t) * x + t * b == x - t * h = ring
                                ey2: y == (1 - t) * x + t * b = linarith(c02, th, av2)
                                ea: a == 2 * x - b = ring
                                k2: abs(f(y) - f(x)) <= t * M = L.real_convex_lipschitz_step(hf, bin, ain, x in s, ys, ea, t0, t1, ey2, Mb, Ma)
                            k: abs(f(y) - f(x)) <= t * M = auto
                            qM: q * M == e * h = by(blast, M0)
                            yq: abs(y - x) < q = linarith(yd, dq)
                            m1: M * abs(y - x) < M * q = by(blast, M0, yq)
                            m2a: (t * M) * h == M * (t * h) = ring
                            m2b: M * (t * h) == M * abs(y - x) = by(th)
                            m2: (t * M) * h == M * abs(y - x) = by(m2a, m2b)
                            m3a: M * q == q * M = ring
                            m3: M * q == e * h = by(m3a, qM)
                            m4: (t * M) * h < e * h = linarith(m1, m2, m3)
                            m5: t * M < e = by(blast, m4, h0)
                            res: abs(f(y) - f(x)) < e = linarith(k, m5)
                    w: any(0 < d and all(implies(y in s and abs(y - x) < d, abs(f(y) - f(x)) < e) for y in real) for d in real) = by(witness=d)
    return by(L.real_continuous_on_def, auto)


@theorem(theory="realseries")
def real_convex_on_real_inv(s: Set[real]):
    given(hs=s <= {x for x in real if 0 < x})
    show(real_convex_on(real_inverse, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xm: x in {x for x in real if 0 < x} = L.subsetE(hs)
                                        ym: y in {x for x in real if 0 < x} = L.subsetE(hs)
                                        x0: 0 < x = by(L.member_collect, xm)
                                        y0: 0 < y = by(L.member_collect, ym)
                                        z = u * x + v * y
                                        if x <= y:
                                            a1: 0 <= y - x = linarith
                                            b1: v * 0 <= v * (y - x) = L.real_le_lmul(0 <= v, a1)
                                            b0: v * 0 == 0 = ring
                                            e0: u * x + v * x == (u + v) * x = ring
                                            e1: (u + v) * x == 1 * x = by(u + v == 1)
                                            e2: 1 * x == x = ring
                                            e3: u * x + v * y == u * x + v * x + v * (y - x) = ring
                                            zp1: 0 < z = linarith(b1, b0, e0, e1, e2, e3, x0)
                                        else:
                                            a2: 0 <= x - y = linarith
                                            b2: u * 0 <= u * (x - y) = L.real_le_lmul(0 <= u, a2)
                                            b02: u * 0 == 0 = ring
                                            f0: u * y + v * y == (u + v) * y = ring
                                            f1: (u + v) * y == 1 * y = by(u + v == 1)
                                            f2: 1 * y == y = ring
                                            f3: u * x + v * y == u * y + v * y + u * (x - y) = ring
                                            zp2: 0 < z = linarith(b2, b02, f0, f1, f2, f3, y0)
                                        zp: 0 < z = auto
                                        ix = real_inverse(x)
                                        iy = real_inverse(y)
                                        iz = real_inverse(z)
                                        px: ix * x == 1 = by(blast, x0)
                                        py: iy * y == 1 = by(blast, y0)
                                        pz: iz * z == 1 = by(blast, zp)
                                        ix0: 0 <= ix = by(blast, x0)
                                        iy0: 0 <= iy = by(blast, y0)
                                        iz0: 0 <= iz = by(blast, zp)
                                        sq: 0 <= (x - y) * (x - y) = L.real_le_square
                                        uv: 0 <= u * v = L.real_le_mul(0 <= u, 0 <= v)
                                        big: 0 <= (u * v) * ((x - y) * (x - y)) = L.real_le_mul(uv, sq)
                                        i1: (u * y + v * x) * (u * x + v * y) - (u + v) * (u + v) * (x * y) == (u * v) * ((x - y) * (x - y)) = ring
                                        i2: (u + v) * (u + v) * (x * y) == 1 * 1 * (x * y) = by(u + v == 1)
                                        i3: 1 * 1 * (x * y) == x * y = ring
                                        i4: (u * y + v * x) * (u * x + v * y) - x * y == (u * v) * ((x - y) * (x - y)) = linarith(i1, i2, i3)
                                        le: x * y <= (u * y + v * x) * z = linarith(i4, big)
                                        k0: 0 <= ix * iy = L.real_le_mul(ix0, iy0)
                                        k: 0 <= ix * iy * iz = L.real_le_mul(k0, iz0)
                                        m: (ix * iy * iz) * (x * y) <= (ix * iy * iz) * ((u * y + v * x) * z) = L.real_le_lmul(k, le)
                                        l1: (ix * iy * iz) * (x * y) == (ix * x) * (iy * y) * iz = ring
                                        l2: (ix * x) * (iy * y) * iz == 1 * 1 * iz = by(px, py)
                                        l3: 1 * 1 * iz == iz = ring
                                        r1: (ix * iy * iz) * ((u * y + v * x) * z) == (iz * z) * (u * ix * (iy * y) + v * iy * (ix * x)) = ring
                                        r2: (iz * z) * (u * ix * (iy * y) + v * iy * (ix * x)) == 1 * (u * ix * 1 + v * iy * 1) = by(pz, py, px)
                                        r3: 1 * (u * ix * 1 + v * iy * 1) == u * ix + v * iy = ring
                                        res: iz <= u * ix + v * iy = linarith(m, l1, l2, l3, r1, r2, r3)
    return L.real_convex_onI


@theorem(theory="realseries")
def real_convex_on_jensen(f: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s))
    show(real_convex_on(f, s) == all(implies(all(implies(1 <= i, implies(i <= k, 0 < u(i) and x(i) in s)) for i in nat), implies(sum(nat_interval(1, k), u) == 1, f(sum(nat_interval(1, k), lambda i: u(i) * x(i))) <= sum(nat_interval(1, k), lambda i: u(i) * f(x(i))))) for k in nat for u in Fn[nat, real] for x in Fn[nat, real]))
    if real_convex_on(f, s):
        cvx: real_convex_on(f, s) = auto
        for k in nat:
            for u in Fn[nat, real]:
                for x in Fn[nat, real]:
                    if all(implies(1 <= i, implies(i <= k, 0 < u(i) and x(i) in s)) for i in nat):
                        if sum(nat_interval(1, k), u) == 1:
                            h: all(implies(1 <= i, implies(i <= k, 0 < u(i) and x(i) in s)) for i in nat) = auto
                            su: sum(nat_interval(1, k), u) == 1 = auto
                            for i in nat:
                                if i in nat_interval(1, k):
                                    ib: 1 <= i and i <= k = by(L.member_natseg, i in nat_interval(1, k))
                                    i1: 1 <= i = L.conjD1(ib)
                                    i2: i <= k = L.conjD2(ib)
                                    p: 0 < u(i) and x(i) in s = h
                                    p1: 0 < u(i) = L.conjD1(p)
                                    p2: x(i) in s = L.conjD2(p)
                                    p3: 0 <= u(i) = linarith(p1)
                                    p4: 0 <= u(i) and x(i) in s = by(auto, p3, p2)
                            all2: all(implies(i in nat_interval(1, k), 0 <= u(i) and x(i) in s) for i in nat) = auto
                            fin: finite(nat_interval(1, k)) = L.finite_natseg
                            r: f(sum(nat_interval(1, k), lambda i: u(i) * x(i))) <= sum(nat_interval(1, k), lambda i: u(i) * f(x(i))) = L.real_convex_on_imp_jensen(cvx, hs, fin, all2, su)
    if all(implies(all(implies(1 <= i, implies(i <= k, 0 < u(i) and x(i) in s)) for i in nat), implies(sum(nat_interval(1, k), u) == 1, f(sum(nat_interval(1, k), lambda i: u(i) * x(i))) <= sum(nat_interval(1, k), lambda i: u(i) * f(x(i))))) for k in nat for u in Fn[nat, real] for x in Fn[nat, real]):
        j: all(implies(all(implies(1 <= i, implies(i <= k, 0 < u(i) and x(i) in s)) for i in nat), implies(sum(nat_interval(1, k), u) == 1, f(sum(nat_interval(1, k), lambda i: u(i) * x(i))) <= sum(nat_interval(1, k), lambda i: u(i) * f(x(i))))) for k in nat for u in Fn[nat, real] for x in Fn[nat, real]) = auto
        for p in real:
            for q in real:
                for a in real:
                    for b in real:
                        if p in s:
                            if q in s:
                                if 0 <= a:
                                    if 0 <= b:
                                        if a + b == 1:
                                            if a == 0:
                                                b1: b == 1 = linarith(a + b == 1, a == 0)
                                                z1: a * p == 0 * p = by(a == 0)
                                                z2: b * q == 1 * q = by(b1)
                                                z3: 0 * p + 1 * q == q = ring
                                                e1: a * p + b * q == q = linarith(z1, z2, z3)
                                                w1: a * f(p) == 0 * f(p) = by(a == 0)
                                                w2: b * f(q) == 1 * f(q) = by(b1)
                                                w3: 0 * f(p) + 1 * f(q) == f(q) = ring
                                                fe: f(a * p + b * q) == f(q) = by(e1)
                                                r1: f(a * p + b * q) <= a * f(p) + b * f(q) = linarith(fe, w1, w2, w3)
                                            else:
                                                if b == 0:
                                                    a1: a == 1 = linarith(a + b == 1, b == 0)
                                                    y1: b * q == 0 * q = by(b == 0)
                                                    y2: a * p == 1 * p = by(a1)
                                                    y3: 1 * p + 0 * q == p = ring
                                                    e2: a * p + b * q == p = linarith(y1, y2, y3)
                                                    v1: b * f(q) == 0 * f(q) = by(b == 0)
                                                    v2: a * f(p) == 1 * f(p) = by(a1)
                                                    v3: 1 * f(p) + 0 * f(q) == f(p) = ring
                                                    fe2: f(a * p + b * q) == f(p) = by(e2)
                                                    r2: f(a * p + b * q) <= a * f(p) + b * f(q) = linarith(fe2, v1, v2, v3)
                                                else:
                                                    a0: 0 < a = by(arith, 0 <= a, ~(a == 0))
                                                    b0: 0 < b = by(arith, 0 <= b, ~(b == 0))
                                                    uu = Fn[nat, real](lambda i: IF(i == 1, a, b))
                                                    xx = Fn[nat, real](lambda i: IF(i == 1, p, q))
                                                    n21: ~(nat(2) == 1) = auto
                                                    u1: uu(1) == a = by(L.if_P, auto)
                                                    x1: xx(1) == p = by(L.if_P, auto)
                                                    u2: uu(2) == b = by(L.if_not_P, n21)
                                                    x2: xx(2) == q = by(L.if_not_P, n21)
                                                    two: nat(1) + 1 == 2 = auto
                                                    le12: nat(1) <= 2 = auto
                                                    for g in Fn[nat, real]:
                                                        c1: sum(nat_interval(1, 2), g) == g(1) + sum(nat_interval(nat(1) + 1, 2), g) = L.sum_clauses_left(le12)
                                                        c2: sum(nat_interval(2, 2), g) == g(2) = L.sum_sing_natseg
                                                        c3: sum(nat_interval(1, 2), g) == g(1) + g(2) = by(c1, two, c2)
                                                    s2: all(sum(nat_interval(1, 2), g) == g(1) + g(2) for g in Fn[nat, real]) = auto
                                                    for i in nat:
                                                        if 1 <= i:
                                                            if i <= 2:
                                                                if i == 1:
                                                                    m1: 0 < uu(i) and xx(i) in s = by(auto, i == 1, u1, x1, a0, p in s)
                                                                else:
                                                                    i1a: 1 < i = by(arith, 1 <= i, ~(i == 1))
                                                                    i2a: 2 <= i = by(arith, i1a)
                                                                    i2: i == 2 = L.le_antisym(i <= 2, i2a)
                                                                    m2: 0 < uu(i) and xx(i) in s = by(auto, i2, u2, x2, b0, q in s)
                                                                m: 0 < uu(i) and xx(i) in s = auto
                                                    pre: all(implies(1 <= i, implies(i <= 2, 0 < uu(i) and xx(i) in s)) for i in nat) = auto
                                                    s1: sum(nat_interval(1, 2), uu) == uu(1) + uu(2) = s2(uu)
                                                    su: sum(nat_interval(1, 2), uu) == 1 = linarith(s1, u1, u2, a + b == 1)
                                                    res: f(sum(nat_interval(1, 2), lambda i: uu(i) * xx(i))) <= sum(nat_interval(1, 2), lambda i: uu(i) * f(xx(i))) = by(j(nat(2), uu, xx), pre, su)
                                                    t1: sum(nat_interval(1, 2), lambda i: uu(i) * xx(i)) == uu(1) * xx(1) + uu(2) * xx(2) = s2(lambda i: uu(i) * xx(i))
                                                    t2: sum(nat_interval(1, 2), lambda i: uu(i) * f(xx(i))) == uu(1) * f(xx(1)) + uu(2) * f(xx(2)) = s2(lambda i: uu(i) * f(xx(i)))
                                                    t3: uu(1) * xx(1) + uu(2) * xx(2) == a * p + b * q = by(u1, x1, u2, x2)
                                                    t4: uu(1) * f(xx(1)) + uu(2) * f(xx(2)) == a * f(p) + b * f(q) = by(u1, x1, u2, x2)
                                                    t5: sum(nat_interval(1, 2), lambda i: uu(i) * xx(i)) == a * p + b * q = by(t1, t3)
                                                    t6: f(sum(nat_interval(1, 2), lambda i: uu(i) * xx(i))) == f(a * p + b * q) = by(t5)
                                                    r3: f(a * p + b * q) <= a * f(p) + b * f(q) = linarith(res, t2, t4, t6)
                                                r4: f(a * p + b * q) <= a * f(p) + b * f(q) = auto
                                            r: f(a * p + b * q) <= a * f(p) + b * f(q) = auto
        cv: real_convex_on(f, s) = L.real_convex_onI
    return auto


@theorem(theory="realseries")
def real_convex_on_real_(f: Fn[real, real], s: Set[real], n: nat):
    given(hf=real_convex_on(f, s), hs=is_realinterval(s), pos=all(implies(x in s, 0 <= f(x)) for x in real))
    show(real_convex_on(lambda x: power(f(x), n), s))
    match n:
        case 0:
            c1: real_convex_on(lambda x: real(1), s) = L.real_convex_on_const
            for x in real:
                e: power(f(x), 0) == 1 = auto
            fn: (lambda x: power(f(x), 0)) == (lambda x: real(1)) = L.extension
            r: real_convex_on(lambda x: power(f(x), 0), s) = by(fn, c1)
        case Suc(m):
            ih: real_convex_on(lambda x: power(f(x), m), s) = real_convex_on_real_(f, s, m)
            for x in real:
                for y in real:
                    for u in real:
                        for v in real:
                            if x in s:
                                if y in s:
                                    if 0 <= u:
                                        if 0 <= v:
                                            if u + v == 1:
                                                z = u * x + v * y
                                                zs: z in s = L.real_convex_comb_in(hs, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                                a = f(x)
                                                b = f(y)
                                                c = power(a, m)
                                                d = power(b, m)
                                                a0: 0 <= a = pos
                                                b0: 0 <= b = pos
                                                z0: 0 <= f(z) = pos
                                                c0: 0 <= c = L.real_pow_le(a0)
                                                d0: 0 <= d = L.real_pow_le(b0)
                                                p: f(z) <= u * a + v * b = L.real_convex_onD(hf, x in s, y in s, 0 <= u, 0 <= v, u + v == 1)
                                                q: power(f(z), m) <= u * c + v * d = L.real_convex_onD(f=lambda w: power(f(w), m), s=s, u=u, v=v, x=x, y=y)
                                                pz0: 0 <= power(f(z), m) = L.real_pow_le(z0)
                                                m1: power(f(z), m) * f(z) <= power(f(z), m) * (u * a + v * b) = L.real_le_lmul(pz0, p)
                                                ua: 0 <= u * a = L.real_le_mul(0 <= u, a0)
                                                vb: 0 <= v * b = L.real_le_mul(0 <= v, b0)
                                                lin0: 0 <= u * a + v * b = linarith(ua, vb)
                                                m2: (u * a + v * b) * power(f(z), m) <= (u * a + v * b) * (u * c + v * d) = L.real_le_lmul(lin0, q)
                                                if a <= b:
                                                    cd: c <= d = L.real_pow_le2(a0, a <= b)
                                                    y1: 0 <= b - a = linarith(a <= b)
                                                    y2: 0 <= d - c = linarith(cd)
                                                    n1: 0 <= (b - a) * (d - c) = L.real_le_mul(y1, y2)
                                                    e1: (a - b) * (c - d) == (b - a) * (d - c) = ring
                                                    s1: 0 <= (a - b) * (c - d) = linarith(n1, e1)
                                                else:
                                                    ba: b <= a = linarith
                                                    dc: d <= c = L.real_pow_le2(b0, ba)
                                                    x1: 0 <= a - b = linarith(ba)
                                                    x2: 0 <= c - d = linarith(dc)
                                                    s2: 0 <= (a - b) * (c - d) = L.real_le_mul(x1, x2)
                                                sim: 0 <= (a - b) * (c - d) = auto
                                                uv: 0 <= u * v = L.real_le_mul(0 <= u, 0 <= v)
                                                t: 0 <= (u * v) * ((a - b) * (c - d)) = L.real_le_mul(uv, sim)
                                                id1: (u * a + v * b) * (u * c + v * d) == (u + v) * (u * (c * a) + v * (d * b)) - (u * v) * ((a - b) * (c - d)) = ring
                                                id2: (u + v) * (u * (c * a) + v * (d * b)) == 1 * (u * (c * a) + v * (d * b)) = by(u + v == 1)
                                                id3: 1 * (u * (c * a) + v * (d * b)) == u * (c * a) + v * (d * b) = ring
                                                m3: power(f(z), m) * (u * a + v * b) == (u * a + v * b) * power(f(z), m) = ring
                                                big: power(f(z), m) * f(z) <= u * (c * a) + v * (d * b) = linarith(m1, m2, m3, id1, id2, id3, t)
                                                sm: Suc(m) == m + 1 = auto
                                                for w in real:
                                                    p1: power(w, m + 1) == power(w, m) * power(w, 1) = L.real_pow_add
                                                    p2: power(w, 1) == w = L.real_pow_1
                                                    p3: power(w, m) * power(w, 1) == power(w, m) * w = by(p2)
                                                    p4: power(w, m + 1) == power(w, m) * w = by(p1, p3)
                                                pw: all(power(w, m + 1) == power(w, m) * w for w in real) = auto
                                                w1: power(f(z), m + 1) == power(f(z), m) * f(z) = pw(f(z))
                                                w2: power(a, m + 1) == c * a = pw(a)
                                                w3: power(b, m + 1) == d * b = pw(b)
                                                w4: u * power(a, m + 1) == u * (c * a) = by(w2)
                                                w5: v * power(b, m + 1) == v * (d * b) = by(w3)
                                                r1: power(f(z), m + 1) <= u * power(a, m + 1) + v * power(b, m + 1) = linarith(big, w1, w4, w5)
                                                r: power(f(u * x + v * y), Suc(m)) <= u * power(f(x), Suc(m)) + v * power(f(y), Suc(m)) = by(sm, r1)
            res: real_convex_on(lambda x: power(f(x), Suc(m)), s) = L.real_convex_onI


@theorem(theory="realseries")
def real_continuous_midpoint_convex(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hs=is_realinterval(s),
          mid=all(all(implies(x in s, implies(y in s, f((x + y) / 2) <= (f(x) + f(y)) / 2)) for y in real) for x in real))
    show(real_convex_on(f, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        if ~(f(u * x + v * y) <= u * f(x) + v * f(y)):
                                            gap = f(u * x + v * y) - (u * f(x) + v * f(y))
                                            g0: 0 < gap = linarith(~(f(u * x + v * y) <= u * f(x) + v * f(y)))
                                            h = Fn[real, real](lambda t: f((1 - t) * x + t * y) - ((1 - t) * f(x) + t * f(y)) + gap * (t * t - t))
                                            I = real_closed_interval(0, 1)
                                            zero: real(0) <= 0 = linarith
                                            one: real(1) <= 1 = linarith
                                            zo: real(0) <= 1 = linarith
                                            a0: real(0) <= 0 and real(0) <= 1 = by(auto, zero, zo)
                                            a1: real(0) <= 1 and real(1) <= 1 = by(auto, zo, one)
                                            i0: 0 in I = by(L.in_real_closed_interval, a0)
                                            i1: 1 in I = by(L.in_real_closed_interval, a1)
                                            for t in real:
                                                if t in I:
                                                    tb: 0 <= t and t <= 1 = by(L.in_real_closed_interval, t in I)
                                                    t0: 0 <= t = L.conjD1(tb)
                                                    t1: t <= 1 = L.conjD2(tb)
                                                    w0: 0 <= 1 - t = linarith(t1)
                                                    wv: 1 - t + t == 1 = ring
                                                    pin: (1 - t) * x + t * y in s = L.real_convex_comb_in(hs, x in s, y in s, w0, t0, wv)
                                                    ri: (1 - t) * x + t * y == (1 - t) * x + t * y and t in I = by(auto, t in I)
                                                    ex: any((1 - t) * x + t * y == (1 - q) * x + q * y and q in I for q in real) = by(witness=t)
                                                    im: (1 - t) * x + t * y in image(lambda q: (1 - q) * x + q * y, I) = by(L.in_image, ex)
                                            for t in real:
                                                if t in I:
                                                    tb2: 0 <= t and t <= 1 = by(L.in_real_closed_interval, t in I)
                                                    t02: 0 <= t = L.conjD1(tb2)
                                                    t12: t <= 1 = L.conjD2(tb2)
                                                    w02: 0 <= 1 - t = linarith(t12)
                                                    wv2: 1 - t + t == 1 = ring
                                                    pin2: (1 - t) * x + t * y in s = L.real_convex_comb_in(hs, x in s, y in s, w02, t02, wv2)
                                            into: all(implies(t in I, (1 - t) * x + t * y in s) for t in real) = auto
                                            for p in real:
                                                if p in image(lambda q: (1 - q) * x + q * y, I):
                                                    ex2: any(p == (1 - q) * x + q * y and q in I for q in real) = by(L.in_image, p in image(lambda q: (1 - q) * x + q * y, I))
                                                    q, hq = choose(ex2)
                                                    pe: p == (1 - q) * x + q * y = by(blast, hq)
                                                    qi: q in I = by(blast, hq)
                                                    qs: (1 - q) * x + q * y in s = into
                                                    ps: p in s = by(pe, qs)
                                            imsub: image(lambda q: (1 - q) * x + q * y, I) <= s = L.subsetI
                                            cid: real_continuous_on(lambda t: t, I) = L.real_continuous_on_id
                                            c1: real_continuous_on(lambda t: real(1), I) = L.real_continuous_on_const
                                            cx: real_continuous_on(lambda t: x, I) = L.real_continuous_on_const
                                            cy: real_continuous_on(lambda t: y, I) = L.real_continuous_on_const
                                            cfx: real_continuous_on(lambda t: f(x), I) = L.real_continuous_on_const
                                            cfy: real_continuous_on(lambda t: f(y), I) = L.real_continuous_on_const
                                            cg: real_continuous_on(lambda t: gap, I) = L.real_continuous_on_const
                                            c1t: real_continuous_on(lambda t: 1 - t, I) = L.real_continuous_on_sub(c1, cid)
                                            cl1: real_continuous_on(lambda t: (1 - t) * x, I) = L.real_continuous_on_mul(c1t, cx)
                                            cl2: real_continuous_on(lambda t: t * y, I) = L.real_continuous_on_mul(cid, cy)
                                            cl: real_continuous_on(lambda t: (1 - t) * x + t * y, I) = L.real_continuous_on_add(cl1, cl2)
                                            cfs: real_continuous_on(f, image(lambda q: (1 - q) * x + q * y, I)) = L.real_continuous_on_subset(hf, imsub)
                                            cf: real_continuous_on(lambda t: f((1 - t) * x + t * y), I) = L.real_continuous_on_compose(cl, cfs)
                                            cm1: real_continuous_on(lambda t: (1 - t) * f(x), I) = L.real_continuous_on_mul(c1t, cfx)
                                            cm2: real_continuous_on(lambda t: t * f(y), I) = L.real_continuous_on_mul(cid, cfy)
                                            cm: real_continuous_on(lambda t: (1 - t) * f(x) + t * f(y), I) = L.real_continuous_on_add(cm1, cm2)
                                            ct: real_continuous_on(lambda t: t * t, I) = L.real_continuous_on_mul(cid, cid)
                                            cq: real_continuous_on(lambda t: t * t - t, I) = L.real_continuous_on_sub(ct, cid)
                                            cgq: real_continuous_on(lambda t: gap * (t * t - t), I) = L.real_continuous_on_mul(cg, cq)
                                            cd: real_continuous_on(lambda t: f((1 - t) * x + t * y) - ((1 - t) * f(x) + t * f(y)), I) = L.real_continuous_on_sub(cf, cm)
                                            ch: real_continuous_on(h, I) = L.real_continuous_on_add(cd, cgq)
                                            comp: real_compact(I) = L.real_compact_interval
                                            if I == Set[real]():
                                                z0: 0 in Set[real]() = by(i0, I == Set[real]())
                                                _: False = by(blast, z0)
                                            ne: ~(I == Set[real]()) = auto
                                            att: any(t in I and all(implies(q in I, h(q) <= h(t)) for q in real) for t in real) = L.real_continuous_attains_sup(comp, ne, ch)
                                            m, hm = choose(att)
                                            mi: m in I = by(blast, hm)
                                            mx: all(implies(q in I, h(q) <= h(m)) for q in real) = by(blast, hm)
                                            mb: 0 <= m and m <= 1 = by(L.in_real_closed_interval, mi)
                                            m0: 0 <= m = L.conjD1(mb)
                                            m1: m <= 1 = L.conjD2(mb)
                                            vle: v <= 1 = linarith
                                            vb: 0 <= v and v <= 1 = by(auto, 0 <= v, vle)
                                            vi: v in I = by(L.in_real_closed_interval, vb)
                                            hv: h(v) <= h(m) = mx
                                            uv: u == 1 - v = linarith
                                            ze: u * x + v * y == (1 - v) * x + v * y = by(uv)
                                            fz: f(u * x + v * y) == f((1 - v) * x + v * y) = by(ze)
                                            fu: u * f(x) == (1 - v) * f(x) = by(uv)
                                            hve: h(v) == f((1 - v) * x + v * y) - ((1 - v) * f(x) + v * f(y)) + gap * (v * v - v) = auto
                                            sq: 0 <= (v - 1 / 2) * (v - 1 / 2) = L.real_le_square
                                            sq2: (v - 1 / 2) * (v - 1 / 2) == v * v - v + 1 / 4 = ring
                                            quarter: -(1 / 4) <= v * v - v = linarith(sq, sq2)
                                            gle: 0 <= gap = linarith(g0)
                                            gq: gap * (-(1 / 4)) <= gap * (v * v - v) = L.real_le_lmul(gle, quarter)
                                            gq2: gap * (-(1 / 4)) == -(gap / 4) = ring
                                            hvpos: 0 < h(v) = linarith(hve, fz, fu, gq, gq2, g0)
                                            mpos: 0 < h(m) = linarith(hvpos, hv)
                                            h0: h(0) == f((1 - 0) * x + 0 * y) - ((1 - 0) * f(x) + 0 * f(y)) + gap * (0 * 0 - 0) = auto
                                            x00: (1 - 0) * x + 0 * y == x = ring
                                            f00: f((1 - 0) * x + 0 * y) == f(x) = by(x00)
                                            r00: (1 - 0) * f(x) + 0 * f(y) == f(x) = ring
                                            g00: gap * (0 * 0 - 0) == 0 = ring
                                            h00: h(0) == 0 = linarith(h0, f00, r00, g00)
                                            h1: h(1) == f((1 - 1) * x + 1 * y) - ((1 - 1) * f(x) + 1 * f(y)) + gap * (1 * 1 - 1) = auto
                                            x11: (1 - 1) * x + 1 * y == y = ring
                                            f11: f((1 - 1) * x + 1 * y) == f(y) = by(x11)
                                            r11: (1 - 1) * f(x) + 1 * f(y) == f(y) = ring
                                            g11: gap * (1 * 1 - 1) == 0 = ring
                                            h11: h(1) == 0 = linarith(h1, f11, r11, g11)
                                            if m == 0:
                                                hm0: h(m) == h(0) = by(m == 0)
                                                _: False = linarith(hm0, h00, mpos)
                                            if m == 1:
                                                hm1: h(m) == h(1) = by(m == 1)
                                                _: False = linarith(hm1, h11, mpos)
                                            mp: 0 < m = by(arith, m0, ~(m == 0))
                                            mq: 0 < 1 - m = by(arith, m1, ~(m == 1))
                                            dex: any(0 < d and d < m and d < 1 - m for d in real) = L.real_down2(mp, mq)
                                            d, hd = choose(dex)
                                            d0: 0 < d = by(blast, hd)
                                            dm: d < m = by(blast, hd)
                                            dn: d < 1 - m = by(blast, hd)
                                            lo = m - d
                                            hi = m + d
                                            lb: 0 <= lo and lo <= 1 = by(arith, d0, dm, m1)
                                            hb: 0 <= hi and hi <= 1 = by(arith, d0, dn, m0)
                                            li: lo in I = by(L.in_real_closed_interval, lb)
                                            ui: hi in I = by(L.in_real_closed_interval, hb)
                                            pl = (1 - lo) * x + lo * y
                                            pu = (1 - hi) * x + hi * y
                                            pls: pl in s = into
                                            pus: pu in s = into(hi)
                                            md: f((pl + pu) / 2) <= (f(pl) + f(pu)) / 2 = mid(pl, pu)
                                            pm: (pl + pu) / 2 == (1 - m) * x + m * y = ring
                                            fm: f((pl + pu) / 2) == f((1 - m) * x + m * y) = by(pm)
                                            el: h(lo) == f((1 - lo) * x + lo * y) - ((1 - lo) * f(x) + lo * f(y)) + gap * (lo * lo - lo) = auto
                                            eu: h(hi) == f((1 - hi) * x + hi * y) - ((1 - hi) * f(x) + hi * f(y)) + gap * (hi * hi - hi) = auto
                                            em: h(m) == f((1 - m) * x + m * y) - ((1 - m) * f(x) + m * f(y)) + gap * (m * m - m) = auto
                                            linid: (1 - lo) * f(x) + lo * f(y) + ((1 - hi) * f(x) + hi * f(y)) == 2 * ((1 - m) * f(x) + m * f(y)) = ring
                                            quadid: gap * (lo * lo - lo) + gap * (hi * hi - hi) == 2 * (gap * (m * m - m)) + 2 * (gap * (d * d)) = ring
                                            dd: 0 < d * d = L.real_lt_mul(d0, d0)
                                            gdd: 0 < gap * (d * d) = L.real_lt_mul(g0, dd)
                                            l1: h(lo) <= h(m) = mx
                                            l2: h(hi) <= h(m) = mx(hi)
                                            _: False = linarith(l1, l2, el, eu, em, md, fm, linid, quadid, gdd)
                                        r: f(u * x + v * y) <= u * f(x) + v * f(y) = auto
    return L.real_convex_onI
