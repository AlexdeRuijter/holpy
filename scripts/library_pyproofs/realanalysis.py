# ruff: noqa: F821, F722, F841
"""Proofs of ``realanalysis`` theorems: limits along ``atreal`` and ``within``, continuity, and
comparison of series."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem


@theorem(theory="realanalysis")
def reallim_atreal(f: Fn[real, real], l: real, a: real):
    show(tendsto_real(f, l, atreal(a)) == all(
        implies(0 < e, any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real))
        for e in real))
    if tendsto_real(f, l, atreal(a)):
        assert all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, atreal(a))) for e in real), by(L.tendsto_real_def, name="hR")
        for e in real:
            if 0 < e:
                assert eventually(lambda x: abs(f(x) - l) < e, atreal(a)), by(hR)
                assert any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real), by(L.eventually_atreal)
    if all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real)) for e in real):
        for e in real:
            if 0 < e:
                assert any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real), by(auto)
                assert eventually(lambda x: abs(f(x) - l) < e, atreal(a)), by(L.eventually_atreal)
        assert tendsto_real(f, l, atreal(a)), by(L.tendsto_real_def)
    assert tendsto_real(f, l, atreal(a)) == all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real)) for e in real), by(auto)


@theorem(theory="realanalysis")
def real_continuous_atreal1(f: Fn[real, real], x: real):
    show(real_continuous(f, atreal(x)) == all(
        implies(0 < e, any(0 < d and all(implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real))
        for e in real))
    if real_continuous(f, atreal(x)):
        assert tendsto_real(f, f(x), atreal(x)), by(L.real_continuous_atreal)
        assert all(implies(0 < e, any(0 < d and all(implies(0 < abs(x1 - x), implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real)) for e in real), by(L.reallim_atreal, name="hX")
        for e in real:
            if 0 < e:
                assert any(0 < d and all(implies(0 < abs(x1 - x), implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real), by(hX, name="ex")
                d = choose(ex)
                assert 0 < d, by(auto)
                for x1 in real:
                    if abs(x1 - x) < d:
                        if 0 < abs(x1 - x):
                            assert abs(f(x1) - f(x)) < e, by(auto)
                        else:
                            assert x1 == x, by(auto)
                            assert f(x1) == f(x), by(auto)
                            assert abs(f(x1) - f(x)) < e, by(auto)
                assert 0 < d and all(implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real), by(auto)
                assert any(0 < d and all(implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real), by(witness=d)
    if all(implies(0 < e, any(0 < d and all(implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real):
        for e in real:
            if 0 < e:
                assert any(0 < d and all(implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real), by(auto, name="ex2")
                d = choose(ex2)
                assert 0 < d, by(auto)
                for x1 in real:
                    if 0 < abs(x1 - x):
                        if abs(x1 - x) < d:
                            assert abs(f(x1) - f(x)) < e, by(auto)
                assert 0 < d and all(implies(0 < abs(x1 - x), implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real), by(auto)
                assert any(0 < d and all(implies(0 < abs(x1 - x), implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real), by(witness=d)
                assert eventually(lambda x1: abs(f(x1) - f(x)) < e, atreal(x)), by(L.eventually_atreal)
        assert tendsto_real(f, f(x), atreal(x)), by(L.tendsto_real_def)
        assert real_continuous(f, atreal(x)), by(L.real_continuous_atreal)
    assert real_continuous(f, atreal(x)) == all(implies(0 < e, any(0 < d and all(implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real), by(auto)


@theorem(theory="realanalysis")
def reallim_within_real_open(f: Fn[real, real], l: real, a: real, s: Set[real]):
    show(implies(a in s, implies(real_open(s), tendsto_real(f, l, within(atreal(a), s)) == tendsto_real(f, l, atreal(a)))))
    if a in s:
        if real_open(s):
            assert all(implies(x in s, any(0 < r and all(implies(abs(x1 - x) < r, x1 in s) for x1 in real) for r in real)) for x in real), by(L.real_open_def, name="hO")
            assert any(0 < r and all(implies(abs(x1 - a) < r, x1 in s) for x1 in real) for r in real), by(hO, name="ro")
            r = choose(ro)
            assert 0 < r, by(auto)
            assert all(implies(abs(x1 - a) < r, x1 in s) for x1 in real), by(auto)
            if tendsto_real(f, l, within(atreal(a), s)):
                assert all(implies(0 < e, any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real) for d in real)) for e in real), by(L.reallim_withinreal, name="hW")
                for e in real:
                    if 0 < e:
                        assert any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real) for d in real), by(hW, name="ew")
                        d = choose(ew)
                        assert 0 < d, by(auto)
                        assert 0 < min(d, r), by(linarith)
                        for x in real:
                            if 0 < abs(x - a):
                                if abs(x - a) < min(d, r):
                                    assert x in s, by(auto)
                                    assert abs(f(x) - l) < e, by(auto)
                        assert 0 < min(d, r) and all(implies(0 < abs(x - a), implies(abs(x - a) < min(d, r), abs(f(x) - l) < e)) for x in real), by(auto)
                        assert any(0 < d2 and all(implies(0 < abs(x - a), implies(abs(x - a) < d2, abs(f(x) - l) < e)) for x in real) for d2 in real), by(witness=min(d, r))
                assert tendsto_real(f, l, atreal(a)), by(L.reallim_atreal)
            if tendsto_real(f, l, atreal(a)):
                assert all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real)) for e in real), by(L.reallim_atreal, name="hA")
                for e in real:
                    if 0 < e:
                        assert any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real), by(hA, name="ea")
                        d = choose(ea)
                        assert 0 < d, by(auto)
                        for x in real:
                            if x in s:
                                if 0 < abs(x - a):
                                    if abs(x - a) < d:
                                        assert abs(f(x) - l) < e, by(auto)
                        assert 0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real), by(auto)
                        assert any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real) for d in real), by(witness=d)
                assert tendsto_real(f, l, within(atreal(a), s)), by(L.reallim_withinreal)
            assert tendsto_real(f, l, within(atreal(a), s)) == tendsto_real(f, l, atreal(a)), by(auto)
    return by(auto)


@theorem(theory="realanalysis")
def real_continuous_on_compose(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    show(implies(real_continuous_on(f, s), implies(real_continuous_on(g, image(f, s)), real_continuous_on(lambda x: g(f(x)), s))))
    if real_continuous_on(f, s):
        assert all(implies(x in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real), by(L.real_continuous_on_def, name="hF")
        if real_continuous_on(g, image(f, s)):
            assert all(implies(y in image(f, s), all(implies(0 < e, any(0 < d and all(implies(y1 in image(f, s) and abs(y1 - y) < d, abs(g(y1) - g(y)) < e) for y1 in real) for d in real)) for e in real)) for y in real), by(L.real_continuous_on_def, name="hG")
            for x in real:
                if x in s:
                    for e in real:
                        if 0 < e:
                            assert f(x) == f(x) and x in s, by(auto)
                            assert any(f(x) == f(x2) and x2 in s for x2 in real), by(witness=x)
                            assert f(x) in image(f, s), by(L.in_image)
                            assert all(implies(0 < e, any(0 < d1 and all(implies(y1 in image(f, s) and abs(y1 - f(x)) < d1, abs(g(y1) - g(f(x))) < e) for y1 in real) for d1 in real)) for e in real), by(hG, name="hGx")
                            assert any(0 < d1 and all(implies(y1 in image(f, s) and abs(y1 - f(x)) < d1, abs(g(y1) - g(f(x))) < e) for y1 in real) for d1 in real), by(hGx, name="ex1")
                            d1 = choose(ex1)
                            assert 0 < d1, by(auto)
                            assert all(implies(0 < e2, any(0 < d2 and all(implies(x1 in s and abs(x1 - x) < d2, abs(f(x1) - f(x)) < e2) for x1 in real) for d2 in real)) for e2 in real), by(hF, name="hFx")
                            assert any(0 < d2 and all(implies(x1 in s and abs(x1 - x) < d2, abs(f(x1) - f(x)) < d1) for x1 in real) for d2 in real), by(hFx, name="ex2")
                            d2 = choose(ex2)
                            assert 0 < d2, by(auto)
                            for x1 in real:
                                if x1 in s and abs(x1 - x) < d2:
                                    assert x1 in s, by(auto)
                                    assert f(x1) == f(x1) and x1 in s, by(auto)
                                    assert any(f(x1) == f(x2) and x2 in s for x2 in real), by(witness=x1)
                                    assert f(x1) in image(f, s), by(L.in_image)
                                    assert abs(f(x1) - f(x)) < d1, by(auto)
                                    assert abs(g(f(x1)) - g(f(x))) < e, by(auto)
                            assert 0 < d2 and all(implies(x1 in s and abs(x1 - x) < d2, abs(g(f(x1)) - g(f(x))) < e) for x1 in real), by(auto)
                            assert any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(g(f(x1)) - g(f(x))) < e) for x1 in real) for d in real), by(witness=d2)
            assert all(implies(x in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(g(f(x1)) - g(f(x))) < e) for x1 in real) for d in real)) for e in real)) for x in real), by(auto, name="hgoal")
            assert real_continuous_on(lambda x: g(f(x)), s), by(L.real_continuous_on_def)
    return by(auto)



@theorem(theory="realanalysis")
def real_series_comparison(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat]):
    given(h1=any(real_sums(g, l, s) for l in real),
          h2=any(all(implies(greater_eq(i, N), implies(i in s, abs(f(i)) <= g(i))) for i in nat) for N in nat))
    show(any(real_sums(f, l, s) for l in real))
    N = choose(h2)
    assert all(implies(greater_eq(n, N) and n in s, abs(f(n)) <= g(n)) for n in nat), by(auto)
    assert any(all(implies(greater_eq(n, N) and n in s, abs(f(n)) <= g(n)) for n in nat) for N in nat), by(witness=N)
    assert any(real_sums(f, l, s) for l in real), by(L.real_series_comparison_conj)


@theorem(theory="realanalysis")
def real_summable_comparison(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat]):
    given(h1=real_summable(s, g),
          h2=any(all(implies(greater_eq(i, N), implies(i in s, abs(f(i)) <= g(i))) for i in nat) for N in nat))
    show(real_summable(s, f))
    N = choose(h2)
    assert all(implies(greater_eq(n, N) and n in s, abs(f(n)) <= g(n)) for n in nat), by(auto)
    assert any(all(implies(greater_eq(n, N) and n in s, abs(f(n)) <= g(n)) for n in nat) for N in nat), by(witness=N)
    assert real_summable(s, f), by(L.real_summable_comparison_conj)


@theorem(theory="realanalysis")
def real_series_ratio(c: real, f: Fn[nat, real], N: nat, s: Set[nat]):
    given(h1=c < 1, h2=all(implies(greater_eq(i, N), abs(f(Suc(i))) <= c * abs(f(i))) for i in nat))
    show(any(real_sums(f, l, s) for l in real))
    assert any(real_sums(f, l, s) for l in real), by(L.real_series_ratio_conj)


from typing import TypeVar  # noqa: E402

a = TypeVar("a")  # the type variable of the stored statements


@theorem(theory="realanalysis")
def reallim_unique(f: Fn[a, real], l1: real, l2: real, net: "'a net"):
    given(hnt=~trivial_limit(net), h1=tendsto_real(f, l1, net), h2=tendsto_real(f, l2, net))
    show(l1 == l2)
    if l1 == l2:
        return
    else:
        e1: all(implies(0 < e, eventually(lambda x: abs(f(x) - l1) < e, net)) for e in real) = by(L.tendsto_real_def, h1)
        e2: all(implies(0 < e, eventually(lambda x: abs(f(x) - l2) < e, net)) for e in real) = by(L.tendsto_real_def, h2)
        ne: ~(l1 - l2 == 0) = L.real_sub_0
        apos: 0 < abs(l1 - l2) = L.real_abs_nz(ne)
        pos: 0 < abs(l1 - l2) / 2 = linarith
        c1: eventually(lambda x: abs(f(x) - l1) < abs(l1 - l2) / 2, net) = e1
        c2: eventually(lambda x: abs(f(x) - l2) < abs(l1 - l2) / 2, net) = e2
        cj = L.conjI(c1, c2)
        both: eventually(lambda x: abs(f(x) - l1) < abs(l1 - l2) / 2 and abs(f(x) - l2) < abs(l1 - l2) / 2, net) = by(L.eventually_and)
        ex: trivial_limit(net) | any(abs(f(x) - l1) < abs(l1 - l2) / 2 and abs(f(x) - l2) < abs(l1 - l2) / 2 for x in a) = L.eventually_happens
        ex1: any(abs(f(x) - l1) < abs(l1 - l2) / 2 and abs(f(x) - l2) < abs(l1 - l2) / 2 for x in a) = auto
        x = choose(ex1)
        return linarith


@theorem(theory="realanalysis")
def reallim_mul(f: Fn[a, real], g: Fn[a, real], l: real, m: real, net: "'a net"):
    given(hf=tendsto_real(f, l, net), hg=tendsto_real(g, m, net))
    show(tendsto_real(lambda x: f(x) * g(x), l * m, net))
    ef: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = by(L.tendsto_real_def, hf)
    eg: all(implies(0 < e, eventually(lambda x: abs(g(x) - m) < e, net)) for e in real) = by(L.tendsto_real_def, hg)
    # the product of the two errors tends to 0
    one: 0 < real(1) = linarith
    f1: eventually(lambda x: abs(f(x) - l) < 1, net) = ef
    for e in real:
        if 0 < e:
            g1: eventually(lambda x: abs(g(x) - m) < e, net) = eg
            cj = L.conjI(f1, g1)
            both: eventually(lambda x: abs(f(x) - l) < 1 and abs(g(x) - m) < e, net) = by(L.eventually_and)
            for x in a:
                if abs(f(x) - l) < 1 and abs(g(x) - m) < e:
                    p1: 0 <= abs(f(x) - l) = L.real_abs_pos
                    p2: 0 <= abs(g(x) - m) = L.real_abs_pos
                    a1: abs(f(x) - l) < 1 = auto
                    a2: abs(g(x) - m) < e = auto
                    lt: abs(f(x) - l) * abs(g(x) - m) < 1 * e = L.real_lt_mul2(p1, a1, p2, a2)
                    small: abs((f(x) - l) * (g(x) - m) - 0) == abs(f(x) - l) * abs(g(x) - m) < 1 * e == e = by((L.real_sub_rzero, L.real_abs_mul), lt, L.real_mul_lid)
            ev: eventually(lambda x: abs((f(x) - l) * (g(x) - m) - 0) < e, net) = L.eventually_mono
    err: tendsto_real(lambda x: (f(x) - l) * (g(x) - m), 0, net) = by(L.tendsto_real_def)
    # f g = error + l g + (m f - l m)
    lg: tendsto_real(lambda x: l * g(x), l * m, net) = by(L.reallim_lmul, hg)
    mf: tendsto_real(lambda x: m * f(x), m * l, net) = by(L.reallim_lmul, hf)
    k: tendsto_real(lambda x: l * m, l * m, net) = L.reallim_const
    s1: tendsto_real(lambda x: l * g(x) + m * f(x), l * m + m * l, net) = by(L.reallim_add, lg, mf)
    s2: tendsto_real(lambda x: l * g(x) + m * f(x) - l * m, l * m + m * l - l * m, net) = by(L.reallim_sub, s1, k)
    s3: tendsto_real(lambda x: (f(x) - l) * (g(x) - m) + (l * g(x) + m * f(x) - l * m), 0 + (l * m + m * l - l * m), net) = by(L.reallim_add, err, s2)
    e3: all(implies(0 < e, eventually(lambda x: abs((f(x) - l) * (g(x) - m) + (l * g(x) + m * f(x) - l * m) - (0 + (l * m + m * l - l * m))) < e, net)) for e in real) = by(L.tendsto_real_def, s3)
    for e in real:
        if 0 < e:
            v1: eventually(lambda x: abs((f(x) - l) * (g(x) - m) + (l * g(x) + m * f(x) - l * m) - (0 + (l * m + m * l - l * m))) < e, net) = e3
            for x in a:
                if abs((f(x) - l) * (g(x) - m) + (l * g(x) + m * f(x) - l * m) - (0 + (l * m + m * l - l * m))) < e:
                    eq: (f(x) - l) * (g(x) - m) + (l * g(x) + m * f(x) - l * m) - (0 + (l * m + m * l - l * m)) == f(x) * g(x) - l * m = ring
                    close: abs(f(x) * g(x) - l * m) < e = by(eq)
            v2: eventually(lambda x: abs(f(x) * g(x) - l * m) < e, net) = L.eventually_mono
    return L.tendsto_real_def


@theorem(theory="realanalysis")
def reallim_null_neg(f: Fn[a, real], net: "'a net"):
    show(tendsto_real(lambda x: -f(x), 0, net) == tendsto_real(f, 0, net))
    neg: tendsto_real(lambda x: -f(x), -real(0), net) == tendsto_real(f, 0, net) = L.reallim_neg_eq
    zero: -real(0) == 0 = L.real_neg_0
    c: tendsto_real(lambda x: -f(x), 0, net) == tendsto_real(lambda x: -f(x), -real(0), net) == tendsto_real(f, 0, net) = by(zero, neg)


@theorem(theory="realanalysis")
def reallim_withinreal(f: Fn[real, real], l: real, a: real, s: Set[real]):
    show(tendsto_real(f, l, within(atreal(a), s)) == all(implies(0 < e, any(0 < d and all(
        implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)))
        for x in real) for d in real)) for e in real))
    if tendsto_real(f, l, within(atreal(a), s)):
        ev: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s))) for e in real) = L.tendsto_real_def
        for e in real:
            if 0 < e:
                e1: eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s)) = ev
                left: any(0 < d and all(
                    implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)))
                    for x in real) for d in real) = L.eventually_withinreal
    if all(implies(0 < e, any(0 < d and all(
            implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)))
            for x in real) for d in real)) for e in real):
        for e in real:
            if 0 < e:
                ex: any(0 < d and all(
                    implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)))
                    for x in real) for d in real) = auto
                e2: eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s)) = L.eventually_withinreal
        right: tendsto_real(f, l, within(atreal(a), s)) = L.tendsto_real_def
    return auto
