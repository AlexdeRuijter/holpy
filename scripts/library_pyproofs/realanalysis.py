# ruff: noqa: F821, F722, F841
"""Proofs of ``realanalysis`` theorems: limits along ``atreal`` and ``within``, continuity, and
comparison of series."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, choose, given, show, taut, theorem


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
b = TypeVar("b")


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


# Limits and continuity: the quotient, power and absolute value rules, and the uniform comparison
# test. ``within`` limits at a point need to know that the limit point of the net is that point
# (or that the net is trivial), which is the first helper.

from holpy.kernel.type import RealType, TConst, TFun, TVar  # noqa: E402
from holpy.pyproof import Domain, Pred, register_domain  # noqa: E402


@register_domain("real_functions")
def _real_functions(compiler, node):
    """``any(P(l) for l in real_functions)``: pyproof has no domain for functions ``'a => real``."""
    return Domain(TFun(TVar("a"), RealType))


NEW = [
    ("real_continuous_at_id", {"name": "netlimit_within_atreal", "ty": "thm", "vars": {"x": "real", "s": "real set"},
     "prop": "¬(trivial_limit (within (atreal x) s)) ⟶ netlimit (within (atreal x) s) = x"}),
    ("netlimit_within_atreal", {"name": "real_continuous_within_tendsto", "ty": "thm", "vars": {"f": "real ⇒ real", "x": "real", "s": "real set"},
     "prop": "real_continuous f (within (atreal x) s) ⟷ tendsto_real f (f x) (within (atreal x) s)"}),
    ("real_summable_comparison", {"name": "sum_inter_restrict", "ty": "thm", "vars": {"f": "nat ⇒ real", "s": "nat set", "t": "nat set"},
     "prop": "sum (s ∩ t) f = sum t (λk. if k ∈ s then f k else 0)"}),
    ("sum_inter_restrict", {"name": "sum_inter_natseg_split", "ty": "thm", "vars": {"f": "nat ⇒ real", "s": "nat set", "m": "nat", "n": "nat"},
     "prop": "m ≤ n ⟶ sum (s ∩ {0..n}) f = sum (s ∩ {0..m}) f + sum (s ∩ {m + 1..n}) f"}),
]


@theorem(theory="realanalysis")
def reallim_eventually_ubound(c: real, f: Fn[a, real], l: real, net: "'a net"):
    given(h=tendsto_real(f, l, net), hc=l < c)
    show(eventually(lambda x: f(x) < c, net))
    ev: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = by(L.tendsto_real_def, h)
    pos: 0 < c - l = linarith
    e1: eventually(lambda x: abs(f(x) - l) < c - l, net) = ev
    for x in a:
        if abs(f(x) - l) < c - l:
            lt: f(x) < c = linarith
    return L.eventually_mono


@theorem(theory="realanalysis")
def reallim_eventually_lbound(c: real, f: Fn[a, real], l: real, net: "'a net"):
    given(h=tendsto_real(f, l, net), hc=c < l)
    show(eventually(lambda x: c < f(x), net))
    ev: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = by(L.tendsto_real_def, h)
    pos: 0 < l - c = linarith
    e1: eventually(lambda x: abs(f(x) - l) < l - c, net) = ev
    for x in a:
        if abs(f(x) - l) < l - c:
            lt: c < f(x) = linarith
    return L.eventually_mono


@theorem(theory="realanalysis")
def real_sums_eq(f: Fn[nat, real], g: Fn[nat, real], l: real, s: Set[nat]):
    given(h=all(implies(x in s, f(x) == g(x)) for x in nat), hf=real_sums(f, l, s))
    show(real_sums(g, l, s))
    t: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), l, sequentially) = by(L.real_sums_def, hf)
    for n in nat:
        for x in nat:
            if x in s & nat_interval(0, n):
                xs: x in s and x in nat_interval(0, n) = L.member_inter_iff
                x1: x in s = L.conjD1(xs)
                fg: f(x) == g(x) = h
        eq: sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, n), g) = L.sum_eq
    ev: eventually(lambda n: sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, n), g), sequentially) = L.always_eventually
    tg: tendsto_real(lambda n: sum(s & nat_interval(0, n), g), l, sequentially) = L.reallim_transform_eventually(ev, t)
    return by(L.real_sums_def, tg)


@theorem(theory="realanalysis")
def reallim_atreal_id(a: real):
    show(tendsto_real(lambda x: x, a, atreal(a)))
    for e in real:
        if 0 < e:
            for x in real:
                if 0 < abs(x - a):
                    if abs(x - a) < e:
                        c: abs(x - a) < e = auto
            both: 0 < e and all(implies(0 < abs(x - a), implies(abs(x - a) < e, abs(x - a) < e)) for x in real) = auto
            ex: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(x - a) < e)) for x in real) for d in real) = by(witness=e)
    return L.reallim_atreal


@theorem(theory="realanalysis")
def netlimit_within_atreal(x: real, s: Set[real]):
    given(h=~trivial_limit(within(atreal(x), s)))
    show(netlimit(within(atreal(x), s)) == x)
    c0: real_continuous(lambda y: y, atreal(x)) = L.real_continuous_at_id
    c: real_continuous(lambda y: y, within(atreal(x), s)) = L.real_continuous_atreal_withinreal
    t1: tendsto_real(lambda y: y, netlimit(within(atreal(x), s)), within(atreal(x), s)) = by(L.real_continuous_def, c)
    t2: tendsto_real(lambda y: y, x, within(atreal(x), s)) = L.reallim_withinreal_id
    return L.reallim_unique(h, t1, t2)


@theorem(theory="realanalysis")
def real_sums_iff(f: Fn[nat, real], g: Fn[nat, real], l: real, s: Set[nat]):
    given(h=all(implies(x in s, f(x) == g(x)) for x in nat))
    show(real_sums(f, l, s) == real_sums(g, l, s))
    for n in nat:
        for x in nat:
            if x in s & nat_interval(0, n):
                xs: x in s and x in nat_interval(0, n) = L.member_inter_iff
                x1: x in s = L.conjD1(xs)
                fg: f(x) == g(x) = h
        e1: sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, n), g) = L.sum_eq
        e2: sum(s & nat_interval(0, n), g) == sum(s & nat_interval(0, n), f) = by(auto, e1)
    v1: eventually(lambda n: sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, n), g), sequentially) = L.always_eventually
    v2: eventually(lambda n: sum(s & nat_interval(0, n), g) == sum(s & nat_interval(0, n), f), sequentially) = L.always_eventually
    if real_sums(f, l, s):
        t1: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), l, sequentially) = by(L.real_sums_def)
        t2: tendsto_real(lambda n: sum(s & nat_interval(0, n), g), l, sequentially) = L.reallim_transform_eventually(v1, t1)
        right: real_sums(g, l, s) = by(L.real_sums_def, t2)
    if real_sums(g, l, s):
        u1: tendsto_real(lambda n: sum(s & nat_interval(0, n), g), l, sequentially) = by(L.real_sums_def)
        u2: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), l, sequentially) = L.reallim_transform_eventually(v2, u1)
        left: real_sums(f, l, s) = by(L.real_sums_def, u2)
    return L.iffI


@theorem(theory="realanalysis")
def sum_inter_restrict(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    show(sum(s & t, f) == sum(t, lambda k: f(k) if k in s else 0))
    for k in nat:
        i1: (k in s & t) == (k in s and k in t) = L.member_inter_iff
        i2: (k in {j for j in nat if j in t and j in s}) == (k in t and k in s) = L.member_collect
        i: (k in s & t) == (k in {j for j in nat if j in t and j in s}) = by(auto, i1, i2)
    eq: s & t == {j for j in nat if j in t and j in s} = L.member_ext
    c: sum(s & t, f) == sum({j for j in nat if j in t and j in s}, f) == sum(t, lambda k: f(k) if k in s else 0) = by(eq, L.sum_restrict_set)


@theorem(theory="realanalysis")
def sum_inter_natseg_split(f: Fn[nat, real], s: Set[nat], m: nat, n: nat):
    given(h=m <= n)
    show(sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, m), f) + sum(s & nat_interval(m + 1, n), f))
    z: 0 <= m + 1 = linarith
    split: sum(nat_interval(0, m), lambda k: f(k) if k in s else 0) + sum(nat_interval(m + 1, n), lambda k: f(k) if k in s else 0) == sum(nat_interval(0, n), lambda k: f(k) if k in s else 0) = L.sum_combine_r
    r: sum(s & nat_interval(0, n), f) == sum(nat_interval(0, n), lambda k: f(k) if k in s else 0) = L.sum_inter_restrict
    r1: sum(s & nat_interval(0, m), f) == sum(nat_interval(0, m), lambda k: f(k) if k in s else 0) = L.sum_inter_restrict
    r2: sum(s & nat_interval(m + 1, n), f) == sum(nat_interval(m + 1, n), lambda k: f(k) if k in s else 0) = L.sum_inter_restrict
    return by(linarith, split, r, r1, r2)


@theorem(theory="realanalysis")
def real_series_comparison_uniform(P: Pred[a], f: Fn[a, nat, real], g: Fn[nat, real], s: Set[nat]):
    given(hg=any(real_sums(g, l, s) for l in real),
          hN=any(all(all(implies(N <= i, implies(i in s, implies(P(x), abs(f(x, i)) <= g(i)))) for x in a) for i in nat) for N in nat))
    show(any(all(implies(0 < e, any(all(all(implies(N <= i, implies(P(x), abs(sum(s & nat_interval(0, i), f(x)) - l(x)) < e)) for x in a) for i in nat) for N in nat)) for e in real) for l in real_functions))
    # the sum at x is the limit; the tail of the series of g bounds the distance to it for all x at once
    N0 = choose(hN)
    B: all(all(implies(N0 <= i, implies(i in s, implies(P(x), abs(f(x, i)) <= g(i)))) for x in a) for i in nat) = auto
    C: all(implies(0 < e, any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), g)) < e) for n in nat) for m in nat) for N in nat)) for e in real) = by(L.real_series_cauchy, hg)
    for x in a:
        if P(x):
            for i in nat:
                if greater_eq(i, N0):
                    if i in s:
                        le: N0 <= i = auto
                        b0: abs(f(x, i)) <= g(i) = B
            bx: any(all(implies(greater_eq(i, N), implies(i in s, abs(f(x, i)) <= g(i))) for i in nat) for N in nat) = by(witness=N0)
            sx: any(real_sums(f(x), l, s) for l in real) = L.real_series_comparison(hg, bx)
            sm: real_summable(s, f(x)) = by(L.real_summable_def, sx)
            ss: real_sums(f(x), real_infsum(s, f(x)), s) = L.real_sums_infsum
            lim: tendsto_real(lambda n: sum(s & nat_interval(0, n), f(x)), real_infsum(s, f(x)), sequentially) = by(L.real_sums_def, ss)
            T: all(implies(0 < e, any(all(implies(N <= n, abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, lim)
    for e in real:
        if 0 < e:
            e2: 0 < e / 2 = linarith
            cg: any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), g)) < e / 2) for n in nat) for m in nat) for N in nat) = C
            N1 = choose(cg)
            for i in nat:
                for x in a:
                    if N0 + N1 <= i:
                        if P(x):
                            Tx: all(implies(0 < e, any(all(implies(N <= n, abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e) for n in nat) for N in nat)) for e in real) = T
                            tx: any(all(implies(N <= n, abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e / 2) for n in nat) for N in nat) = Tx
                            M = choose(tx)
                            m1: M <= i + M = linarith
                            m2: i <= i + M = linarith
                            m3: N0 <= i = linarith
                            m4: N1 <= i + 1 = linarith
                            near: abs(sum(s & nat_interval(0, i + M), f(x)) - real_infsum(s, f(x))) < e / 2 = auto
                            for k in nat:
                                if k in s & nat_interval(i + 1, i + M):
                                    ks: k in s and k in nat_interval(i + 1, i + M) = L.member_inter_iff
                                    k1: k in nat_interval(i + 1, i + M) = L.conjD2(ks)
                                    k2: i + 1 <= k and k <= i + M = by(L.member_natseg, k1)
                                    k4: i + 1 <= k = L.conjD1(k2)
                                    k0: k in s = L.conjD1(ks)
                                    k3: N0 <= k = by(linarith, m3, k4)
                                    kb: abs(f(x, k)) <= g(k) = B
                            fi: finite(nat_interval(i + 1, i + M)) = L.finite_natseg
                            fo: finite(s) | finite(nat_interval(i + 1, i + M)) = L.disjI2(fi)
                            fin: finite(s & nat_interval(i + 1, i + M)) = L.finite_inter
                            tail: abs(sum(s & nat_interval(i + 1, i + M), f(x))) <= sum(s & nat_interval(i + 1, i + M), g) = L.sum_abs_le
                            m5: greater_eq(i + 1, N1) = auto
                            gt: abs(sum(s & nat_interval(i + 1, i + M), g)) < e / 2 = auto
                            sp: sum(s & nat_interval(0, i + M), f(x)) == sum(s & nat_interval(0, i), f(x)) + sum(s & nat_interval(i + 1, i + M), f(x)) = L.sum_inter_natseg_split
                            r: abs(sum(s & nat_interval(0, i), f(x)) - real_infsum(s, f(x))) < e = by(linarith, near, tail, gt, sp)
            u: any(all(all(implies(N <= i, implies(P(x), abs(sum(s & nat_interval(0, i), f(x)) - real_infsum(s, f(x))) < e)) for x in a) for i in nat) for N in nat) = by(witness=N0 + N1)
    return by(witness=lambda x: real_infsum(s, f(x)))


@theorem(theory="realanalysis")
def reallim_atreal_withinreal(a: real, f: Fn[real, real], l: real, s: Set[real]):
    given(h=tendsto_real(f, l, atreal(a)))
    show(tendsto_real(f, l, within(atreal(a), s)))
    ev: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, atreal(a))) for e in real) = by(L.tendsto_real_def, h)
    for e in real:
        if 0 < e:
            e1: eventually(lambda x: abs(f(x) - l) < e, atreal(a)) = ev
            e2: eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s)) = L.eventually_imp_within
    return L.tendsto_real_def


@theorem(theory="realanalysis")
def reallim_withinreal_subset(a: real, f: Fn[real, real], l: real, s: Set[real], t: Set[real]):
    given(h=tendsto_real(f, l, within(atreal(a), s)), hs=t <= s)
    show(tendsto_real(f, l, within(atreal(a), t)))
    ev: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s))) for e in real) = by(L.tendsto_real_def, h)
    for e in real:
        if 0 < e:
            e1: eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s)) = ev
            e2: eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), t)) = L.eventually_within_subset
    return L.tendsto_real_def


@theorem(theory="realanalysis")
def reallim_withinreal_id(a: real, s: Set[real]):
    show(tendsto_real(lambda x: x, a, within(atreal(a), s)))
    id: tendsto_real(lambda x: x, a, atreal(a)) = L.reallim_atreal_id
    return L.reallim_atreal_withinreal


@theorem(theory="realanalysis")
def real_continuous_lmul(c: real, f: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net))
    show(real_continuous(lambda x: c * f(x), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    r: tendsto_real(lambda x: c * f(x), c * f(netlimit(net)), net) = L.reallim_lmul(tf)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_rmul(c: real, f: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net))
    show(real_continuous(lambda x: f(x) * c, net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    r: tendsto_real(lambda x: f(x) * c, f(netlimit(net)) * c, net) = L.reallim_rmul(tf)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_neg(f: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net))
    show(real_continuous(lambda x: -f(x), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    r: tendsto_real(lambda x: -f(x), -f(netlimit(net)), net) = L.reallim_neg_eq(tf)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_sub(f: Fn[a, real], g: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net), hg=real_continuous(g, net))
    show(real_continuous(lambda x: f(x) - g(x), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    tg: tendsto_real(g, g(netlimit(net)), net) = by(L.real_continuous_def, hg)
    r: tendsto_real(lambda x: f(x) - g(x), f(netlimit(net)) - g(netlimit(net)), net) = L.reallim_sub(tf, tg)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_max(f: Fn[a, real], g: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net), hg=real_continuous(g, net))
    show(real_continuous(lambda x: max(f(x), g(x)), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    tg: tendsto_real(g, g(netlimit(net)), net) = by(L.real_continuous_def, hg)
    r: tendsto_real(lambda x: max(f(x), g(x)), max(f(netlimit(net)), g(netlimit(net))), net) = L.reallim_max(tf, tg)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_min(f: Fn[a, real], g: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net), hg=real_continuous(g, net))
    show(real_continuous(lambda x: min(f(x), g(x)), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    tg: tendsto_real(g, g(netlimit(net)), net) = by(L.real_continuous_def, hg)
    r: tendsto_real(lambda x: min(f(x), g(x)), min(f(netlimit(net)), g(netlimit(net))), net) = L.reallim_min(tf, tg)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_inv(f: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net), h0=~(f(netlimit(net)) == 0))
    show(real_continuous(lambda x: real_inverse(f(x)), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    r: tendsto_real(lambda x: real_inverse(f(x)), real_inverse(f(netlimit(net))), net) = L.reallim_inverse(tf, h0)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_div(f: Fn[a, real], g: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net), hg=real_continuous(g, net), h0=~(g(netlimit(net)) == 0))
    show(real_continuous(lambda x: f(x) / g(x), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    tg: tendsto_real(g, g(netlimit(net)), net) = by(L.real_continuous_def, hg)
    r: tendsto_real(lambda x: f(x) / g(x), f(netlimit(net)) / g(netlimit(net)), net) = L.reallim_div(tf, tg, h0)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_pow(f: Fn[a, real], n: nat, net: "'a net"):
    given(hf=real_continuous(f, net))
    show(real_continuous(lambda x: power(f(x), n), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    r: tendsto_real(lambda x: power(f(x), n), power(f(netlimit(net)), n), net) = L.reallim_pow(tf)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_abs(f: Fn[a, real], net: "'a net"):
    given(hf=real_continuous(f, net))
    show(real_continuous(lambda x: abs(f(x)), net))
    tf: tendsto_real(f, f(netlimit(net)), net) = by(L.real_continuous_def, hf)
    r: tendsto_real(lambda x: abs(f(x)), abs(f(netlimit(net))), net) = L.reallim_abs(tf)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_within_tendsto(f: Fn[real, real], x: real, s: Set[real]):
    show(real_continuous(f, within(atreal(x), s)) == tendsto_real(f, f(x), within(atreal(x), s)))
    if trivial_limit(within(atreal(x), s)):
        t1: tendsto_real(f, f(netlimit(within(atreal(x), s))), within(atreal(x), s)) = L.reallim_trivial
        c1: real_continuous(f, within(atreal(x), s)) = by(L.real_continuous_def, t1)
        t2: tendsto_real(f, f(x), within(atreal(x), s)) = L.reallim_trivial
        r: real_continuous(f, within(atreal(x), s)) == tendsto_real(f, f(x), within(atreal(x), s)) = by(auto, c1, t2)
    else:
        n: netlimit(within(atreal(x), s)) == x = L.netlimit_within_atreal
        r: real_continuous(f, within(atreal(x), s)) == tendsto_real(f, f(netlimit(within(atreal(x), s))), within(atreal(x), s)) == tendsto_real(f, f(x), within(atreal(x), s)) = by(L.real_continuous_def, n)


@theorem(theory="realanalysis")
def real_continuous_inv_withinreal(a: real, f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous(f, within(atreal(a), s)), h0=~(f(a) == 0))
    show(real_continuous(lambda x: real_inverse(f(x)), within(atreal(a), s)))
    tf: tendsto_real(f, f(a), within(atreal(a), s)) = by(L.real_continuous_within_tendsto, hf)
    r: tendsto_real(lambda x: real_inverse(f(x)), real_inverse(f(a)), within(atreal(a), s)) = L.reallim_inverse(tf, h0)
    return by(L.real_continuous_within_tendsto, r)


@theorem(theory="realanalysis")
def real_continuous_div_withinreal(a: real, f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_continuous(f, within(atreal(a), s)), hg=real_continuous(g, within(atreal(a), s)), h0=~(g(a) == 0))
    show(real_continuous(lambda x: f(x) / g(x), within(atreal(a), s)))
    tf: tendsto_real(f, f(a), within(atreal(a), s)) = by(L.real_continuous_within_tendsto, hf)
    tg: tendsto_real(g, g(a), within(atreal(a), s)) = by(L.real_continuous_within_tendsto, hg)
    r: tendsto_real(lambda x: f(x) / g(x), f(a) / g(a), within(atreal(a), s)) = L.reallim_div(tf, tg, h0)
    return by(L.real_continuous_within_tendsto, r)


@theorem(theory="realanalysis")
def real_continuous_inv_atreal(a: real, f: Fn[real, real]):
    given(hf=real_continuous(f, atreal(a)), h0=~(f(a) == 0))
    show(real_continuous(lambda x: real_inverse(f(x)), atreal(a)))
    tf: tendsto_real(f, f(a), atreal(a)) = by(L.real_continuous_atreal, hf)
    r: tendsto_real(lambda x: real_inverse(f(x)), real_inverse(f(a)), atreal(a)) = L.reallim_inverse(tf, h0)
    return by(L.real_continuous_atreal, r)


@theorem(theory="realanalysis")
def real_continuous_div_atreal(a: real, f: Fn[real, real], g: Fn[real, real]):
    given(hf=real_continuous(f, atreal(a)), hg=real_continuous(g, atreal(a)), h0=~(g(a) == 0))
    show(real_continuous(lambda x: f(x) / g(x), atreal(a)))
    tf: tendsto_real(f, f(a), atreal(a)) = by(L.real_continuous_atreal, hf)
    tg: tendsto_real(g, g(a), atreal(a)) = by(L.real_continuous_atreal, hg)
    r: tendsto_real(lambda x: f(x) / g(x), f(a) / g(a), atreal(a)) = L.reallim_div(tf, tg, h0)
    return by(L.real_continuous_atreal, r)


@theorem(theory="realanalysis")
def real_continuous_on_neg(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: -f(x), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            r: real_continuous(lambda y: -f(y), within(atreal(x), s)) = L.real_continuous_neg
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_add(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hg=real_continuous_on(g, s))
    show(real_continuous_on(lambda x: f(x) + g(x), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    cg: all(implies(x in s, real_continuous(g, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hg)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            g1: real_continuous(g, within(atreal(x), s)) = cg
            r: real_continuous(lambda y: f(y) + g(y), within(atreal(x), s)) = L.real_continuous_add
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_mul(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hg=real_continuous_on(g, s))
    show(real_continuous_on(lambda x: f(x) * g(x), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    cg: all(implies(x in s, real_continuous(g, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hg)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            g1: real_continuous(g, within(atreal(x), s)) = cg
            r: real_continuous(lambda y: f(y) * g(y), within(atreal(x), s)) = L.real_continuous_mul
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_max(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hg=real_continuous_on(g, s))
    show(real_continuous_on(lambda x: max(f(x), g(x)), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    cg: all(implies(x in s, real_continuous(g, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hg)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            g1: real_continuous(g, within(atreal(x), s)) = cg
            r: real_continuous(lambda y: max(f(y), g(y)), within(atreal(x), s)) = L.real_continuous_max
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_min(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hg=real_continuous_on(g, s))
    show(real_continuous_on(lambda x: min(f(x), g(x)), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    cg: all(implies(x in s, real_continuous(g, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hg)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            g1: real_continuous(g, within(atreal(x), s)) = cg
            r: real_continuous(lambda y: min(f(y), g(y)), within(atreal(x), s)) = L.real_continuous_min
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_inv(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), h0=all(implies(x in s, ~(f(x) == 0)) for x in real))
    show(real_continuous_on(lambda x: real_inverse(f(x)), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            n0: ~(f(x) == 0) = h0
            r: real_continuous(lambda y: real_inverse(f(y)), within(atreal(x), s)) = L.real_continuous_inv_withinreal
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_div(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hg=real_continuous_on(g, s), h0=all(implies(x in s, ~(g(x) == 0)) for x in real))
    show(real_continuous_on(lambda x: f(x) / g(x), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    cg: all(implies(x in s, real_continuous(g, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hg)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            g1: real_continuous(g, within(atreal(x), s)) = cg
            n0: ~(g(x) == 0) = h0
            r: real_continuous(lambda y: f(y) / g(y), within(atreal(x), s)) = L.real_continuous_div_withinreal
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_pow(f: Fn[real, real], n: nat, s: Set[real]):
    given(hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: power(f(x), n), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            r: real_continuous(lambda y: power(f(y), n), within(atreal(x), s)) = L.real_continuous_pow
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_abs_compose(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: abs(f(x)), s))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    for x in real:
        if x in s:
            f1: real_continuous(f, within(atreal(x), s)) = cf
            r: real_continuous(lambda y: abs(f(y)), within(atreal(x), s)) = L.real_continuous_abs
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_abs(s: Set[real]):
    show(real_continuous_on(abs, s))
    for x in real:
        if x in s:
            for e in real:
                if 0 < e:
                    for x1 in real:
                        if x1 in s and abs(x1 - x) < e:
                            near: abs(x1 - x) < e = auto
                            r: abs(abs(x1) - abs(x)) < e = by(linarith, near)
                    both: 0 < e and all(implies(x1 in s and abs(x1 - x) < e, abs(abs(x1) - abs(x)) < e) for x1 in real) = auto
                    ex: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(abs(x1) - abs(x)) < e) for x1 in real) for d in real) = by(witness=e)
    return L.real_continuous_on_def


@theorem(theory="realanalysis")
def real_continuous_on_const(c: real, s: Set[real]):
    show(real_continuous_on(lambda x: c, s))
    for x in real:
        if x in s:
            r: real_continuous(lambda y: c, within(atreal(x), s)) = L.real_continuous_const
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_continuous_on_uminus(s: Set[real]):
    show(real_continuous_on(uminus, s))
    i: real_continuous_on(lambda x: x, s) = L.real_continuous_on_id
    for x in real:
        e: -real(1) * x == -x = ring
    m: real_continuous_on(lambda x: -real(1) * x, s) = L.real_continuous_on_lmul(i)
    fe: (lambda x: -real(1) * x) == uminus = L.extension
    c: real_continuous_on(lambda x: -real(1) * x, s) == real_continuous_on(uminus, s) == real_continuous_on(uminus, s) = by(fe, L.eq_refl)
    return by(auto, c, m)


@theorem(theory="realanalysis")
def real_continuous_on_subset(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(h=real_continuous_on(f, s), hs=t <= s)
    show(real_continuous_on(f, t))
    cf: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, h)
    for x in real:
        if x in t:
            xs: x in s = L.subsetE
            f1: real_continuous(f, within(atreal(x), s)) = cf
            f2: real_continuous(f, within(atreal(x), t)) = L.real_continuous_withinreal_subset
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="realanalysis")
def real_series_add(s: Set[nat], x: Fn[nat, real], x0: real, y: Fn[nat, real], y0: real):
    given(hx=real_sums(x, x0, s), hy=real_sums(y, y0, s))
    show(real_sums(lambda n: x(n) + y(n), x0 + y0, s))
    tx: tendsto_real(lambda n: sum(s & nat_interval(0, n), x), x0, sequentially) = by(L.real_sums_def, hx)
    ty: tendsto_real(lambda n: sum(s & nat_interval(0, n), y), y0, sequentially) = by(L.real_sums_def, hy)
    t: tendsto_real(lambda n: sum(s & nat_interval(0, n), x) + sum(s & nat_interval(0, n), y), x0 + y0, sequentially) = L.reallim_add(tx, ty)
    for n in nat:
        fi: finite(nat_interval(0, n)) = L.finite_natseg
        fo: finite(s) | finite(nat_interval(0, n)) = L.disjI2(fi)
        fin: finite(s & nat_interval(0, n)) = L.finite_inter
        e0: sum(s & nat_interval(0, n), lambda k: x(k) + y(k)) == sum(s & nat_interval(0, n), x) + sum(s & nat_interval(0, n), y) = L.sum_add
        e: sum(s & nat_interval(0, n), x) + sum(s & nat_interval(0, n), y) == sum(s & nat_interval(0, n), lambda k: x(k) + y(k)) = by(auto, e0)
    ev: eventually(lambda n: sum(s & nat_interval(0, n), x) + sum(s & nat_interval(0, n), y) == sum(s & nat_interval(0, n), lambda k: x(k) + y(k)), sequentially) = L.always_eventually
    r: tendsto_real(lambda n: sum(s & nat_interval(0, n), lambda k: x(k) + y(k)), x0 + y0, sequentially) = L.reallim_transform_eventually(ev, t)
    return by(L.real_sums_def, r)


@theorem(theory="realanalysis")
def real_summable_add(s: Set[nat], x: Fn[nat, real], y: Fn[nat, real]):
    given(hx=real_summable(s, x), hy=real_summable(s, y))
    show(real_summable(s, lambda n: x(n) + y(n)))
    ex: any(real_sums(x, l, s) for l in real) = by(L.real_summable_def, hx)
    ey: any(real_sums(y, l, s) for l in real) = by(L.real_summable_def, hy)
    x0 = choose(ex)
    y0 = choose(ey)
    r: real_sums(lambda n: x(n) + y(n), x0 + y0, s) = L.real_series_add
    return L.real_sums_summable


@theorem(theory="realanalysis")
def real_series_sub(s: Set[nat], x: Fn[nat, real], x0: real, y: Fn[nat, real], y0: real):
    given(hx=real_sums(x, x0, s), hy=real_sums(y, y0, s))
    show(real_sums(lambda n: x(n) - y(n), x0 - y0, s))
    tx: tendsto_real(lambda n: sum(s & nat_interval(0, n), x), x0, sequentially) = by(L.real_sums_def, hx)
    ty: tendsto_real(lambda n: sum(s & nat_interval(0, n), y), y0, sequentially) = by(L.real_sums_def, hy)
    t: tendsto_real(lambda n: sum(s & nat_interval(0, n), x) - sum(s & nat_interval(0, n), y), x0 - y0, sequentially) = L.reallim_sub(tx, ty)
    for n in nat:
        fi: finite(nat_interval(0, n)) = L.finite_natseg
        fo: finite(s) | finite(nat_interval(0, n)) = L.disjI2(fi)
        fin: finite(s & nat_interval(0, n)) = L.finite_inter
        e0: sum(s & nat_interval(0, n), lambda k: x(k) - y(k)) == sum(s & nat_interval(0, n), x) - sum(s & nat_interval(0, n), y) = L.sum_sub
        e: sum(s & nat_interval(0, n), x) - sum(s & nat_interval(0, n), y) == sum(s & nat_interval(0, n), lambda k: x(k) - y(k)) = by(auto, e0)
    ev: eventually(lambda n: sum(s & nat_interval(0, n), x) - sum(s & nat_interval(0, n), y) == sum(s & nat_interval(0, n), lambda k: x(k) - y(k)), sequentially) = L.always_eventually
    r: tendsto_real(lambda n: sum(s & nat_interval(0, n), lambda k: x(k) - y(k)), x0 - y0, sequentially) = L.reallim_transform_eventually(ev, t)
    return by(L.real_sums_def, r)


@theorem(theory="realanalysis")
def real_summable_sub(s: Set[nat], x: Fn[nat, real], y: Fn[nat, real]):
    given(hx=real_summable(s, x), hy=real_summable(s, y))
    show(real_summable(s, lambda n: x(n) - y(n)))
    ex: any(real_sums(x, l, s) for l in real) = by(L.real_summable_def, hx)
    ey: any(real_sums(y, l, s) for l in real) = by(L.real_summable_def, hy)
    x0 = choose(ex)
    y0 = choose(ey)
    r: real_sums(lambda n: x(n) - y(n), x0 - y0, s) = L.real_series_sub
    return L.real_sums_summable


@theorem(theory="realanalysis")
def real_summable_neg(s: Set[nat], x: Fn[nat, real]):
    given(hx=real_summable(s, x))
    show(real_summable(s, lambda n: -x(n)))
    ex: any(real_sums(x, l, s) for l in real) = by(L.real_summable_def, hx)
    x0 = choose(ex)
    r: real_sums(lambda n: -x(n), -x0, s) = L.real_series_neg
    return L.real_sums_summable


@theorem(theory="realanalysis")
def real_summable_eq(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat]):
    given(h=all(implies(x in s, f(x) == g(x)) for x in nat), hf=real_summable(s, f))
    show(real_summable(s, g))
    ex: any(real_sums(f, l, s) for l in real) = by(L.real_summable_def, hf)
    l = choose(ex)
    r: real_sums(g, l, s) = L.real_sums_eq
    return L.real_sums_summable


@theorem(theory="realanalysis")
def real_infsum_0(s: Set[nat]):
    show(real_infsum(s, lambda n: real(0)) == 0)
    z: real_sums(lambda n: real(0), 0, s) = L.real_series_0
    return L.real_infsum_unique


@theorem(theory="realanalysis")
def real_infsum_add(s: Set[nat], x: Fn[nat, real], y: Fn[nat, real]):
    given(hx=real_summable(s, x), hy=real_summable(s, y))
    show(real_infsum(s, lambda n: x(n) + y(n)) == real_infsum(s, x) + real_infsum(s, y))
    sx: real_sums(x, real_infsum(s, x), s) = L.real_sums_infsum
    sy: real_sums(y, real_infsum(s, y), s) = L.real_sums_infsum
    r: real_sums(lambda n: x(n) + y(n), real_infsum(s, x) + real_infsum(s, y), s) = L.real_series_add
    return L.real_infsum_unique


@theorem(theory="realanalysis")
def real_infsum_sub(s: Set[nat], x: Fn[nat, real], y: Fn[nat, real]):
    given(hx=real_summable(s, x), hy=real_summable(s, y))
    show(real_infsum(s, lambda n: x(n) - y(n)) == real_infsum(s, x) - real_infsum(s, y))
    sx: real_sums(x, real_infsum(s, x), s) = L.real_sums_infsum
    sy: real_sums(y, real_infsum(s, y), s) = L.real_sums_infsum
    r: real_sums(lambda n: x(n) - y(n), real_infsum(s, x) - real_infsum(s, y), s) = L.real_series_sub
    return L.real_infsum_unique


@theorem(theory="realanalysis")
def real_infsum_lmul(c: real, s: Set[nat], x: Fn[nat, real]):
    given(hx=real_summable(s, x))
    show(real_infsum(s, lambda n: c * x(n)) == c * real_infsum(s, x))
    sx: real_sums(x, real_infsum(s, x), s) = L.real_sums_infsum
    r: real_sums(lambda n: c * x(n), c * real_infsum(s, x), s) = L.real_series_lmul
    return L.real_infsum_unique


@theorem(theory="realanalysis")
def real_infsum_neg(s: Set[nat], x: Fn[nat, real]):
    given(hx=real_summable(s, x))
    show(real_infsum(s, lambda n: -x(n)) == -real_infsum(s, x))
    sx: real_sums(x, real_infsum(s, x), s) = L.real_sums_infsum
    r: real_sums(lambda n: -x(n), -real_infsum(s, x), s) = L.real_series_neg
    return L.real_infsum_unique


@theorem(theory="realanalysis")
def real_continuous_trivial_limit(f: Fn[a, real], net: "'a net"):
    given(h=trivial_limit(net))
    show(real_continuous(f, net))
    t: tendsto_real(f, f(netlimit(net)), net) = L.reallim_trivial
    return by(L.real_continuous_def, t)


@theorem(theory="realanalysis")
def real_continuous_on_eq(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, f(x) == g(x)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(g, s))
    D: all(implies(x in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(L.real_continuous_on_def, hf)
    for x in real:
        if x in s:
            ex: f(x) == g(x) = h
            Dx: all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real) = D
            for e in real:
                if 0 < e:
                    De: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = Dx
                    d = choose(De)
                    for x1 in real:
                        if x1 in s and abs(x1 - x) < d:
                            in1: x1 in s = auto
                            e1: f(x1) == g(x1) = h
                            c: abs(f(x1) - f(x)) < e = auto
                            r: abs(g(x1) - g(x)) < e = by(linarith, ex, e1, c)
                    both: 0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(g(x1) - g(x)) < e) for x1 in real) = auto
                    res: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(g(x1) - g(x)) < e) for x1 in real) for d in real) = by(witness=d)
    return L.real_continuous_on_def


# The facts about nets that follow from the certified imports ``eventually_atreal_conj``,
# ``eventually_within_imp`` and ``real_continuous_withinreal1_conj``.


@theorem(theory="realanalysis")
def eventually_atreal(a: real, p: Pred[real]):
    show(eventually(p, atreal(a)) == any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, p(x))) for x in real) for d in real))
    src: eventually(p, atreal(a)) == any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real) = L.eventually_atreal_conj
    if eventually(p, atreal(a)):
        h1: any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real) = src
        d = choose(h1)
        for x in real:
            if 0 < abs(x - a):
                if abs(x - a) < d:
                    c: 0 < abs(x - a) and abs(x - a) < d = auto
                    px: p(x) = auto
        both: 0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, p(x))) for x in real) = auto
        r: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, p(x))) for x in real) for d in real) = by(witness=d)
    if any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, p(x))) for x in real) for d in real):
        h2: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, p(x))) for x in real) for d in real)
        d = choose(h2)
        for x in real:
            if 0 < abs(x - a) and abs(x - a) < d:
                px: p(x) = auto
        both: 0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) = auto
        ex: any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real) = by(witness=d)
        r: eventually(p, atreal(a)) = L.eventually_atreal_conj
    return auto


@theorem(theory="realanalysis")
def eventually_withinreal(a: real, p: Pred[real], s: Set[real]):
    show(eventually(p, within(atreal(a), s)) == any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) for d in real))
    if eventually(p, within(atreal(a), s)):
        w: eventually(lambda x: implies(x in s, p(x)), atreal(a)) = L.eventually_within_imp
        h1: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, implies(x in s, p(x)))) for x in real) for d in real) = L.eventually_atreal
        d = choose(h1)
        for x in real:
            if x in s:
                if 0 < abs(x - a):
                    if abs(x - a) < d:
                        px: p(x) = auto
        both: 0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) = auto
        r: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) for d in real) = by(witness=d)
    if any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) for d in real):
        h2: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) for d in real)
        d = choose(h2)
        for x in real:
            if 0 < abs(x - a):
                if abs(x - a) < d:
                    if x in s:
                        px: p(x) = auto
        both: 0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, implies(x in s, p(x)))) for x in real) = auto
        ex: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, implies(x in s, p(x)))) for x in real) for d in real) = by(witness=d)
        w: eventually(lambda x: implies(x in s, p(x)), atreal(a)) = L.eventually_atreal
        r: eventually(p, within(atreal(a), s)) = L.eventually_within_imp
    return auto


@theorem(theory="realanalysis")
def reallim_sequentially_within(f: Fn[nat, real], l: real, s: Set[nat]):
    given(h=tendsto_real(f, l, sequentially))
    show(tendsto_real(f, l, within(sequentially, s)))
    ev: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, sequentially)) for e in real) = by(L.tendsto_real_def, h)
    for e in real:
        if 0 < e:
            e1: eventually(lambda x: abs(f(x) - l) < e, sequentially) = ev
            for x in nat:
                if abs(f(x) - l) < e:
                    k: implies(x in s, abs(f(x) - l) < e) = auto
            e2: eventually(lambda x: implies(x in s, abs(f(x) - l) < e), sequentially) = L.eventually_mono
            e3: eventually(lambda x: abs(f(x) - l) < e, within(sequentially, s)) = L.eventually_within_imp
    return L.tendsto_real_def


@theorem(theory="realanalysis")
def real_continuous_withinreal1(f: Fn[real, real], s: Set[real], x: real):
    show(real_continuous(f, within(atreal(x), s)) == all(implies(0 < e, any(0 < d and all(implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real)) for e in real))
    if real_continuous(f, within(atreal(x), s)):
        h1: all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real) = L.real_continuous_withinreal1_conj
        for e in real:
            if 0 < e:
                ex: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = h1
                d = choose(ex)
                for x1 in real:
                    if x1 in s:
                        if abs(x1 - x) < d:
                            c: x1 in s and abs(x1 - x) < d = auto
                            lt: abs(f(x1) - f(x)) < e = auto
                both: 0 < d and all(implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) = auto
                r: any(0 < d and all(implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real) = by(witness=d)
    if all(implies(0 < e, any(0 < d and all(implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real)) for e in real):
        h2: all(implies(0 < e, any(0 < d and all(implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real)) for e in real)
        for e in real:
            if 0 < e:
                ex: any(0 < d and all(implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e)) for x1 in real) for d in real) = h2
                d = choose(ex)
                for x1 in real:
                    if x1 in s and abs(x1 - x) < d:
                        lt: abs(f(x1) - f(x)) < e = auto
                both: 0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) = auto
                r: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=d)
        res: real_continuous(f, within(atreal(x), s)) = L.real_continuous_withinreal1_conj
    return auto


# Two statements that are stored after the facts they follow from:
# ``real_continuous_withinreal`` after ``real_continuous_within_tendsto`` (the same fact,
# proved where the net limit is known), ``real_continuous_attains_sup`` after
# ``real_continuous_attains_inf``.


@theorem(theory="realanalysis")
def real_continuous_withinreal(f: Fn[real, real], x: real, s: Set[real]):
    show(real_continuous(f, within(atreal(x), s)) == tendsto_real(f, f(x), within(atreal(x), s)))
    return L.real_continuous_within_tendsto


@theorem(theory="realanalysis")
def real_continuous_attains_sup(f: Fn[real, real], s: Set[real]):
    given(hc=real_compact(s), hn=~(s == empty_set), hf=real_continuous_on(f, s))
    show(any(x in s and all(implies(y in s, f(y) <= f(x)) for y in real) for x in real))
    n: real_continuous_on(lambda x: -f(x), s) = L.real_continuous_on_neg
    ex: any(x in s and all(implies(y in s, -f(x) <= -f(y)) for y in real) for x in real) = L.real_continuous_attains_inf(hc, hn, n)
    x = choose(ex)
    B: all(implies(y in s, -f(x) <= -f(y)) for y in real) = auto
    for y in real:
        if y in s:
            b: -f(x) <= -f(y) = B
            r: f(y) <= f(x) = linarith
    both: x in s and all(implies(y in s, f(y) <= f(x)) for y in real) = auto
    return by(witness=x)



# Series with bounded partial sums, Dirichlet's test and Abel's lemma. The set of partial sums
# ``{y. ∃n. y = sum {k..n} f}`` is HOL Light's ``{sum(k..n) f | n IN (:num)}``.

NEW += [
    ("real_summable_imp__bounded", {"name": "real_bounded_range", "ty": "thm", "vars": {"u": "nat ⇒ real"},
                                    "prop": "real_bounded ({y. ∃n. y = u n}) ⟷ (∃B. ∀n. abs (u n) ≤ B)"}),
    ("real_bounded_range", {"name": "abs_partial_sum_le", "ty": "thm",
                            "vars": {"f": "nat ⇒ real", "k": "nat", "m": "nat", "n": "nat"},
                            "prop": "n ≤ m ⟶ abs (sum ({k..n}) f) ≤ sum ({k..m}) (λi. abs (f i))"}),
    ("real_summable_imp_real_sums_bounded", {"name": "partial_sums_from_0_bounded", "ty": "thm",
                                             "vars": {"B": "real", "f": "nat ⇒ real", "k": "nat"},
                                             "prop": "(∀n. abs (sum ({k..n}) f) ≤ B) ⟶ (∃C. ∀n. abs (sum ({0..n}) f) ≤ C)"}),
    ("bounded_partial_real_sums", {"name": "antitone_from_add", "ty": "thm",
                                   "vars": {"N": "nat", "d": "nat", "g": "nat ⇒ real", "i": "nat"},
                                   "prop": "(∀i. N ≤ i ⟶ g (Suc i) ≤ g i) ⟶ N ≤ i ⟶ g (i + d) ≤ g i"}),
    ("antitone_from_add", {"name": "antitone_to_0_nonneg", "ty": "thm",
                           "vars": {"N": "nat", "g": "nat ⇒ real", "i": "nat"},
                           "prop": "(∀i. N ≤ i ⟶ g (Suc i) ≤ g i) ⟶ tendsto_real g 0 sequentially ⟶ N ≤ i ⟶ 0 ≤ g i"}),
    ("antitone_to_0_nonneg", {"name": "abel_step", "ty": "thm",
                              "vars": {"B": "real", "a": "real", "b": "real", "c": "real", "s": "real", "t": "real", "u": "real", "x": "real"},
                              "prop": "abs s ≤ B ⟶ c ≤ b ⟶ abs (u - b * t) ≤ B * (a - b) ⟶ s = t + x ⟶ abs (u + b * x - c * s) ≤ B * (a - c)"}),
    ("abel_step", {"name": "abel_summation_bound", "ty": "thm",
                              "vars": {"B": "real", "d": "nat", "f": "nat ⇒ real", "g": "nat ⇒ real", "p": "nat"},
                              "prop": "(∀j. abs (sum ({p..j}) f) ≤ B) ⟶ (∀i. p ≤ i ⟶ g (Suc i) ≤ g i) ⟶ abs (sum ({p..p + d}) (λi. g i * f i) - g (p + d + 1) * sum ({p..p + d}) f) ≤ B * (g p - g (p + d + 1))"}),
    ("abel_summation_bound", {"name": "dirichlet_tail", "ty": "thm",
                              "vars": {"B": "real", "N": "nat", "f": "nat ⇒ real", "g": "nat ⇒ real", "n": "nat", "p": "nat"},
                              "prop": "(∀j. abs (sum ({p..j}) f) ≤ B) ⟶ (∀i. N ≤ i ⟶ g (Suc i) ≤ g i) ⟶ tendsto_real g 0 sequentially ⟶ N ≤ p ⟶ abs (sum ({p..n}) (λi. g i * f i)) ≤ B * g p"}),
]


@theorem(theory="realanalysis")
def real_bounded_range(u: Fn[nat, real]):
    show(real_bounded({y for y in real if any(y == u(n) for n in nat)}) == any(all(abs(u(n)) <= B for n in nat) for B in real))
    if real_bounded({y for y in real if any(y == u(n) for n in nat)}):
        ex: any(all(implies(y in {y for y in real if any(y == u(n) for n in nat)}, abs(y) <= B) for y in real) for B in real) = L.real_bounded_def
        B = choose(ex)
        for n in nat:
            r: u(n) == u(n) = L.eq_refl
            w: any(u(n) == u(m) for m in nat) = by(witness=n)
            i: u(n) in {y for y in real if any(y == u(n) for n in nat)} = L.member_collect
            b: abs(u(n)) <= B = auto
        fwd: any(all(abs(u(n)) <= B for n in nat) for B in real) = by(witness=B)
    if any(all(abs(u(n)) <= B for n in nat) for B in real):
        ex: any(all(abs(u(n)) <= B for n in nat) for B in real)
        B = choose(ex)
        for y in real:
            if y in {y for y in real if any(y == u(n) for n in nat)}:
                mc: (y in {y for y in real if any(y == u(n) for n in nat)}) == any(y == u(n) for n in nat) = L.member_collect
                w: any(y == u(n) for n in nat) = auto
                n = choose(w)
                c: abs(u(n)) <= B = auto
                b: abs(y) <= B = auto
        e2: any(all(implies(y in {y for y in real if any(y == u(n) for n in nat)}, abs(y) <= B) for y in real) for B in real) = by(witness=B)
        bwd: real_bounded({y for y in real if any(y == u(n) for n in nat)}) = L.real_bounded_def
    return auto


@theorem(theory="realanalysis")
def abs_partial_sum_le(f: Fn[nat, real], k: nat, m: nat, n: nat):
    given(h=n <= m)
    show(abs(sum(nat_interval(k, n), f)) <= sum(nat_interval(k, m), lambda i: abs(f(i))))
    a: abs(sum(nat_interval(k, n), f)) <= sum(nat_interval(k, n), lambda i: abs(f(i))) = L.sum_abs_natseg
    fin: finite(nat_interval(k, m)) = L.finite_natseg
    kk: k <= k = linarith
    kn: k <= k and n <= m = L.conjI(kk, h)
    c: n < k or (k <= k and n <= m) = L.disjI2(kn)
    sub: nat_interval(k, n) <= nat_interval(k, m) = L.subset_natseg
    for x in nat:
        if x in nat_interval(k, m) - nat_interval(k, n):
            pos: 0 <= abs(f(x)) = L.real_abs_pos
    b: sum(nat_interval(k, n), lambda i: abs(f(i))) <= sum(nat_interval(k, m), lambda i: abs(f(i))) = L.sum_subset_simple(fin, sub, pos)
    return by(linarith, a, b)


@theorem(theory="realanalysis")
def real_summable_imp_real_sums_bounded(f: Fn[nat, real], k: nat):
    given(h=real_summable(from_(k), f))
    show(real_bounded({y for y in real if any(y == sum(nat_interval(k, n), f) for n in nat)}))
    ex: any(real_sums(f, l, from_(k)) for l in real) = by(L.real_summable_def, h)
    l = choose(ex)
    t: tendsto_real(lambda n: sum(nat_interval(k, n), f), l, sequentially) = L.real_series_from
    lim: all(implies(0 < e, any(all(implies(N <= n, abs(sum(nat_interval(k, n), f) - l) < e) for n in nat) for N in nat)) for e in real) = L.reallim_sequentially
    one: 0 < real(1) = linarith
    near: any(all(implies(N <= n, abs(sum(nat_interval(k, n), f) - l) < real(1)) for n in nat) for N in nat) = lim
    N, close = choose(near)
    for n in nat:
        p: abs(sum(nat_interval(k, N), f)) <= sum(nat_interval(k, N), lambda i: abs(f(i))) = L.sum_abs_natseg
        if N <= n:
            c: abs(sum(nat_interval(k, n), f) - l) < real(1) = close
            b: abs(sum(nat_interval(k, n), f)) <= abs(l) + 1 + sum(nat_interval(k, N), lambda i: abs(f(i))) = by(arith, c, p)
        else:
            le: n <= N = linarith
            q: abs(sum(nat_interval(k, n), f)) <= sum(nat_interval(k, N), lambda i: abs(f(i))) = L.abs_partial_sum_le
            b: abs(sum(nat_interval(k, n), f)) <= abs(l) + 1 + sum(nat_interval(k, N), lambda i: abs(f(i))) = by(arith, q)
    bd: any(all(abs(sum(nat_interval(k, n), f)) <= B for n in nat) for B in real) = by(witness=abs(l) + 1 + sum(nat_interval(k, N), lambda i: abs(f(i))))
    return by(L.real_bounded_range, bd)


@theorem(theory="realanalysis")
def partial_sums_from_0_bounded(B: real, f: Fn[nat, real], k: nat):
    given(h=all(abs(sum(nat_interval(k, n), f)) <= B for n in nat))
    show(any(all(abs(sum(nat_interval(0, n), f)) <= C for n in nat) for C in real))
    p: abs(sum(nat_interval(0, k), f)) <= sum(nat_interval(0, k), lambda i: abs(f(i))) = L.sum_abs_natseg
    b0: abs(sum(nat_interval(k, k), f)) <= B = h
    for n in nat:
        if n <= k:
            q: abs(sum(nat_interval(0, n), f)) <= sum(nat_interval(0, k), lambda i: abs(f(i))) = L.abs_partial_sum_le
            b: abs(sum(nat_interval(0, n), f)) <= sum(nat_interval(0, k), lambda i: abs(f(i))) + 2 * B = by(arith, q, b0)
        else:
            kn: k <= n = linarith
            z: 0 <= k + 1 = linarith
            k1: k <= k + 1 = linarith
            s1: sum(nat_interval(0, k), f) + sum(nat_interval(k + 1, n), f) == sum(nat_interval(0, n), f) = L.sum_combine_r
            s2: sum(nat_interval(k, k), f) + sum(nat_interval(k + 1, n), f) == sum(nat_interval(k, n), f) = L.sum_combine_r
            bn: abs(sum(nat_interval(k, n), f)) <= B = h
            b: abs(sum(nat_interval(0, n), f)) <= sum(nat_interval(0, k), lambda i: abs(f(i))) + 2 * B = by(arith, s1, s2, bn, b0, p)
    return by(witness=sum(nat_interval(0, k), lambda i: abs(f(i))) + 2 * B)


@theorem(theory="realanalysis")
def bounded_partial_real_sums(f: Fn[nat, real], k: nat):
    given(h=real_bounded({y for y in real if any(y == sum(nat_interval(k, n), f) for n in nat)}))
    show(real_bounded({y for y in real if any(any(y == sum(nat_interval(m, n), f) for n in nat) for m in nat)}))
    ex: any(all(abs(sum(nat_interval(k, n), f)) <= B for n in nat) for B in real) = L.real_bounded_range
    B, hB = choose(ex)
    ex0: any(all(abs(sum(nat_interval(0, n), f)) <= C for n in nat) for C in real) = L.partial_sums_from_0_bounded
    C, hC = choose(ex0)
    c0: abs(sum(nat_interval(0, 0), f)) <= C = hC
    for m in nat:
        for n in nat:
            cn: abs(sum(nat_interval(0, n), f)) <= C = hC
            if n < m:
                z: sum(nat_interval(m, n), f) == 0 = L.sum_triv_natseg
                b: abs(sum(nat_interval(m, n), f)) <= 2 * C = by(arith, z, c0)
            else:
                if m == 0:
                    e: sum(nat_interval(m, n), f) == sum(nat_interval(0, n), f) = auto
                    b: abs(sum(nat_interval(m, n), f)) <= 2 * C = by(arith, e, cn, c0)
                else:
                    m0: 0 < m = auto
                    z: 0 <= m = linarith
                    mn: m <= n + 1 = linarith
                    s: sum(nat_interval(0, m - 1), f) + sum(nat_interval(m, n), f) == sum(nat_interval(0, n), f) = L.sum_combine_l
                    cm: abs(sum(nat_interval(0, m - 1), f)) <= C = hC
                    b: abs(sum(nat_interval(m, n), f)) <= 2 * C = by(arith, s, cn, cm)
            bb: abs(sum(nat_interval(m, n), f)) <= 2 * C = auto
    for y in real:
        if y in {y for y in real if any(any(y == sum(nat_interval(m, n), f) for n in nat) for m in nat)}:
            mc: (y in {y for y in real if any(any(y == sum(nat_interval(m, n), f) for n in nat) for m in nat)}) == any(any(y == sum(nat_interval(m, n), f) for n in nat) for m in nat) = L.member_collect
            w: any(any(y == sum(nat_interval(m, n), f) for n in nat) for m in nat) = auto
            m, w1 = choose(w)
            n, w2 = choose(w1)
            c: abs(sum(nat_interval(m, n), f)) <= 2 * C = bb
            r: abs(y) <= 2 * C = auto
    e2: any(all(implies(y in {y for y in real if any(any(y == sum(nat_interval(m, n), f) for n in nat) for m in nat)}, abs(y) <= B) for y in real) for B in real) = by(witness=2 * C)
    return L.real_bounded_def


@theorem(theory="realanalysis")
def antitone_from_add(N: nat, d: nat, g: Fn[nat, real], i: nat):
    given(h=all(implies(N <= i, g(Suc(i)) <= g(i)) for i in nat), hi=N <= i)
    show(g(i + d) <= g(i))
    match d:
        case 0:
            e: i + 0 == i = auto
            r: g(i) <= g(i) = linarith
            return by(e, r)
        case Suc(m):
            ih = antitone_from_add(N, m, g, i)
            le: N <= i + m = linarith
            s: g(i + m + 1) <= g(i + m) = h
            e: i + m + 1 == i + (m + 1) = auto
            s1: g(i + (m + 1)) <= g(i + m) = by(e, s)
            return by(linarith, s1, ih)


@theorem(theory="realanalysis")
def antitone_to_0_nonneg(N: nat, g: Fn[nat, real], i: nat):
    given(h=all(implies(N <= i, g(Suc(i)) <= g(i)) for i in nat), t=tendsto_real(g, 0, sequentially), hi=N <= i)
    show(0 <= g(i))
    lim: all(implies(0 < e, any(all(implies(M <= n, abs(g(n) - 0) < e) for n in nat) for M in nat)) for e in real) = L.reallim_sequentially
    if g(i) < 0:
        pos: 0 < -g(i) = by(linarith)
        ex: any(all(implies(M <= n, abs(g(n) - 0) < -g(i)) for n in nat) for M in nat) = lim
        M, near = choose(ex)
        le: M <= i + M = linarith
        c: abs(g(i + M) - 0) < -g(i) = near
        m = L.antitone_from_add(h, hi, d=M)
        no: False = by(arith, c, m)
    return by(arith, no)


@theorem(theory="realanalysis")
def abel_step(B: real, a: real, b: real, c: real, s: real, t: real, u: real, x: real):
    given(hs=abs(s) <= B, hc=c <= b, hu=abs(u - b * t) <= B * (a - b), e=s == t + x)
    show(abs(u + b * x - c * s) <= B * (a - c))
    v: u + b * x - c * (t + x) == (u - b * t) + (b - c) * (t + x) = ring
    v1: u + b * x - c * s == u + b * x - c * (t + x) == (u - b * t) + (b - c) * (t + x) == (u - b * t) + (b - c) * s = by(e, v, e)
    nn: 0 <= b - c = by(linarith, hc)
    m: abs((b - c) * s) == abs(b - c) * abs(s) = L.real_abs_mul
    p: abs(b - c) == b - c = by(arith, nn)
    le: (b - c) * abs(s) <= (b - c) * B = L.real_le_lmul(nn, hs)
    k: abs((b - c) * s) <= (b - c) * B = by(auto, m, p, le)
    d: B * (a - b) + (b - c) * B == B * (a - c) = ring
    return by(arith, v1, hu, k, d)


@theorem(theory="realanalysis")
def abel_summation_bound(B: real, d: nat, f: Fn[nat, real], g: Fn[nat, real], p: nat):
    given(h=all(abs(sum(nat_interval(p, j), f)) <= B for j in nat), hg=all(implies(p <= i, g(Suc(i)) <= g(i)) for i in nat))
    show(abs(sum(nat_interval(p, p + d), lambda i: g(i) * f(i)) - g(p + d + 1) * sum(nat_interval(p, p + d), f)) <= B * (g(p) - g(p + d + 1)))
    match d:
        case 0:
            q: Suc(p) == p + 1 = auto
            e: p + 0 == p = auto
            s1: sum(nat_interval(p, p), lambda i: g(i) * f(i)) == g(p) * f(p) == 0 + g(p) * f(p) = by(L.sum_sing_natseg, linarith)
            s2: sum(nat_interval(p, p), f) == f(p) = L.sum_sing_natseg
            b: abs(sum(nat_interval(p, p), f)) <= B = h
            pp: p <= p = linarith
            m0: g(Suc(p)) <= g(p) = hg
            m1: g(p + 1) <= g(p) = by(q, m0)
            z: abs(0 - g(p) * 0) <= B * (g(p) - g(p)) = arith
            s3: sum(nat_interval(p, p), f) == 0 + f(p) = by(linarith, s2)
            r0 = L.abel_step(b, m1, z, s3)
            r1: abs(sum(nat_interval(p, p), lambda i: g(i) * f(i)) - g(p + 1) * sum(nat_interval(p, p), f)) <= B * (g(p) - g(p + 1)) = by(s1, r0)
            return by(e, r1)
        case Suc(m):
            ih = abel_summation_bound(B, m, f, g, p)
            q0: p + (m + 1) == p + m + 1 = auto
            n1: p + m + 1 - 1 == p + m = auto
            pos: 0 < p + m + 1 = linarith
            le: p <= p + m + 1 = linarith
            s1: sum(nat_interval(p, p + m + 1), lambda i: g(i) * f(i)) == sum(nat_interval(p, p + m + 1 - 1), lambda i: g(i) * f(i)) + g(p + m + 1) * f(p + m + 1) == sum(nat_interval(p, p + m), lambda i: g(i) * f(i)) + g(p + m + 1) * f(p + m + 1) = by(L.sum_clauses_right(pos, le), n1)
            s2: sum(nat_interval(p, p + m + 1), f) == sum(nat_interval(p, p + m + 1 - 1), f) + f(p + m + 1) == sum(nat_interval(p, p + m), f) + f(p + m + 1) = by(L.sum_clauses_right(pos, le), n1)
            b: abs(sum(nat_interval(p, p + m + 1), f)) <= B = h
            mo: g(p + m + 1 + 1) <= g(p + m + 1) = hg
            r0 = L.abel_step(b, mo, ih, s2)
            r1: abs(sum(nat_interval(p, p + m + 1), lambda i: g(i) * f(i)) - g(p + m + 1 + 1) * sum(nat_interval(p, p + m + 1), f)) <= B * (g(p) - g(p + m + 1 + 1)) = by(s1, r0)
            return by(q0, r1)


@theorem(theory="realanalysis")
def dirichlet_tail(B: real, N: nat, f: Fn[nat, real], g: Fn[nat, real], n: nat, p: nat):
    given(h=all(abs(sum(nat_interval(p, j), f)) <= B for j in nat), mono=all(implies(N <= i, g(Suc(i)) <= g(i)) for i in nat),
          t=tendsto_real(g, 0, sequentially), hp=N <= p)
    show(abs(sum(nat_interval(p, n), lambda i: g(i) * f(i))) <= B * g(p))
    b0: abs(sum(nat_interval(p, p), f)) <= B = h
    B0: 0 <= B = by(arith, b0)
    g0: 0 <= g(p) = L.antitone_to_0_nonneg(mono, t, hp)
    if n < p:
        z: sum(nat_interval(p, n), lambda i: g(i) * f(i)) == 0 = L.sum_triv_natseg
        nn: 0 <= B * g(p) = L.real_le_mul(B0, g0)
        r: abs(sum(nat_interval(p, n), lambda i: g(i) * f(i))) <= B * g(p) = by(arith, z, nn)
    else:
        for i in nat:
            if p <= i:
                Ni: N <= i = linarith
                mi: g(Suc(i)) <= g(i) = mono
        w: p + (n - p) == n = linarith
        a0 = L.abel_summation_bound(h, mi, d=n - p)
        a1: abs(sum(nat_interval(p, n), lambda i: g(i) * f(i)) - g(n + 1) * sum(nat_interval(p, n), f)) <= B * (g(p) - g(n + 1)) = by(w, a0)
        Nn: N <= n + 1 = linarith
        g1: 0 <= g(n + 1) = L.antitone_to_0_nonneg(mono, t, Nn)
        b1: abs(sum(nat_interval(p, n), f)) <= B = h
        m: abs(g(n + 1) * sum(nat_interval(p, n), f)) == abs(g(n + 1)) * abs(sum(nat_interval(p, n), f)) = L.real_abs_mul
        q: abs(g(n + 1)) == g(n + 1) = by(arith, g1)
        le: g(n + 1) * abs(sum(nat_interval(p, n), f)) <= g(n + 1) * B = L.real_le_lmul(g1, b1)
        k: abs(g(n + 1) * sum(nat_interval(p, n), f)) <= g(n + 1) * B = by(auto, m, q, le)
        for u in real:
            for v in real:
                d0: B * (u - v) + v * B == B * u = ring
        d: B * (g(p) - g(n + 1)) + g(n + 1) * B == B * g(p) = d0
        r: abs(sum(nat_interval(p, n), lambda i: g(i) * f(i))) <= B * g(p) = by(arith, a1, k, d)
    return auto


@theorem(theory="realanalysis")
def real_series_dirichlet(N: nat, f: Fn[nat, real], g: Fn[nat, real], k: nat, m: nat):
    given(h=real_bounded({y for y in real if any(y == sum(nat_interval(m, n), f) for n in nat)}),
          hg=all(implies(N <= i, g(Suc(i)) <= g(i)) for i in nat) and tendsto_real(g, 0, sequentially))
    show(real_summable(from_(k), lambda n: g(n) * f(n)))
    mono: all(implies(N <= i, g(Suc(i)) <= g(i)) for i in nat) = auto
    t: tendsto_real(g, 0, sequentially) = auto
    lim: all(implies(0 < e, any(all(implies(M <= n, abs(g(n) - 0) < e) for n in nat) for M in nat)) for e in real) = L.reallim_sequentially
    hb: real_bounded({y for y in real if any(any(y == sum(nat_interval(p, n), f) for n in nat) for p in nat)}) = L.bounded_partial_real_sums
    ex: any(0 < B and all(implies(y in {y for y in real if any(any(y == sum(nat_interval(p, n), f) for n in nat) for p in nat)}, abs(y) <= B) for y in real) for B in real) = L.real_bounded_pos
    B = choose(ex)
    B0: 0 < B = auto
    for p in nat:
        for n in nat:
            rr: sum(nat_interval(p, n), f) == sum(nat_interval(p, n), f) = L.eq_refl
            w1: any(sum(nat_interval(p, n), f) == sum(nat_interval(p, n1), f) for n1 in nat) = by(witness=n)
            w: any(any(sum(nat_interval(p, n), f) == sum(nat_interval(p1, n1), f) for n1 in nat) for p1 in nat) = by(witness=p)
            i: sum(nat_interval(p, n), f) in {y for y in real if any(any(y == sum(nat_interval(p, n), f) for n in nat) for p in nat)} = L.member_collect
            bd: abs(sum(nat_interval(p, n), f)) <= B = auto
    for e in real:
        if 0 < e:
            pos: 0 < e / B = L.real_lt_div
            exM: any(all(implies(M <= n, abs(g(n) - 0) < e / B) for n in nat) for M in nat) = lim
            M, near = choose(exM)
            for p in nat:
                for n in nat:
                    if greater_eq(p, N + M + k):
                        pN: N <= p = by(linarith)
                        pM: M <= p = by(linarith)
                        pk: k <= p = by(linarith)
                        npk: ~(p < k) = L.not_lt
                        s: from_(k) & nat_interval(p, n) == IF(p < k, nat_interval(k, n), nat_interval(p, n)) == nat_interval(p, n) = by(L.from_inter_natseg_gen, L.if_not_P1(npk))
                        gp: abs(g(p) - 0) < e / B = near
                        g1: g(p) < e / B = by(arith, gp)
                        for j in nat:
                            bj: abs(sum(nat_interval(p, j), f)) <= B = bd
                        ta: abs(sum(nat_interval(p, n), lambda i: g(i) * f(i))) <= B * g(p) = L.dirichlet_tail(bj, mono, t, pN)
                        g2: g(p) * B < e = by(L.real_lt_rdiv_eq, g1)
                        co: B * g(p) == g(p) * B = L.real_mult_comm
                        r0: abs(sum(nat_interval(p, n), lambda i: g(i) * f(i))) < e = by(arith, ta, co, g2)
                        r: abs(sum(from_(k) & nat_interval(p, n), lambda i: g(i) * f(i))) < e = by(s, r0)
            c: any(all(all(implies(greater_eq(p, M1), abs(sum(from_(k) & nat_interval(p, n), lambda i: g(i) * f(i))) < e) for n in nat) for p in nat) for M1 in nat) = by(witness=N + M + k)
    return L.real_summable_cauchy


@theorem(theory="realanalysis")
def real_abel_lemma(M: real, a: Fn[nat, real], r: real, r0: real, s: Set[nat]):
    given(h0=0 <= r, h1=r < r0, h=all(implies(n in s, abs(a(n)) * power(r0, n) <= M) for n in nat))
    show(real_summable(s, lambda k: abs(a(k)) * power(r, k)))
    p0: 0 < r0 = by(linarith, h0, h1)
    nz: ~(r0 == 0) = by(arith, p0)
    z: 0 * r0 <= r = by(arith, h0)
    q0: 0 <= r / r0 = L.real_le_rdiv_eq
    o: r < 1 * r0 = by(arith, h1)
    q1: r / r0 < 1 = L.real_lt_ldiv_eq
    q: abs(r / r0) < 1 = by(arith, q0, q1)
    gp: real_summable(s, lambda k: power(r / r0, k)) = L.real_summable_gp
    gm: real_summable(s, lambda k: M * power(r / r0, k)) = L.real_summable_lmul
    for i in nat:
        if greater_eq(i, 0):
            if i in s:
                b: abs(a(i)) * power(r0, i) <= M = h
                x: r / r0 * r0 == r = L.real_div_rmul
                y: power(r, i) == power(r / r0 * r0, i) == power(r / r0, i) * power(r0, i) = by(x, L.real_pow_mul)
                n0: 0 <= power(r / r0, i) = L.real_pow_le
                l: power(r / r0, i) * (abs(a(i)) * power(r0, i)) <= power(r / r0, i) * M = L.real_le_lmul(n0, b)
                v: abs(a(i)) * (power(r / r0, i) * power(r0, i)) == power(r / r0, i) * (abs(a(i)) * power(r0, i)) = ring
                v1: abs(a(i)) * power(r, i) <= M * power(r / r0, i) = by(arith, v, l, y)
                n1: 0 <= power(r, i) = L.real_pow_le
                n2: 0 <= abs(a(i)) = L.real_abs_pos
                n3: 0 <= abs(a(i)) * power(r, i) = L.real_le_mul
                c: abs(abs(a(i)) * power(r, i)) <= M * power(r / r0, i) = by(arith, n3, v1)
    ex: any(all(implies(greater_eq(i, N), implies(i in s, abs(abs(a(i)) * power(r, i)) <= M * power(r / r0, i))) for i in nat) for N in nat) = by(witness=0)
    return L.real_summable_comparison


@theorem(theory="realanalysis")
def real_summable_cauchy(s: Set[nat], f: Fn[nat, real]):
    show(real_summable(s, f) == all(implies(0 < e, any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), f)) < e) for n in nat) for m in nat) for N in nat)) for e in real))
    r: real_summable(s, f) == any(real_sums(f, l, s) for l in real) = L.real_summable_def
    return by(r, L.real_series_cauchy)


@theorem(theory="realanalysis")
def real_series_from(f: Fn[nat, real], l: real, k: nat):
    show(real_sums(f, l, from_(k)) == tendsto_real(lambda n: sum(nat_interval(k, n), f), l, sequentially))
    for n in nat:
        e: sum(from_(k) & nat_interval(0, n), f) == sum(nat_interval(k, n), f) = by(L.from_inter_natseg)
    fe: (lambda n: sum(from_(k) & nat_interval(0, n), f)) == (lambda n: sum(nat_interval(k, n), f)) = L.extension
    r: real_sums(f, l, from_(k)) == tendsto_real(lambda n: sum(from_(k) & nat_interval(0, n), f), l, sequentially) = L.real_sums_def
    return by(auto, fe, r)


@theorem(theory="realanalysis")
def real_continuous_within_id(x: real, s: Set[real]):
    show(real_continuous(lambda x1: x1, within(atreal(x), s)))
    t: tendsto_real(lambda x1: x1, x, within(atreal(x), s)) = L.reallim_withinreal_id
    return by(L.real_continuous_withinreal, t)


# ``atreal`` as the net of the punctured open neighbourhoods of a point of the real line, and the
# real limit as the case of the general limit whose target is the real line.

from holpy.pyproof import linarith  # noqa: E402


@register_domain("real_sets")
def _real_sets(compiler, node):
    """``any(P(u) for u in real_sets)``: pyproof has no domain for sets of real numbers."""
    return Domain(TConst("set", RealType))


@theorem(theory="realanalysis")
def tendsto_real_limitin(f: Fn[a, real], l: real, net: "'a net"):
    show(tendsto_real(f, l, net) == limitin(euclideanreal, f, l, net))
    d: tendsto_real(f, l, net) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = L.tendsto_real_def
    g: limitin(euclideanreal, f, l, net) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = L.limitin_euclideanreal
    return by(d, g)


@theorem(theory="realanalysis")
def netlimit_atreal(a: real):
    show(netlimit(atreal(a)) == a)
    n: netlimit(atpointof(euclideanreal, a)) == a = L.netlimit_atpointof
    return by(L.atreal_def, n)


@theorem(theory="realanalysis")
def withinreal_univ(x: real):
    show(within(atreal(x), Set[real].univ) == atreal(x))
    return L.net_within_univ


@theorem(theory="realanalysis")
def eventually_atreal_conj(a: real, p: Pred[real]):
    show(eventually(p, atreal(a)) == any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real))
    e0: eventually(p, atpointof(euclideanreal, a)) == implies(a in topspace(euclideanreal), any(open_in(euclideanreal, u) and a in u and all(implies(y in u, implies(~(y == a), p(y))) for y in real) for u in real_sets)) = L.eventually_atpointof
    e1: eventually(p, atreal(a)) == implies(a in topspace(euclideanreal), any(open_in(euclideanreal, u) and a in u and all(implies(y in u, implies(~(y == a), p(y))) for y in real) for u in real_sets)) = by(L.atreal_def, e0)
    ts: topspace(euclideanreal) == Set[real].univ = L.topspace_euclideanreal
    au: a in Set[real].univ = L.member_univ
    at: a in topspace(euclideanreal) = by(ts, au)
    if eventually(p, atreal(a)):
        ex: any(open_in(euclideanreal, u) and a in u and all(implies(y in u, implies(~(y == a), p(y))) for y in real) for u in real_sets) = by(auto, e1, at)
        u, cu = choose(ex)
        ou: open_in(euclideanreal, u) = L.conjD1(cu)
        cu2: a in u and all(implies(y in u, implies(~(y == a), p(y))) for y in real) = L.conjD2(cu)
        mu: a in u = L.conjD1(cu2)
        hu: all(implies(y in u, implies(~(y == a), p(y))) for y in real) = L.conjD2(cu2)
        ro: real_open(u) = by(L.open_in_euclideanreal, ou)
        bl: all(implies(x in u, any(0 < e and all(implies(abs(x1 - x) < e, x1 in u) for x1 in real) for e in real)) for x in real) = by(L.real_open_def, ro)
        ba: any(0 < e and all(implies(abs(x1 - a) < e, x1 in u) for x1 in real) for e in real) = by(bl, mu)
        d, cd = choose(ba)
        d0: 0 < d = L.conjD1(cd)
        hd: all(implies(abs(x1 - a) < d, x1 in u) for x1 in real) = L.conjD2(cd)
        for x in real:
            if 0 < abs(x - a) and abs(x - a) < d:
                h1: 0 < abs(x - a) = auto
                h2: abs(x - a) < d = auto
                xu: x in u = by(hd, h2)
                if x == a:
                    xa: x == a = auto
                    no: False = linarith(h1, xa)
                ne: ~(x == a) = auto
                px: p(x) = by(hu, xu, ne)
        w: 0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) = auto
        r1: any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real) = by(witness=d)
    if any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real):
        ex2: any(0 < d and all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) for d in real) = auto
        d, cd = choose(ex2)
        d0: 0 < d = L.conjD1(cd)
        hd: all(implies(0 < abs(x - a) and abs(x - a) < d, p(x)) for x in real) = L.conjD2(cd)
        U = real_open_interval(a - d, a + d)
        ro: real_open(U) = L.real_open_real_interval
        oU: open_in(euclideanreal, U) = by(L.open_in_euclideanreal, ro)
        for y in real:
            iy: (y in U) == (a - d < y and y < a + d) = L.in_real_open_interval
        l1: a - d < a = linarith(d0)
        l2: a < a + d = linarith(d0)
        ia: (a in U) == (a - d < a and a < a + d) = iy(a)
        aU: a in U = by(blast, ia, l1, l2)
        for y in real:
            if y in U:
                if ~(y == a):
                    yU: y in U = auto
                    ny: ~(y == a) = auto
                    i: (y in U) == (a - d < y and y < a + d) = iy(y)
                    b1: a - d < y = by(blast, i, yU)
                    b2: y < a + d = by(blast, i, yU)
                    if ~(0 < abs(y - a)):
                        z0: ~(0 < abs(y - a)) = auto
                        ya: y == a = linarith(z0)
                        no: False = auto
                    g1: 0 < abs(y - a) = auto
                    g2: abs(y - a) < d = linarith(b1, b2)
                    g: 0 < abs(y - a) and abs(y - a) < d = L.conjI(g1, g2)
                    py: p(y) = by(hd, g)
        w: open_in(euclideanreal, U) and a in U and all(implies(y in U, implies(~(y == a), p(y))) for y in real) = auto
        r: any(open_in(euclideanreal, u) and a in u and all(implies(y in u, implies(~(y == a), p(y))) for y in real) for u in real_sets) = by(witness=U)
        r2: eventually(p, atreal(a)) = by(auto, e1, r)
    return auto


@theorem(theory="realanalysis")
def trivial_limit_atreal(a: real):
    show(~trivial_limit(atreal(a)))
    if trivial_limit(atreal(a)):
        t: trivial_limit(atreal(a)) = auto
        e: eventually(lambda x: False, atreal(a)) = by(L.trivial_limit_def, t)
        ex: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, False)) for x in real) for d in real) = by(L.eventually_atreal, e)
        d, cd = choose(ex)
        d0: 0 < d = L.conjD1(cd)
        hd: all(implies(0 < abs(x - a), implies(abs(x - a) < d, False)) for x in real) = L.conjD2(cd)
        g1: 0 < abs(a + d / 2 - a) = linarith(d0)
        g2: abs(a + d / 2 - a) < d = linarith(d0)
        z: False = by(blast, hd(a + d / 2), g1, g2)
    return auto


@theorem(theory="realanalysis")
def eventually_withinreal_le(a: real, p: Pred[real], s: Set[real]):
    show(eventually(p, within(atreal(a), s)) == any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, p(x)))) for x in real) for d in real))
    if eventually(p, within(atreal(a), s)):
        ex: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) for d in real) = L.eventually_withinreal
        d, cd = choose(ex)
        d0: 0 < d = L.conjD1(cd)
        hd: all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) = L.conjD2(cd)
        for x in real:
            if x in s:
                if 0 < abs(x - a):
                    if abs(x - a) <= d / 2:
                        k: abs(x - a) <= d / 2 = auto
                        k2: abs(x - a) < d = linarith(k, d0)
                        px: p(x) = auto
        h0: 0 < d / 2 = linarith(d0)
        w: 0 < d / 2 and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d / 2, p(x)))) for x in real) = auto
        r1: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, p(x)))) for x in real) for d in real) = by(witness=d / 2)
    if any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, p(x)))) for x in real) for d in real):
        ex2: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, p(x)))) for x in real) for d in real) = auto
        d, cd = choose(ex2)
        d0: 0 < d = L.conjD1(cd)
        hd: all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, p(x)))) for x in real) = L.conjD2(cd)
        for x in real:
            if x in s:
                if 0 < abs(x - a):
                    if abs(x - a) < d:
                        k: abs(x - a) < d = auto
                        k2: abs(x - a) <= d = linarith(k)
                        px: p(x) = auto
        w: 0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) = auto
        r: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, p(x)))) for x in real) for d in real) = by(witness=d)
        r2: eventually(p, within(atreal(a), s)) = L.eventually_withinreal
    return auto


@theorem(theory="realanalysis")
def reallim_withinreal_le(a: real, f: Fn[real, real], l: real, s: Set[real]):
    show(tendsto_real(f, l, within(atreal(a), s)) == all(implies(0 < e, any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, abs(f(x) - l) < e))) for x in real) for d in real)) for e in real))
    t: tendsto_real(f, l, within(atreal(a), s)) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s))) for e in real) = L.tendsto_real_def
    for e in real:
        ev: eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s)) == any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, abs(f(x) - l) < e))) for x in real) for d in real) = L.eventually_withinreal_le
    q: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, within(atreal(a), s))) for e in real) == all(implies(0 < e, any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) <= d, abs(f(x) - l) < e))) for x in real) for d in real)) for e in real) = by(blast, ev)
    return by(t, q)


@theorem(theory="realanalysis")
def reallim_at_infinity(f: Fn[real, real], l: real):
    show(tendsto_real(f, l, at_infinity) == all(implies(0 < e, any(all(implies(abs(x) >= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real))
    t: tendsto_real(f, l, at_infinity) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, at_infinity)) for e in real) = L.tendsto_real_def
    for e in real:
        ev: eventually(lambda x: abs(f(x) - l) < e, at_infinity) == any(all(implies(abs(x) >= b, abs(f(x) - l) < e) for x in real) for b in real) = L.eventually_at_infinity
    q: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, at_infinity)) for e in real) == all(implies(0 < e, any(all(implies(abs(x) >= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real) = by(blast, ev)
    return by(t, q)


@theorem(theory="realanalysis")
def reallim_at_posinfinity(f: Fn[real, real], l: real):
    show(tendsto_real(f, l, at_posinfinity) == all(implies(0 < e, any(all(implies(x >= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real))
    t: tendsto_real(f, l, at_posinfinity) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, at_posinfinity)) for e in real) = L.tendsto_real_def
    for e in real:
        ev: eventually(lambda x: abs(f(x) - l) < e, at_posinfinity) == any(all(implies(x >= b, abs(f(x) - l) < e) for x in real) for b in real) = L.eventually_at_posinfinity
    q: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, at_posinfinity)) for e in real) == all(implies(0 < e, any(all(implies(x >= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real) = by(blast, ev)
    return by(t, q)


@theorem(theory="realanalysis")
def reallim_at_neginfinity(f: Fn[real, real], l: real):
    show(tendsto_real(f, l, at_neginfinity) == all(implies(0 < e, any(all(implies(x <= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real))
    t: tendsto_real(f, l, at_neginfinity) == all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, at_neginfinity)) for e in real) = L.tendsto_real_def
    for e in real:
        ev: eventually(lambda x: abs(f(x) - l) < e, at_neginfinity) == any(all(implies(x <= b, abs(f(x) - l) < e) for x in real) for b in real) = L.eventually_at_neginfinity
    q: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, at_neginfinity)) for e in real) == all(implies(0 < e, any(all(implies(x <= b, abs(f(x) - l) < e) for x in real) for b in real)) for e in real) = by(blast, ev)
    return by(t, q)


@theorem(theory="realanalysis")
def real_continuous_atreal(f: Fn[real, real], x: real):
    show(real_continuous(f, atreal(x)) == tendsto_real(f, f(x), atreal(x)))
    d: real_continuous(f, atreal(x)) == tendsto_real(f, f(netlimit(atreal(x))), atreal(x)) = L.real_continuous_def
    n: netlimit(atreal(x)) == x = L.netlimit_atreal
    return by(d, n)


@theorem(theory="realanalysis")
def real_continuous_atreal_withinreal(f: Fn[real, real], s: Set[real], x: real):
    given(h=real_continuous(f, atreal(x)))
    show(real_continuous(f, within(atreal(x), s)))
    t: tendsto_real(f, f(x), atreal(x)) = by(L.real_continuous_atreal, h)
    w: tendsto_real(f, f(x), within(atreal(x), s)) = L.reallim_atreal_withinreal
    n0: netlimit(within(atpointof(euclideanreal, x), s)) == x = L.netlimit_atpointof_within
    n: netlimit(within(atreal(x), s)) == x = by(L.atreal_def, n0)
    w2: tendsto_real(f, f(netlimit(within(atreal(x), s))), within(atreal(x), s)) = by(n, w)
    return by(L.real_continuous_def, w2)


# Offsets, straddling, finite sums of limits.

@theorem(theory="realanalysis")
def real_seq_offset(f: Fn[nat, real], k: nat, l: real):
    given(h=tendsto_real(f, l, sequentially))
    show(tendsto_real(lambda i: f(i + k), l, sequentially))
    H: all(implies(0 < e, any(all(implies(N <= n, abs(f(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, h)
    for e in real:
        if 0 < e:
            ex: any(all(implies(N <= n, abs(f(n) - l) < e) for n in nat) for N in nat) = H
            N = choose(ex)
            for n in nat:
                if N <= n:
                    big: N <= n + k = linarith
                    q: abs(f(n + k) - l) < e = auto
            r: any(all(implies(M <= n, abs(f(n + k) - l) < e) for n in nat) for M in nat) = by(witness=N)
    return L.reallim_sequentially


@theorem(theory="realanalysis")
def real_seq_offset_rev(f: Fn[nat, real], k: nat, l: real):
    given(h=tendsto_real(lambda i: f(i + k), l, sequentially))
    show(tendsto_real(f, l, sequentially))
    H: all(implies(0 < e, any(all(implies(N <= n, abs(f(n + k) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, h)
    for e in real:
        if 0 < e:
            ex: any(all(implies(N <= n, abs(f(n + k) - l) < e) for n in nat) for N in nat) = H
            N = choose(ex)
            for n in nat:
                if N + k <= n:
                    big: N <= n - k = by(arith)
                    back: n - k + k == n = by(arith)
                    q: abs(f(n - k + k) - l) < e = auto
                    r2: abs(f(n) - l) < e = by(back, q)
            r: any(all(implies(M <= n, abs(f(n) - l) < e) for n in nat) for M in nat) = by(witness=N + k)
    return L.reallim_sequentially


@theorem(theory="realanalysis")
def reallim_transform_straddle(a: real, f: Fn[a, real], g: Fn[a, real], h: Fn[a, real], net: "'a net"):
    given(h1=eventually(lambda n: f(n) <= g(n), net), h2=tendsto_real(f, a, net),
          h3=eventually(lambda n: g(n) <= h(n), net), h4=tendsto_real(h, a, net))
    show(tendsto_real(g, a, net))
    A: all(implies(0 < e, eventually(lambda x: abs(f(x) - a) < e, net)) for e in real) = by(L.tendsto_real_def, h2)
    B: all(implies(0 < e, eventually(lambda x: abs(h(x) - a) < e, net)) for e in real) = by(L.tendsto_real_def, h4)
    for e in real:
        if 0 < e:
            e1: eventually(lambda x: abs(f(x) - a) < e, net) = A
            e2: eventually(lambda x: abs(h(x) - a) < e, net) = B
            j1: eventually(lambda x: abs(f(x) - a) < e and abs(h(x) - a) < e, net) = by(L.eventually_and, L.conjI(e1, e2))
            j2: eventually(lambda x: f(x) <= g(x) and g(x) <= h(x), net) = by(L.eventually_and, L.conjI(h1, h3))
            j3: eventually(lambda x: (abs(f(x) - a) < e and abs(h(x) - a) < e) and (f(x) <= g(x) and g(x) <= h(x)), net) = by(L.eventually_and, L.conjI(j1, j2))
            for x in a:
                if (abs(f(x) - a) < e and abs(h(x) - a) < e) and (f(x) <= g(x) and g(x) <= h(x)):
                    p1: abs(f(x) - a) < e = auto
                    p2: abs(h(x) - a) < e = auto
                    p3: f(x) <= g(x) = auto
                    p4: g(x) <= h(x) = auto
                    r: abs(g(x) - a) < e = by(linarith, p1, p2, p3, p4)
            ev: eventually(lambda x: abs(g(x) - a) < e, net) = L.eventually_mono
    return L.tendsto_real_def


@theorem(theory="realanalysis")
def reallim_sum(f: Fn[a, b, real], l: Fn[a, real], net: "'b net", s: Set[a]):
    given(hs=finite(s), h=all(implies(i in s, tendsto_real(f(i), l(i), net)) for i in a))
    show(tendsto_real(lambda x: sum(s, lambda i: f(i, x)), sum(s, l), net))
    base_fn: (lambda x: sum(Set[a](), lambda i: f(i, x))) == (lambda x: real(0)) = by(L.sum_empty)
    z: sum(Set[a](), l) == 0 = L.sum_empty
    zl: tendsto_real(lambda x: real(0), real(0), net) = L.reallim_const
    b0: tendsto_real(lambda x: sum(Set[a](), lambda i: f(i, x)), sum(Set[a](), l), net) = by(base_fn, z, zl)
    for y in a:
        for r in type(s):
            if implies(all(implies(i in r, tendsto_real(f(i), l(i), net)) for i in a), tendsto_real(lambda x: sum(r, lambda i: f(i, x)), sum(r, l), net)):
                if ~(y in r):
                    if finite(r):
                        if all(implies(i in insert(y, r), tendsto_real(f(i), l(i), net)) for i in a):
                            for i in a:
                                if i in r:
                                    iin: i in insert(y, r) = auto
                                    t: tendsto_real(f(i), l(i), net) = auto
                            ih: tendsto_real(lambda x: sum(r, lambda i: f(i, x)), sum(r, l), net) = auto
                            yin: y in insert(y, r) = auto
                            ty: tendsto_real(f(y), l(y), net) = auto
                            add: tendsto_real(lambda x: f(y, x) + sum(r, lambda i: f(i, x)), l(y) + sum(r, l), net) = L.reallim_add(ty, ih)
                            for x in b:
                                pt: sum(insert(y, r), lambda i: f(i, x)) == f(y, x) + sum(r, lambda i: f(i, x)) = by(L.sum_insert, L.if_not_P)
                            fn: (lambda x: sum(insert(y, r), lambda i: f(i, x))) == (lambda x: f(y, x) + sum(r, lambda i: f(i, x))) = L.extension
                            lv: sum(insert(y, r), l) == l(y) + sum(r, l) = by(L.sum_insert, L.if_not_P)
                            g2: tendsto_real(lambda x: sum(insert(y, r), lambda i: f(i, x)), sum(insert(y, r), l), net) = by(fn, lv, add)
    back: implies(all(implies(i in s, tendsto_real(f(i), l(i), net)) for i in a), tendsto_real(lambda x: sum(s, lambda i: f(i, x)), sum(s, l), net)) = induct(L.finite_induct_strong, s)
    return auto


@theorem(theory="realanalysis")
def reallim_null_sum(f: Fn[a, b, real], net: "'a net", s: Set[b]):
    given(hs=finite(s), h=all(implies(a1 in s, tendsto_real(lambda x: f(x, a1), 0, net)) for a1 in b))
    show(tendsto_real(lambda x: sum(s, f(x)), 0, net))
    for i in b:
        if i in s:
            t: tendsto_real(lambda x: f(x, i), 0, net) = h
    all0: all(implies(i in s, tendsto_real(lambda x: f(x, i), 0, net)) for i in b) = auto
    r: tendsto_real(lambda x: sum(s, lambda i: f(x, i)), sum(s, Fn[b, real](lambda i: real(0))), net) = L.reallim_sum(hs, all0, f=Fn[b, a, real](lambda i, x: f(x, i)), l=Fn[b, real](lambda i: real(0)))
    z: sum(s, Fn[b, real](lambda i: real(0))) == 0 = L.sum_0
    for x in a:
        eta: (lambda a1: f(x, a1)) == f(x) = L.eta_conversion
        pt: sum(s, f(x)) == sum(s, lambda a1: f(x, a1)) = by(auto, eta)
    fe: (lambda x: sum(s, f(x))) == (lambda x: sum(s, lambda a1: f(x, a1))) = L.extension
    return by(fe, z, r)


# Series: finite support, finite changes, offsets.

from holpy.pyproof.library import The, from_  # noqa: E402

@theorem(theory="realanalysis")
def real_series_finite(f: Fn[nat, real], s: Set[nat]):
    given(hs=finite(s))
    show(real_sums(f, sum(s, f), s))
    bd: any(all(implies(x in s, x <= m) for x in nat) for m in nat) = by(L.nat_finite, hs)
    m = choose(bd)
    for n in nat:
        if m <= n:
            for x in nat:
                if x in s:
                    xs0: x in s = auto
                    xm: x <= m = auto
                    mn: m <= n = auto
                    xn: x <= n = by(linarith, xm, mn)
                    zx: 0 <= x = linarith
                    rng: 0 <= x and x <= n = L.conjI(zx, xn)
                    xi: x in nat_interval(0, n) = by(L.member_natseg, rng)
                    pr: x in s and x in nat_interval(0, n) = L.conjI(xs0, xi)
                    both: x in s & nat_interval(0, n) = by(L.member_inter_iff, pr)
                if x in s & nat_interval(0, n):
                    xs: x in s and x in nat_interval(0, n) = L.member_inter_iff
                    xs1: x in s = L.conjD1(xs)
                eq1: (x in s & nat_interval(0, n)) == (x in s) = by(auto)
            se: s & nat_interval(0, n) == s = L.member_ext
            v: sum(s & nat_interval(0, n), f) == sum(s, f) = by(se)
            v2: sum(s, f) == sum(s & nat_interval(0, n), f) = by(auto, v)
    ex: any(all(implies(N <= n, sum(s, f) == sum(s & nat_interval(0, n), f)) for n in nat) for N in nat) = by(witness=m)
    ev: eventually(lambda n: sum(s, f) == sum(s & nat_interval(0, n), f), sequentially) = L.eventually_sequentially
    c: tendsto_real(lambda n: sum(s, f), sum(s, f), sequentially) = L.reallim_const
    r: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), sum(s, f), sequentially) = L.reallim_transform_eventually(ev, c)
    return by(L.real_sums_def, r)


@theorem(theory="realanalysis")
def real_series_trival(f: Fn[nat, real]):
    show(real_sums(f, 0, Set[nat]()))
    fe: finite(Set[nat]()) = L.finite_empty
    s: real_sums(f, sum(Set[nat](), f), Set[nat]()) = L.real_series_finite(fe)
    z: sum(Set[nat](), f) == 0 = L.sum_empty
    return by(z, s)


# A series is carried to another one when their partial sums differ by a constant from some point on.

@theorem(theory="realanalysis")
def real_sums_shift(f: Fn[nat, real], g: Fn[nat, real], l: real, c: real, s: Set[nat], t: Set[nat]):
    given(hf=real_sums(f, l, s),
          h=any(all(implies(N <= n, sum(t & nat_interval(0, n), g) == sum(s & nat_interval(0, n), f) + c) for n in nat) for N in nat))
    show(real_sums(g, l + c, t))
    tf: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), l, sequentially) = by(L.real_sums_def, hf)
    k: tendsto_real(lambda n: c, c, sequentially) = L.reallim_const
    a: tendsto_real(lambda n: sum(s & nat_interval(0, n), f) + c, l + c, sequentially) = L.reallim_add(tf, k)
    N = choose(h)
    for n in nat:
        if N <= n:
            e0: sum(t & nat_interval(0, n), g) == sum(s & nat_interval(0, n), f) + c = auto
            e1: sum(s & nat_interval(0, n), f) + c == sum(t & nat_interval(0, n), g) = by(auto, e0)
    ex: any(all(implies(M <= n, sum(s & nat_interval(0, n), f) + c == sum(t & nat_interval(0, n), g)) for n in nat) for M in nat) = by(witness=N)
    ev: eventually(lambda n: sum(s & nat_interval(0, n), f) + c == sum(t & nat_interval(0, n), g), sequentially) = L.eventually_sequentially
    r: tendsto_real(lambda n: sum(t & nat_interval(0, n), g), l + c, sequentially) = L.reallim_transform_eventually(ev, a)
    return by(L.real_sums_def, r)


@theorem(theory="realanalysis")
def real_series_finite_support(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    given(hs=finite(s & t), h=all(implies(~(x in s & t), f(x) == 0) for x in nat))
    show(real_sums(f, sum(s & t, f), t))
    bd: any(all(implies(x in s & t, x <= m) for x in nat) for m in nat) = by(L.nat_finite, hs)
    m = choose(bd)
    for n in nat:
        if m <= n:
            for x in nat:
                if x in s & t:
                    xm: x <= m = auto
                    mn: m <= n = auto
                    xn: x <= n = by(linarith, xm, mn)
                    zx: 0 <= x = linarith
                    rng: 0 <= x and x <= n = L.conjI(zx, xn)
                    xi: x in nat_interval(0, n) = by(L.member_natseg, rng)
                    st: x in s and x in t = L.member_inter_iff
                    xt: x in t = L.conjD2(st)
                    pr: x in t and x in nat_interval(0, n) = L.conjI(xt, xi)
                    both: x in t & nat_interval(0, n) = by(L.member_inter_iff, pr)
            sub: s & t <= t & nat_interval(0, n) = L.subsetI
            for x in nat:
                if x in t & nat_interval(0, n):
                    if ~(x in s & t):
                        z: f(x) == 0 = auto
            v: sum(t & nat_interval(0, n), f) == sum(s & t, f) = L.sum_superset(sub)
            v2: sum(s & t, f) == sum(t & nat_interval(0, n), f) = by(auto, v)
    ex: any(all(implies(N <= n, sum(s & t, f) == sum(t & nat_interval(0, n), f)) for n in nat) for N in nat) = by(witness=m)
    ev: eventually(lambda n: sum(s & t, f) == sum(t & nat_interval(0, n), f), sequentially) = L.eventually_sequentially
    c: tendsto_real(lambda n: sum(s & t, f), sum(s & t, f), sequentially) = L.reallim_const
    r: tendsto_real(lambda n: sum(t & nat_interval(0, n), f), sum(s & t, f), sequentially) = L.reallim_transform_eventually(ev, c)
    return by(L.real_sums_def, r)


@theorem(theory="realanalysis")
def real_series_sum(f: Fn[nat, real], l: real, s: Set[nat], t: Set[nat]):
    given(hs=finite(s), sub=s <= t, h=all(implies(~(x in s), f(x) == 0) for x in nat), e=sum(s, f) == l)
    show(real_sums(f, l, t))
    for x in nat:
        if x in s:
            x0: x in s = auto
            xt: x in t = L.subsetE
            pr: x in s and x in t = L.conjI(x0, xt)
            both: x in s & t = by(L.member_inter_iff, pr)
        if x in s & t:
            xs: x in s and x in t = L.member_inter_iff
            x1: x in s = L.conjD1(xs)
        q: (x in s & t) == (x in s) = by(auto)
    se: s & t == s = L.member_ext
    fi: finite(s & t) = by(se, hs)
    for x in nat:
        if ~(x in s & t):
            q2: (x in s & t) == (x in s) = by(se)
            nt: ~(x in s & t) = auto
            ns: ~(x in s) = by(auto, q2, nt)
            z: f(x) == 0 = auto
    r: real_sums(f, sum(s & t, f), t) = L.real_series_finite_support
    return by(se, e, r)


@theorem(theory="realanalysis")
def real_series_diffs(f: Fn[nat, real], k: nat):
    given(h=tendsto_real(f, 0, sequentially))
    show(real_sums(lambda n: f(n) - f(n + 1), f(k), from_(k)))
    o: tendsto_real(lambda i: f(i + 1), 0, sequentially) = L.real_seq_offset
    c: tendsto_real(lambda i: f(k), f(k), sequentially) = L.reallim_const
    d: tendsto_real(lambda i: f(k) - f(i + 1), f(k) - 0, sequentially) = L.reallim_sub(c, o)
    for n in nat:
        if k <= n:
            sd: sum(nat_interval(k, n), lambda j: f(j) - f(j + 1)) == (f(k) - f(n + 1) if k <= n else 0) = L.sum_diffs
            v: sum(nat_interval(k, n), lambda j: f(j) - f(j + 1)) == f(k) - f(n + 1) = by(L.sum_diffs, L.if_P)
            v2: f(k) - f(n + 1) == sum(nat_interval(k, n), lambda j: f(j) - f(j + 1)) = by(auto, v)
    ex: any(all(implies(N <= n, f(k) - f(n + 1) == sum(nat_interval(k, n), lambda j: f(j) - f(j + 1))) for n in nat) for N in nat) = by(witness=k)
    ev: eventually(lambda n: f(k) - f(n + 1) == sum(nat_interval(k, n), lambda j: f(j) - f(j + 1)), sequentially) = L.eventually_sequentially
    r: tendsto_real(lambda n: sum(nat_interval(k, n), lambda j: f(j) - f(j + 1)), f(k) - 0, sequentially) = L.reallim_transform_eventually(ev, d)
    z: f(k) - 0 == f(k) = L.real_sub_rzero
    return by(L.real_series_from, z, r)


@theorem(theory="realanalysis")
def real_series_rmul(c: real, s: Set[nat], x: Fn[nat, real], x0: real):
    given(h=real_sums(x, x0, s))
    show(real_sums(lambda n: x(n) * c, x0 * c, s))
    t: tendsto_real(lambda n: sum(s & nat_interval(0, n), x), x0, sequentially) = by(L.real_sums_def, h)
    r: tendsto_real(lambda n: sum(s & nat_interval(0, n), x) * c, x0 * c, sequentially) = L.reallim_rmul(t)
    for n in nat:
        e: sum(s & nat_interval(0, n), lambda k: x(k) * c) == sum(s & nat_interval(0, n), x) * c = L.sum_rmul
        e2: sum(s & nat_interval(0, n), x) * c == sum(s & nat_interval(0, n), lambda k: x(k) * c) = by(auto, e)
    ev: eventually(lambda n: sum(s & nat_interval(0, n), x) * c == sum(s & nat_interval(0, n), lambda k: x(k) * c), sequentially) = L.always_eventually
    q: tendsto_real(lambda n: sum(s & nat_interval(0, n), lambda k: x(k) * c), x0 * c, sequentially) = L.reallim_transform_eventually(ev, r)
    return by(L.real_sums_def, q)


@theorem(theory="realanalysis")
def real_summable_rmul(c: real, s: Set[nat], x: Fn[nat, real]):
    given(h=real_summable(s, x))
    show(real_summable(s, lambda n: x(n) * c))
    ex: any(real_sums(x, l, s) for l in real) = by(L.real_summable_def, h)
    x0 = choose(ex)
    r: real_sums(lambda n: x(n) * c, x0 * c, s) = L.real_series_rmul
    return L.real_sums_summable


@theorem(theory="realanalysis")
def real_infsum_rmul(c: real, s: Set[nat], x: Fn[nat, real]):
    given(h=real_summable(s, x))
    show(real_infsum(s, lambda n: x(n) * c) == real_infsum(s, x) * c)
    a: real_sums(x, real_infsum(s, x), s) = by(L.real_sums_infsum, h)
    r: real_sums(lambda n: x(n) * c, real_infsum(s, x) * c, s) = L.real_series_rmul(a)
    return L.real_infsum_unique(r)


@theorem(theory="realanalysis")
def real_summable_iff(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat]):
    given(h=all(implies(x in s, f(x) == g(x)) for x in nat))
    show(real_summable(s, f) == real_summable(s, g))
    for l in real:
        q: real_sums(f, l, s) == real_sums(g, l, s) = L.real_sums_iff
    fe: (lambda l: real_sums(f, l, s)) == (lambda l: real_sums(g, l, s)) = L.extension
    e: any(real_sums(f, l, s) for l in real) == any(real_sums(g, l, s) for l in real) = by(fe)
    a: real_summable(s, f) == any(real_sums(f, l, s) for l in real) = L.real_summable_def
    b: real_summable(s, g) == any(real_sums(g, l, s) for l in real) = L.real_summable_def
    return by(auto, a, b, e)


@theorem(theory="realanalysis")
def real_series_subset(f: Fn[nat, real], l: real, s: Set[nat], t: Set[nat]):
    given(sub=s <= t)
    show(implies(real_sums(lambda i: f(i) if i in s else 0, l, t), real_sums(f, l, s)))
    if real_sums(lambda i: f(i) if i in s else 0, l, t):
        h: real_sums(lambda i: f(i) if i in s else 0, l, t) = auto
        tl: tendsto_real(lambda n: sum(t & nat_interval(0, n), lambda i: f(i) if i in s else 0), l, sequentially) = by(L.real_sums_def, h)
        for n in nat:
            r1: sum(s & (t & nat_interval(0, n)), f) == sum(t & nat_interval(0, n), lambda k: f(k) if k in s else 0) = L.sum_inter_restrict
            for x in nat:
                if x in s:
                    xt: x in t = L.subsetE
                i1: (x in s & (t & nat_interval(0, n))) == (x in s and x in t & nat_interval(0, n)) = L.member_inter_iff
                i2: (x in t & nat_interval(0, n)) == (x in t and x in nat_interval(0, n)) = L.member_inter_iff
                i3: (x in s & nat_interval(0, n)) == (x in s and x in nat_interval(0, n)) = L.member_inter_iff
                q: (x in s & (t & nat_interval(0, n))) == (x in s & nat_interval(0, n)) = by(auto, i1, i2, i3, xt)
            se: s & (t & nat_interval(0, n)) == s & nat_interval(0, n) = L.member_ext
            e: sum(t & nat_interval(0, n), lambda k: f(k) if k in s else 0) == sum(s & nat_interval(0, n), f) = by(se, r1)
        ev: eventually(lambda n: sum(t & nat_interval(0, n), lambda k: f(k) if k in s else 0) == sum(s & nat_interval(0, n), f), sequentially) = L.always_eventually
        q: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), l, sequentially) = L.reallim_transform_eventually(ev, tl)
        r: real_sums(f, l, s) = by(L.real_sums_def, q)


@theorem(theory="realanalysis")
def real_summable_subset(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    given(sub=s <= t)
    show(implies(real_summable(t, lambda i: f(i) if i in s else 0), real_summable(s, f)))
    if real_summable(t, lambda i: f(i) if i in s else 0):
        h: real_summable(t, lambda i: f(i) if i in s else 0) = auto
        ex: any(real_sums(lambda i: f(i) if i in s else 0, l, t) for l in real) = by(L.real_summable_def, h)
        l = choose(ex)
        q: real_sums(f, l, s) = L.real_series_subset
        r: real_summable(s, f) = L.real_sums_summable


@theorem(theory="realanalysis")
def real_summable_trivial(f: Fn[nat, real]):
    show(real_summable(Set[nat](), f))
    r: real_sums(f, 0, Set[nat]()) = L.real_series_trival
    return L.real_sums_summable


@theorem(theory="realanalysis")
def real_summable_restrict(f: Fn[nat, real], s: Set[nat]):
    show(real_summable(Set[nat].univ, lambda i: f(i) if i in s else 0) == real_summable(s, f))
    for l in real:
        q: real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ) == real_sums(f, l, s) = L.real_series_restrict
    fe: (lambda l: real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ)) == (lambda l: real_sums(f, l, s)) = L.extension
    e: any(real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ) for l in real) == any(real_sums(f, l, s) for l in real) = by(fe)
    a: real_summable(Set[nat].univ, lambda i: f(i) if i in s else 0) == any(real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ) for l in real) = L.real_summable_def
    b: real_summable(s, f) == any(real_sums(f, l, s) for l in real) = L.real_summable_def
    return by(auto, a, b, e)


NEW += [
    ("sum_inter_natseg_split", {"name": "real_sums_shift", "ty": "thm", "vars": {"f": "nat ⇒ real", "g": "nat ⇒ real", "l": "real", "c": "real", "s": "nat set", "t": "nat set"},
     "prop": "real_sums f l s ⟶ (∃N. ∀n. N ≤ n ⟶ sum (t ∩ {0..n}) g = sum (s ∩ {0..n}) f + c) ⟶ real_sums g (l + c) t"}),
]


@theorem(theory="realanalysis")
def real_summable_eq_eventually(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat]):
    given(h=any(all(implies(N <= n, implies(n in s, f(n) == g(n))) for n in nat) for N in nat))
    show(implies(real_summable(s, f), real_summable(s, g)))
    if real_summable(s, f):
        sf: real_summable(s, f) = auto
        ex: any(real_sums(f, l, s) for l in real) = by(L.real_summable_def, sf)
        l = choose(ex)
        N, hN = choose(h)
        for n in nat:
            if N <= n:
                Nn: N <= n = auto
                for x in nat:
                    if x in s & nat_interval(N + 1, n):
                        xs: x in s and x in nat_interval(N + 1, n) = L.member_inter_iff
                        x1: x in s = L.conjD1(xs)
                        x2: x in nat_interval(N + 1, n) = L.conjD2(xs)
                        rg: N + 1 <= x and x <= n = by(L.member_natseg, x2)
                        x3: N + 1 <= x = L.conjD1(rg)
                        Nx: N <= x = by(linarith, x3)
                        fg: f(x) == g(x) = hN
                tail: sum(s & nat_interval(N + 1, n), f) == sum(s & nat_interval(N + 1, n), g) = L.sum_eq
                sf1: sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, N), f) + sum(s & nat_interval(N + 1, n), f) = L.sum_inter_natseg_split(Nn)
                sg1: sum(s & nat_interval(0, n), g) == sum(s & nat_interval(0, N), g) + sum(s & nat_interval(N + 1, n), g) = L.sum_inter_natseg_split(Nn)
                q: sum(s & nat_interval(0, n), g) == sum(s & nat_interval(0, n), f) + (sum(s & nat_interval(0, N), g) - sum(s & nat_interval(0, N), f)) = by(linarith, tail, sf1, sg1)
        w: any(all(implies(M <= n, sum(s & nat_interval(0, n), g) == sum(s & nat_interval(0, n), f) + (sum(s & nat_interval(0, N), g) - sum(s & nat_interval(0, N), f))) for n in nat) for M in nat) = by(witness=N)
        r: real_sums(g, l + (sum(s & nat_interval(0, N), g) - sum(s & nat_interval(0, N), f)), s) = L.real_sums_shift
        out: real_summable(s, g) = L.real_sums_summable


@theorem(theory="realanalysis")
def real_summable_iff_cofinite(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    given(h=finite(diff(s, t) | diff(t, s)))
    show(real_summable(s, f) == real_summable(t, f))
    bd: any(all(implies(x in diff(s, t) | diff(t, s), x <= m) for x in nat) for m in nat) = by(L.nat_finite, h)
    m = choose(bd)
    for n in nat:
        if m <= n:
            mn: m <= n = auto
            for x in nat:
                if x in s & nat_interval(m + 1, n):
                    xs: x in s and x in nat_interval(m + 1, n) = L.member_inter_iff
                    x1: x in s = L.conjD1(xs)
                    x2: x in nat_interval(m + 1, n) = L.conjD2(xs)
                    rg: m + 1 <= x and x <= n = by(L.member_natseg, x2)
                    x3: m + 1 <= x = L.conjD1(rg)
                    if ~(x in t):
                        nt: ~(x in t) = auto
                        cj1: x in s and ~(x in t) = L.conjI(x1, nt)
                        d1: x in diff(s, t) = by(L.member_diff, cj1)
                        dj1: x in diff(s, t) or x in diff(t, s) = L.disjI1(d1)
                        d2: x in diff(s, t) | diff(t, s) = by(L.member_union_iff, dj1)
                        le: x <= m = auto
                        bad: false = by(linarith, le, x3)
                    xt: x in t = auto
                    cj3: x in t and x in nat_interval(m + 1, n) = L.conjI(xt, x2)
                    r1: x in t & nat_interval(m + 1, n) = by(L.member_inter_iff, cj3)
                if x in t & nat_interval(m + 1, n):
                    ys: x in t and x in nat_interval(m + 1, n) = L.member_inter_iff
                    y1: x in t = L.conjD1(ys)
                    y2: x in nat_interval(m + 1, n) = L.conjD2(ys)
                    rg2: m + 1 <= x and x <= n = by(L.member_natseg, y2)
                    y3: m + 1 <= x = L.conjD1(rg2)
                    if ~(x in s):
                        ns: ~(x in s) = auto
                        cj2: x in t and ~(x in s) = L.conjI(y1, ns)
                        e1: x in diff(t, s) = by(L.member_diff, cj2)
                        dj2: x in diff(s, t) or x in diff(t, s) = L.disjI2(e1)
                        e2: x in diff(s, t) | diff(t, s) = by(L.member_union_iff, dj2)
                        le2: x <= m = auto
                        bad2: false = by(linarith, le2, y3)
                    ys1: x in s = auto
                    cj4: x in s and x in nat_interval(m + 1, n) = L.conjI(ys1, y2)
                    r2: x in s & nat_interval(m + 1, n) = by(L.member_inter_iff, cj4)
                q: (x in s & nat_interval(m + 1, n)) == (x in t & nat_interval(m + 1, n)) = by(auto)
            tail: s & nat_interval(m + 1, n) == t & nat_interval(m + 1, n) = L.member_ext
            a1: sum(s & nat_interval(0, n), f) == sum(s & nat_interval(0, m), f) + sum(s & nat_interval(m + 1, n), f) = L.sum_inter_natseg_split(mn)
            a2: sum(t & nat_interval(0, n), f) == sum(t & nat_interval(0, m), f) + sum(t & nat_interval(m + 1, n), f) = L.sum_inter_natseg_split(mn)
            a3: sum(s & nat_interval(m + 1, n), f) == sum(t & nat_interval(m + 1, n), f) = by(tail)
            q1: sum(t & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f)) = by(linarith, a1, a2, a3)
            q2: sum(s & nat_interval(0, n), f) == sum(t & nat_interval(0, n), f) + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f)) = by(linarith, a1, a2, a3)
            both: sum(t & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f)) and sum(s & nat_interval(0, n), f) == sum(t & nat_interval(0, n), f) + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f)) = L.conjI(q1, q2)
    if real_summable(s, f):
        sf: real_summable(s, f) = auto
        ex: any(real_sums(f, l, s) for l in real) = by(L.real_summable_def, sf)
        l = choose(ex)
        for n in nat:
            if m <= n:
                b: sum(t & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f)) and sum(s & nat_interval(0, n), f) == sum(t & nat_interval(0, n), f) + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f)) = auto
                b1: sum(t & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f)) = L.conjD1(b)
        w: any(all(implies(M <= n, sum(t & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f))) for n in nat) for M in nat) = by(witness=m)
        r: real_sums(f, l + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f)), t) = L.real_sums_shift
        fwd: real_summable(t, f) = L.real_sums_summable
    if real_summable(t, f):
        tf: real_summable(t, f) = auto
        ex2: any(real_sums(f, l, t) for l in real) = by(L.real_summable_def, tf)
        l2 = choose(ex2)
        for n in nat:
            if m <= n:
                c: sum(t & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (sum(t & nat_interval(0, m), f) - sum(s & nat_interval(0, m), f)) and sum(s & nat_interval(0, n), f) == sum(t & nat_interval(0, n), f) + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f)) = auto
                c2: sum(s & nat_interval(0, n), f) == sum(t & nat_interval(0, n), f) + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f)) = L.conjD2(c)
        w2: any(all(implies(M <= n, sum(s & nat_interval(0, n), f) == sum(t & nat_interval(0, n), f) + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f))) for n in nat) for M in nat) = by(witness=m)
        r2: real_sums(f, l2 + (sum(s & nat_interval(0, m), f) - sum(t & nat_interval(0, m), f)), s) = L.real_sums_shift
        bwd: real_summable(s, f) = L.real_sums_summable
    return L.iffI


@theorem(theory="realanalysis")
def real_summable_eq_cofinite(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    given(h=finite(diff(s, t) | diff(t, s)))
    show(implies(real_summable(s, f), real_summable(t, f)))
    q: real_summable(s, f) == real_summable(t, f) = L.real_summable_iff_cofinite
    if real_summable(s, f):
        r: real_summable(t, f) = by(auto, q)


@theorem(theory="realanalysis")
def real_summable_from_elsewhere_eq(f: Fn[nat, real], m: nat, n: nat):
    show(real_summable(from_(m), f) == real_summable(from_(n), f))
    for x in nat:
        if x in diff(from_(m), from_(n)) | diff(from_(n), from_(m)):
            u: x in diff(from_(m), from_(n)) or x in diff(from_(n), from_(m)) = by(L.member_union_iff)
            i1: (x in from_(m)) == (m <= x) = L.in_from
            i2: (x in from_(n)) == (n <= x) = L.in_from
            i3: (x in diff(from_(m), from_(n))) == (x in from_(m) and ~(x in from_(n))) = L.member_diff
            i4: (x in diff(from_(n), from_(m))) == (x in from_(n) and ~(x in from_(m))) = L.member_diff
            if x in diff(from_(m), from_(n)):
                a1: x in from_(m) and ~(x in from_(n)) = by(auto, i3)
                a2: ~(x in from_(n)) = L.conjD2(a1)
                a3: ~(n <= x) = by(auto, i2, a2)
                l1: x <= m + n = by(arith, a3)
            elif x in diff(from_(n), from_(m)):
                b1: x in from_(n) and ~(x in from_(m)) = by(auto, i4)
                b2: ~(x in from_(m)) = L.conjD2(b1)
                b3: ~(m <= x) = by(auto, i1, b2)
                l2: x <= m + n = by(arith, b3)
            le: x <= m + n = auto
            z: 0 <= x = linarith
            cj5: 0 <= x and x <= m + n = L.conjI(z, le)
            r: x in nat_interval(0, m + n) = by(L.member_natseg, cj5)
    sub: diff(from_(m), from_(n)) | diff(from_(n), from_(m)) <= nat_interval(0, m + n) = L.subsetI
    fn: finite(nat_interval(0, m + n)) = L.finite_natseg
    fi: finite(diff(from_(m), from_(n)) | diff(from_(n), from_(m))) = L.finite_subset
    return L.real_summable_iff_cofinite


@theorem(theory="realanalysis")
def real_series_goestozero(f: Fn[nat, real], s: Set[nat]):
    given(h=real_summable(s, f))
    show(all(implies(0 < e, eventually(lambda n: implies(n in s, abs(f(n)) < e), sequentially)) for e in real))
    ex: any(real_sums(f, l, s) for l in real) = by(L.real_summable_def, h)
    C: all(implies(0 < e, any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), f)) < e) for n in nat) for m in nat) for N in nat)) for e in real) = by(L.real_series_cauchy, ex)
    for e in real:
        if 0 < e:
            c: any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), f)) < e) for n in nat) for m in nat) for N in nat) = C
            N = choose(c)
            for n in nat:
                if N <= n:
                    ge: greater_eq(n, N) = auto
                    if n in s:
                        nn: n in s = auto
                        sm: abs(sum(s & nat_interval(n, n), f)) < e = auto
                        for x in nat:
                            i1: (x in s & nat_interval(n, n)) == (x in s and x in nat_interval(n, n)) = L.member_inter_iff
                            i2: (x in nat_interval(n, n)) == (n <= x and x <= n) = L.member_natseg
                            i3: (x in {n}) == (x == n) = L.member_singleton
                            if x in s & nat_interval(n, n):
                                p: n <= x and x <= n = by(auto, i1, i2)
                                p1: n <= x = L.conjD1(p)
                                p2: x <= n = L.conjD2(p)
                                xe: x == n = by(arith, p1, p2)
                                a: x in {n} = by(auto, i3, xe)
                            if x in {n}:
                                b0: x == n = by(auto, i3)
                                b1: n <= x = by(linarith, b0)
                                b2: x <= n = by(linarith, b0)
                                xs: x in s = by(b0, nn)
                                cj6: n <= x and x <= n = L.conjI(b1, b2)
                                b3: x in nat_interval(n, n) = by(auto, i2, cj6)
                                b: x in s & nat_interval(n, n) = by(auto, i1, xs, b3)
                            q: (x in s & nat_interval(n, n)) == (x in {n}) = by(auto)
                        se: s & nat_interval(n, n) == {n} = L.member_ext
                        v0: sum(s & nat_interval(n, n), f) == sum({n}, f) = by(se)
                        vs: sum({n}, f) == f(n) = L.sum_sing
                        v: sum(s & nat_interval(n, n), f) == f(n) = by(auto, v0, vs)
                        r: abs(f(n)) < e = by(v, sm)
            w: any(all(implies(M <= n, implies(n in s, abs(f(n)) < e)) for n in nat) for M in nat) = by(witness=N)
            ev: eventually(lambda n: implies(n in s, abs(f(n)) < e), sequentially) = L.eventually_sequentially


@theorem(theory="realanalysis")
def real_summable_imp_tozero(f: Fn[nat, real], s: Set[nat]):
    given(h=real_summable(s, f))
    show(tendsto_real(lambda n: f(n) if n in s else 0, 0, sequentially))
    g: all(implies(0 < e, eventually(lambda n: implies(n in s, abs(f(n)) < e), sequentially)) for e in real) = L.real_series_goestozero
    for e in real:
        if 0 < e:
            ev: eventually(lambda n: implies(n in s, abs(f(n)) < e), sequentially) = g
            for n in nat:
                if implies(n in s, abs(f(n)) < e):
                    if n in s:
                        a1: (f(n) if n in s else 0) == f(n) = L.if_P
                        small: abs(f(n)) < e = auto
                        r1: abs((f(n) if n in s else 0) - 0) < e = by(a1, L.real_sub_rzero, small)
                    else:
                        a2: (f(n) if n in s else 0) == 0 = L.if_not_P
                        z: abs(real(0) - 0) == 0 = by(L.real_sub_rzero, L.real_abs_0)
                        ep: 0 < e = auto
                        r2: abs((f(n) if n in s else 0) - 0) < e = by(a2, z, ep)
                    r: abs((f(n) if n in s else 0) - 0) < e = auto
            m: eventually(lambda n: abs((f(n) if n in s else 0) - 0) < e, sequentially) = L.eventually_mono
    return L.tendsto_real_def


@theorem(theory="realanalysis")
def real_summable_imp__bounded(f: Fn[nat, real], s: Set[nat]):
    given(h=real_summable(s, f))
    show(real_bounded(image(f, s)))
    t: tendsto_real(lambda n: f(n) if n in s else 0, 0, sequentially) = L.real_summable_imp_tozero
    for e in real:
        e1: 0 < 1 = linarith
    u: all(implies(0 < e, any(all(implies(N <= n, abs((f(n) if n in s else 0) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, t)
    one: 0 < real(1) = linarith
    v: any(all(implies(N <= n, abs((f(n) if n in s else 0) - 0) < 1) for n in nat) for N in nat) = u
    N = choose(v)
    nb: 0 <= abs(real(0)) = L.real_abs_pos
    for k in nat:
        if k in nat_interval(0, N):
            p: 0 <= abs(f(k) if k in s else 0) = L.real_abs_pos
    pos: all(implies(k in nat_interval(0, N), 0 <= abs(f(k) if k in s else 0)) for k in nat) = auto
    fin: finite(nat_interval(0, N)) = L.finite_natseg
    tot: sum(nat_interval(0, N), lambda k: abs(f(k) if k in s else 0)) <= sum(nat_interval(0, N), lambda k: abs(f(k) if k in s else 0)) = L.real_le_refl
    each: all(implies(k in nat_interval(0, N), abs(f(k) if k in s else 0) <= sum(nat_interval(0, N), lambda j: abs(f(j) if j in s else 0))) for k in nat) = L.sum_pos_bound(fin, pos, tot)
    pz: 0 <= sum(nat_interval(0, N), lambda k: abs(f(k) if k in s else 0)) = L.sum_pos_le(pos)
    for y in real:
        if y in image(f, s):
            im: any(y == f(x) and x in s for x in nat) = L.in_image
            x = choose(im)
            ye: y == f(x) = auto
            xs: x in s = auto
            ux: (f(x) if x in s else 0) == f(x) = L.if_P
            if x <= N:
                xl: x <= N = auto
                z: 0 <= x = linarith
                cj7: 0 <= x and x <= N = L.conjI(z, xl)
                xi: x in nat_interval(0, N) = by(L.member_natseg, cj7)
                b1: abs(f(x) if x in s else 0) <= sum(nat_interval(0, N), lambda j: abs(f(j) if j in s else 0)) = each
                ya: abs(y) == abs(f(x)) = by(ye)
                ua: abs(f(x) if x in s else 0) == abs(f(x)) = by(ux)
                b2: abs(y) <= sum(nat_interval(0, N), lambda j: abs(f(j) if j in s else 0)) + 1 = by(linarith, b1, ua, ya)
            else:
                xn: N <= x = by(arith, ~(x <= N))
                t1: abs((f(x) if x in s else 0) - 0) < 1 = auto
                tz: (f(x) if x in s else 0) - 0 == f(x) = by(ux, L.real_sub_rzero)
                t2: abs(f(x)) < 1 = by(tz, t1)
                ya2: abs(y) == abs(f(x)) = by(ye)
                b3: abs(y) <= sum(nat_interval(0, N), lambda j: abs(f(j) if j in s else 0)) + 1 = by(linarith, t2, pz, ya2)
            res: abs(y) <= sum(nat_interval(0, N), lambda j: abs(f(j) if j in s else 0)) + 1 = auto
    w: any(all(implies(y in image(f, s), abs(y) <= B) for y in real) for B in real) = by(witness=sum(nat_interval(0, N), lambda j: abs(f(j) if j in s else 0)) + 1)
    return L.real_bounded_def


@theorem(theory="realanalysis")
def real_series_reindex(f: Fn[nat, real], k: nat, l: real, m: nat):
    show(real_sums(lambda n: f(n + k), l, from_(m)) == real_sums(f, l, from_(m + k)))
    a: real_sums(lambda n: f(n + k), l, from_(m)) == tendsto_real(lambda n: sum(nat_interval(m, n), lambda j: f(j + k)), l, sequentially) = L.real_series_from
    b: real_sums(f, l, from_(m + k)) == tendsto_real(lambda n: sum(nat_interval(m + k, n), f), l, sequentially) = L.real_series_from
    for n in nat:
        o: sum(nat_interval(m + k, n + k), f) == sum(nat_interval(m, n), lambda j: f(j + k)) = L.sum_offset
    fe: (lambda n: sum(nat_interval(m + k, n + k), f)) == (lambda n: sum(nat_interval(m, n), lambda j: f(j + k))) = L.extension
    if tendsto_real(lambda n: sum(nat_interval(m + k, n), f), l, sequentially):
        h1: tendsto_real(lambda n: sum(nat_interval(m + k, n), f), l, sequentially) = auto
        s1: tendsto_real(lambda n: sum(nat_interval(m + k, n + k), f), l, sequentially) = L.real_seq_offset(h1, f=Fn[nat, real](lambda n: sum(nat_interval(m + k, n), f)), k=k)
        s2: tendsto_real(lambda n: sum(nat_interval(m, n), lambda j: f(j + k)), l, sequentially) = by(fe, s1)
    if tendsto_real(lambda n: sum(nat_interval(m, n), lambda j: f(j + k)), l, sequentially):
        t1: tendsto_real(lambda n: sum(nat_interval(m + k, n + k), f), l, sequentially) = by(fe)
        t2: tendsto_real(lambda n: sum(nat_interval(m + k, n), f), l, sequentially) = L.real_seq_offset_rev(t1, f=Fn[nat, real](lambda n: sum(nat_interval(m + k, n), f)), k=k)
    c: tendsto_real(lambda n: sum(nat_interval(m, n), lambda j: f(j + k)), l, sequentially) == tendsto_real(lambda n: sum(nat_interval(m + k, n), f), l, sequentially) = L.iffI
    return by(auto, a, b, c)


# Even and odd parts.

NEW += [
    ("real_sums_shift", {"name": "nat_half_split", "ty": "thm", "vars": {"j": "nat"},
     "prop": "∃m. j = 2 * m ∨ j = 2 * m + 1"}),
]


@theorem(theory="realanalysis")
def nat_half_split(j: nat):
    show(any(j == 2 * m or j == 2 * m + 1 for m in nat))
    eo: even(j) or odd(j) = L.even_or_odd
    if even(j):
        ev: (even(j) == any(j == 2 * m for m in nat)) = L.even_exists
        e1: any(j == 2 * m for m in nat) = by(auto, ev)
        m = choose(e1)
        w: j == 2 * m or j == 2 * m + 1 = auto
        x1: any(j == 2 * m or j == 2 * m + 1 for m in nat) = by(witness=m)
    if odd(j):
        od: (odd(j) == any(j == Suc(2 * m) for m in nat)) = L.odd_exists
        e2: any(j == Suc(2 * m) for m in nat) = by(auto, od)
        k = choose(e2)
        sk: j == 2 * k + 1 = by(arith)
        w2: j == 2 * k or j == 2 * k + 1 = auto
        x2: any(j == 2 * m or j == 2 * m + 1 for m in nat) = by(witness=k)
    return by(auto, eo, x1, x2)


NEW += [
    ("nat_half_split", {"name": "real_sum_even_part", "ty": "thm", "vars": {"f": "nat ⇒ real", "n": "nat", "j": "nat"},
     "prop": "2 * n ≤ j ⟶ sum ({2 * n..j}) (λi. if even i then f (i DIV 2) else 0) = sum ({n..j DIV 2}) f"}),
    ("real_sum_even_part", {"name": "real_sum_odd_part", "ty": "thm", "vars": {"f": "nat ⇒ real", "n": "nat", "j": "nat"},
     "prop": "2 * n + 1 ≤ j ⟶ sum ({2 * n + 1..j}) (λi. if odd i then f (i DIV 2) else 0) = sum ({n..(j - 1) DIV 2}) f"}),
]


@theorem(theory="realanalysis")
def real_sum_even_part(f: Fn[nat, real], n: nat, j: nat):
    given(h=2 * n <= j)
    show(sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, nat_divide(j, 2)), f))
    for m in nat:
        t: 1 < 2 = linarith
        z: 0 < 2 = linarith
        e0: 2 * m == m * 2 + 0 = linarith
        d0: nat_divide(2 * m, 2) == m = by(L.div_uniq, e0, z)
        e1: 2 * m + 1 == m * 2 + 1 = linarith
        d1: nat_divide(2 * m + 1, 2) == m = by(L.div_uniq, e1, t)
        v0: even(2 * m) = L.even_double
        v1: odd(Suc(2 * m)) = L.odd_double
        v2: ~(even(Suc(2 * m))) = by(L.not_even, v1)
        sc: Suc(2 * m) == 2 * m + 1 = linarith
        v3: ~(even(2 * m + 1)) = by(sc, v2)
        p0: (f(nat_divide(2 * m, 2)) if even(2 * m) else 0) == f(m) = by(L.if_P, d0, v0)
        p1: (f(nat_divide(2 * m + 1, 2)) if even(2 * m + 1) else 0) == 0 = by(L.if_not_P, v3)
        p2: (f(nat_divide(2 * m, 2)) if even(2 * m) else 0) + (f(nat_divide(2 * m + 1, 2)) if even(2 * m + 1) else 0) == f(m) = by(linarith, p0, p1)
    half: all((f(nat_divide(2 * m, 2)) if even(2 * m) else 0) + (f(nat_divide(2 * m + 1, 2)) if even(2 * m + 1) else 0) == f(m) for m in nat) = auto
    ex: any(j == 2 * m or j == 2 * m + 1 for m in nat) = by(L.nat_half_split)
    m = choose(ex)
    mj: j == 2 * m or j == 2 * m + 1 = auto
    if j == 2 * m:
        q0: n <= m = by(arith, h, j == 2 * m)
    if j == 2 * m + 1:
        q1: n <= m = by(arith, h, j == 2 * m + 1)
    nJ: n <= m = by(auto, mj, q0, q1)
    pr: sum(nat_interval(2 * n, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, m), lambda i: (f(nat_divide(2 * i, 2)) if even(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if even(2 * i + 1) else 0)) = L.sum_pair
    for i in nat:
        if n <= i:
            if i <= m:
                q: (f(nat_divide(2 * i, 2)) if even(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if even(2 * i + 1) else 0) == f(i) = half
    co: sum(nat_interval(n, m), lambda i: (f(nat_divide(2 * i, 2)) if even(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if even(2 * i + 1) else 0)) == sum(nat_interval(n, m), f) = L.sum_eq_natseg
    full: sum(nat_interval(2 * n, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, m), f) = by(pr, co)
    if j == 2 * m + 1:
        je: j == 2 * m + 1 = auto
        r1: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, m), f) = by(je, full)
    if j == 2 * m:
        je2: j == 2 * m = auto
        a1: 2 * n <= 2 * m + 1 = by(arith, nJ)
        a2: 2 * m <= 2 * m + 1 = linarith
        a3: 2 * n <= 2 * m + 1 = a1
        cm: sum(nat_interval(2 * n, 2 * m), lambda i: f(nat_divide(i, 2)) if even(i) else 0) + sum(nat_interval(2 * m + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(2 * n, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if even(i) else 0) = L.sum_combine_r
        sg: sum(nat_interval(2 * m + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == (f(nat_divide(2 * m + 1, 2)) if even(2 * m + 1) else 0) = L.sum_sing_natseg
        v1: odd(Suc(2 * m)) = L.odd_double
        v2: ~(even(Suc(2 * m))) = by(L.not_even, v1)
        sc: Suc(2 * m) == 2 * m + 1 = linarith
        v3: ~(even(2 * m + 1)) = by(sc, v2)
        p1: (f(nat_divide(2 * m + 1, 2)) if even(2 * m + 1) else 0) == 0 = by(L.if_not_P, v3)
        r2: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(2 * n, 2 * m), lambda i: f(nat_divide(i, 2)) if even(i) else 0) = by(je2)
        r3: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, m), f) = by(linarith, r2, cm, sg, p1, full)
    dm: j == 2 * m + 1 or j == 2 * m = by(auto, mj)
    res: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, m), f) = auto
    z2: 0 < 2 = linarith
    t2: 1 < 2 = linarith
    if j == 2 * m + 1:
        k1: j == m * 2 + 1 = by(arith, j == 2 * m + 1)
        g1: nat_divide(j, 2) == m = by(L.div_uniq, k1, t2)
    if j == 2 * m:
        k0: j == m * 2 + 0 = by(arith, j == 2 * m)
        g0: nat_divide(j, 2) == m = by(L.div_uniq, k0, z2)
    g: nat_divide(j, 2) == m = by(taut, mj, g1, g0)
    return by(res, g)


@theorem(theory="realanalysis")
def real_sum_odd_part(f: Fn[nat, real], n: nat, j: nat):
    given(h=2 * n + 1 <= j)
    show(sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, nat_divide(j - 1, 2)), f))
    for m in nat:
        t: 1 < 2 = linarith
        z: 0 < 2 = linarith
        e0: 2 * m == m * 2 + 0 = linarith
        d0: nat_divide(2 * m, 2) == m = by(L.div_uniq, e0, z)
        e1: 2 * m + 1 == m * 2 + 1 = linarith
        d1: nat_divide(2 * m + 1, 2) == m = by(L.div_uniq, e1, t)
        v0: even(2 * m) = L.even_double
        v1: ~(odd(2 * m)) = by(L.not_odd, v0)
        v2: odd(Suc(2 * m)) = L.odd_double
        sc: Suc(2 * m) == 2 * m + 1 = linarith
        v3: odd(2 * m + 1) = by(sc, v2)
        p0: (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) == 0 = by(L.if_not_P, v1)
        p1: (f(nat_divide(2 * m + 1, 2)) if odd(2 * m + 1) else 0) == f(m) = by(L.if_P, d1, v3)
        p2: (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) + (f(nat_divide(2 * m + 1, 2)) if odd(2 * m + 1) else 0) == f(m) = by(linarith, p0, p1)
        zero: (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) == 0 and (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) + (f(nat_divide(2 * m + 1, 2)) if odd(2 * m + 1) else 0) == f(m) = L.conjI(p0, p2)
    facts: all((f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) == 0 and (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) + (f(nat_divide(2 * m + 1, 2)) if odd(2 * m + 1) else 0) == f(m) for m in nat) = auto
    for m in nat:
        if n <= m:
            pr: sum(nat_interval(2 * n, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m), lambda i: (f(nat_divide(2 * i, 2)) if odd(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if odd(2 * i + 1) else 0)) = L.sum_pair
            for i in nat:
                if n <= i:
                    if i <= m:
                        fi: (f(nat_divide(2 * i, 2)) if odd(2 * i) else 0) == 0 and (f(nat_divide(2 * i, 2)) if odd(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if odd(2 * i + 1) else 0) == f(i) = facts
                        q: (f(nat_divide(2 * i, 2)) if odd(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if odd(2 * i + 1) else 0) == f(i) = L.conjD2(fi)
            co: sum(nat_interval(n, m), lambda i: (f(nat_divide(2 * i, 2)) if odd(2 * i) else 0) + (f(nat_divide(2 * i + 1, 2)) if odd(2 * i + 1) else 0)) == sum(nat_interval(n, m), f) = L.sum_eq_natseg
            a1: 2 * n <= 2 * m + 1 = by(arith)
            cl: sum(nat_interval(2 * n, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == (f(nat_divide(2 * n, 2)) if odd(2 * n) else 0) + sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) = L.sum_clauses_left
            fn: (f(nat_divide(2 * n, 2)) if odd(2 * n) else 0) == 0 and (f(nat_divide(2 * n, 2)) if odd(2 * n) else 0) + (f(nat_divide(2 * n + 1, 2)) if odd(2 * n + 1) else 0) == f(n) = facts
            fz: (f(nat_divide(2 * n, 2)) if odd(2 * n) else 0) == 0 = L.conjD1(fn)
            res: sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m), f) = by(linarith, pr, co, cl, fz)
    odds: all(implies(n <= m, sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m), f)) for m in nat) = auto
    ex: any(j == 2 * m or j == 2 * m + 1 for m in nat) = by(L.nat_half_split)
    m = choose(ex)
    mj: j == 2 * m or j == 2 * m + 1 = auto
    z2: 0 < 2 = linarith
    t2: 1 < 2 = linarith
    if j == 2 * m + 1:
        a: n <= m = by(arith, h, j == 2 * m + 1)
        k0: j - 1 == m * 2 + 0 = by(arith, j == 2 * m + 1)
        g1: nat_divide(j - 1, 2) == m = by(L.div_uniq, k0, z2)
        o: sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m), f) = odds
        je: j == 2 * m + 1 = auto
        r1: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, nat_divide(j - 1, 2)), f) = by(je, g1, o)
    if j == 2 * m:
        a0: n + 1 <= m = by(arith, h, j == 2 * m)
        mK: m == (m - 1) + 1 = by(arith, a0)
        nK: n <= m - 1 = by(arith, a0)
        o2: sum(nat_interval(2 * n + 1, 2 * (m - 1) + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m - 1), f) = odds
        c1: 2 * n + 1 <= (2 * (m - 1) + 1) + 1 = by(arith, a0)
        c2: 2 * (m - 1) + 1 <= 2 * m = by(arith, a0)
        cm: sum(nat_interval(2 * n + 1, 2 * (m - 1) + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) + sum(nat_interval((2 * (m - 1) + 1) + 1, 2 * m), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(2 * n + 1, 2 * m), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) = L.sum_combine_r
        e2: (2 * (m - 1) + 1) + 1 == 2 * m = by(arith, a0)
        sg: sum(nat_interval(2 * m, 2 * m), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) = L.sum_sing_natseg
        sg2: sum(nat_interval((2 * (m - 1) + 1) + 1, 2 * m), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) = by(e2, sg)
        fm: (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) == 0 and (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) + (f(nat_divide(2 * m + 1, 2)) if odd(2 * m + 1) else 0) == f(m) = facts
        fz2: (f(nat_divide(2 * m, 2)) if odd(2 * m) else 0) == 0 = L.conjD1(fm)
        k1: j - 1 == (m - 1) * 2 + 1 = by(arith, j == 2 * m, a0)
        g0: nat_divide(j - 1, 2) == m - 1 = by(L.div_uniq, k1, t2)
        je2: j == 2 * m = auto
        r2a: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(2 * n + 1, 2 * m), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) = by(je2)
        r2: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m - 1), f) = by(linarith, r2a, o2, cm, sg2, fz2)
        r3: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, nat_divide(j - 1, 2)), f) = by(g0, r2)
    return by(taut, mj, r1, r3)


@theorem(theory="realanalysis")
def real_series_even(f: Fn[nat, real], l: real, n: nat):
    show(real_sums(f, l, from_(n)) == real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)))
    a: real_sums(f, l, from_(n)) == tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially) = L.real_series_from
    b: real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)) == tendsto_real(lambda j: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0), l, sequentially) = L.real_series_from
    if tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially):
        H: all(implies(0 < e, any(all(implies(N <= m, abs(sum(nat_interval(n, m), f) - l) < e) for m in nat) for N in nat)) for e in real) = by(L.reallim_sequentially)
        for e in real:
            if 0 < e:
                ex: any(all(implies(N <= m, abs(sum(nat_interval(n, m), f) - l) < e) for m in nat) for N in nat) = H
                N = choose(ex)
                for j in nat:
                    if 2 * N + 2 * n <= j:
                        big0: 2 * N + 2 * n <= j = auto
                        sj: 2 * n <= j = by(arith)
                        v: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, nat_divide(j, 2)), f) = L.real_sum_even_part
                        hs: any(j == 2 * m or j == 2 * m + 1 for m in nat) = by(L.nat_half_split)
                        m = choose(hs)
                        mj: j == 2 * m or j == 2 * m + 1 = auto
                        z: 0 < 2 = linarith
                        t: 1 < 2 = linarith
                        if j == 2 * m:
                            k0: j == m * 2 + 0 = by(arith, j == 2 * m)
                            g0: nat_divide(j, 2) == m = by(L.div_uniq, k0, z)
                            p0: N <= m = by(arith, j == 2 * m, big0)
                            q0: N <= nat_divide(j, 2) = by(g0, p0)
                        if j == 2 * m + 1:
                            k1: j == m * 2 + 1 = by(arith, j == 2 * m + 1)
                            g1: nat_divide(j, 2) == m = by(L.div_uniq, k1, t)
                            p1: N <= m = by(arith, j == 2 * m + 1, big0)
                            q1: N <= nat_divide(j, 2) = by(g1, p1)
                        q: N <= nat_divide(j, 2) = by(taut, mj, q0, q1)
                        w: abs(sum(nat_interval(n, nat_divide(j, 2)), f) - l) < e = auto
                        r: abs(sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) - l) < e = by(v, w)
                out: any(all(implies(M <= j, abs(sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) - l) < e) for j in nat) for M in nat) = by(witness=2 * N + 2 * n)
        right: tendsto_real(lambda j: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0), l, sequentially) = L.reallim_sequentially
    if tendsto_real(lambda j: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0), l, sequentially):
        H2: all(implies(0 < e, any(all(implies(N <= j, abs(sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) - l) < e) for j in nat) for N in nat)) for e in real) = by(L.reallim_sequentially)
        for e in real:
            if 0 < e:
                ex2: any(all(implies(N <= j, abs(sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0) - l) < e) for j in nat) for N in nat) = H2
                N = choose(ex2)
                for m in nat:
                    if N + n <= m:
                        big: N <= 2 * m = by(arith)
                        sj: 2 * n <= 2 * m = by(arith)
                        v: sum(nat_interval(2 * n, 2 * m), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, nat_divide(2 * m, 2)), f) = L.real_sum_even_part
                        z: 0 < 2 = linarith
                        k0: 2 * m == m * 2 + 0 = linarith
                        g0: nat_divide(2 * m, 2) == m = by(L.div_uniq, k0, z)
                        w: abs(sum(nat_interval(2 * n, 2 * m), lambda i: f(nat_divide(i, 2)) if even(i) else 0) - l) < e = auto
                        v2: sum(nat_interval(2 * n, 2 * m), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == sum(nat_interval(n, m), f) = by(g0, v)
                        r: abs(sum(nat_interval(n, m), f) - l) < e = by(v2, w)
                out2: any(all(implies(M <= m, abs(sum(nat_interval(n, m), f) - l) < e) for m in nat) for M in nat) = by(witness=N + n)
        left: tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially) = L.reallim_sequentially
    c: tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially) == tendsto_real(lambda j: sum(nat_interval(2 * n, j), lambda i: f(nat_divide(i, 2)) if even(i) else 0), l, sequentially) = L.iffI
    return by(auto, a, b, c)


@theorem(theory="realanalysis")
def real_series_odd(f: Fn[nat, real], l: real, n: nat):
    show(real_sums(f, l, from_(n)) == real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)))
    a: real_sums(f, l, from_(n)) == tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially) = L.real_series_from
    b: real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)) == tendsto_real(lambda j: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0), l, sequentially) = L.real_series_from
    if tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially):
        H: all(implies(0 < e, any(all(implies(N <= m, abs(sum(nat_interval(n, m), f) - l) < e) for m in nat) for N in nat)) for e in real) = by(L.reallim_sequentially)
        for e in real:
            if 0 < e:
                ex: any(all(implies(N <= m, abs(sum(nat_interval(n, m), f) - l) < e) for m in nat) for N in nat) = H
                N = choose(ex)
                for j in nat:
                    if 2 * N + 2 * n + 2 <= j:
                        big0: 2 * N + 2 * n + 2 <= j = auto
                        sj: 2 * n + 1 <= j = by(arith)
                        v: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, nat_divide(j - 1, 2)), f) = L.real_sum_odd_part
                        hs: any(j - 1 == 2 * m or j - 1 == 2 * m + 1 for m in nat) = by(L.nat_half_split)
                        m = choose(hs)
                        mj: j - 1 == 2 * m or j - 1 == 2 * m + 1 = auto
                        z: 0 < 2 = linarith
                        t: 1 < 2 = linarith
                        if j - 1 == 2 * m:
                            k0: j - 1 == m * 2 + 0 = by(arith, j - 1 == 2 * m)
                            g0: nat_divide(j - 1, 2) == m = by(L.div_uniq, k0, z)
                            p0: N <= m = by(arith, j - 1 == 2 * m, big0)
                            q0: N <= nat_divide(j - 1, 2) = by(g0, p0)
                        if j - 1 == 2 * m + 1:
                            k1: j - 1 == m * 2 + 1 = by(arith, j - 1 == 2 * m + 1)
                            g1: nat_divide(j - 1, 2) == m = by(L.div_uniq, k1, t)
                            p1: N <= m = by(arith, j - 1 == 2 * m + 1, big0)
                            q1: N <= nat_divide(j - 1, 2) = by(g1, p1)
                        q: N <= nat_divide(j - 1, 2) = by(taut, mj, q0, q1)
                        w: abs(sum(nat_interval(n, nat_divide(j - 1, 2)), f) - l) < e = auto
                        r: abs(sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) - l) < e = by(v, w)
                out: any(all(implies(M <= j, abs(sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) - l) < e) for j in nat) for M in nat) = by(witness=2 * N + 2 * n + 2)
        right: tendsto_real(lambda j: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0), l, sequentially) = L.reallim_sequentially
    if tendsto_real(lambda j: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0), l, sequentially):
        H2: all(implies(0 < e, any(all(implies(N <= j, abs(sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) - l) < e) for j in nat) for N in nat)) for e in real) = by(L.reallim_sequentially)
        for e in real:
            if 0 < e:
                ex2: any(all(implies(N <= j, abs(sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) - l) < e) for j in nat) for N in nat) = H2
                N = choose(ex2)
                for m in nat:
                    if N + n <= m:
                        big: N <= 2 * m + 1 = by(arith)
                        sj: 2 * n + 1 <= 2 * m + 1 = by(arith)
                        v: sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, nat_divide(2 * m + 1 - 1, 2)), f) = L.real_sum_odd_part
                        z: 0 < 2 = linarith
                        k0: 2 * m + 1 - 1 == m * 2 + 0 = by(arith)
                        g0: nat_divide(2 * m + 1 - 1, 2) == m = by(L.div_uniq, k0, z)
                        w: abs(sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) - l) < e = auto
                        v2: sum(nat_interval(2 * n + 1, 2 * m + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == sum(nat_interval(n, m), f) = by(g0, v)
                        r: abs(sum(nat_interval(n, m), f) - l) < e = by(v2, w)
                out2: any(all(implies(M <= m, abs(sum(nat_interval(n, m), f) - l) < e) for m in nat) for M in nat) = by(witness=N + n)
        left: tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially) = L.reallim_sequentially
    c: tendsto_real(lambda m: sum(nat_interval(n, m), f), l, sequentially) == tendsto_real(lambda j: sum(nat_interval(2 * n + 1, j), lambda i: f(nat_divide(i, 2)) if odd(i) else 0), l, sequentially) = L.iffI
    return by(auto, a, b, c)


@theorem(theory="realanalysis")
def real_summable_even(f: Fn[nat, real], n: nat):
    show(real_summable(from_(n), f) == real_summable(from_(2 * n), lambda i: f(nat_divide(i, 2)) if even(i) else 0))
    for l in real:
        q: real_sums(f, l, from_(n)) == real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)) = L.real_series_even
    fe: (lambda l: real_sums(f, l, from_(n))) == (lambda l: real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n))) = L.extension
    e: any(real_sums(f, l, from_(n)) for l in real) == any(real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)) for l in real) = by(fe)
    a: real_summable(from_(n), f) == any(real_sums(f, l, from_(n)) for l in real) = L.real_summable_def
    b: real_summable(from_(2 * n), lambda i: f(nat_divide(i, 2)) if even(i) else 0) == any(real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)) for l in real) = L.real_summable_def
    return by(auto, a, b, e)


@theorem(theory="realanalysis")
def real_summable_odd(f: Fn[nat, real], n: nat):
    show(real_summable(from_(n), f) == real_summable(from_(2 * n + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0))
    for l in real:
        q: real_sums(f, l, from_(n)) == real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)) = L.real_series_odd
    fe: (lambda l: real_sums(f, l, from_(n))) == (lambda l: real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1))) = L.extension
    e: any(real_sums(f, l, from_(n)) for l in real) == any(real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)) for l in real) = by(fe)
    a: real_summable(from_(n), f) == any(real_sums(f, l, from_(n)) for l in real) = L.real_summable_def
    b: real_summable(from_(2 * n + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0) == any(real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)) for l in real) = L.real_summable_def
    return by(auto, a, b, e)


@theorem(theory="realanalysis")
def real_infsum_even(f: Fn[nat, real], n: nat):
    show(real_infsum(from_(n), f) == real_infsum(from_(2 * n), lambda i: f(nat_divide(i, 2)) if even(i) else 0))
    for l in real:
        q: real_sums(f, l, from_(n)) == real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)) = L.real_series_even
    fe: (lambda l: real_sums(f, l, from_(n))) == (lambda l: real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n))) = L.extension
    c: (real_infsum(from_(n), f) == The(lambda l: real_sums(f, l, from_(n)))
        == The(lambda l: real_sums(lambda i: f(nat_divide(i, 2)) if even(i) else 0, l, from_(2 * n)))
        == real_infsum(from_(2 * n), lambda i: f(nat_divide(i, 2)) if even(i) else 0)) = by(L.real_infsum_def, fe, L.real_infsum_def)


@theorem(theory="realanalysis")
def real_infsum_odd(f: Fn[nat, real], n: nat):
    show(real_infsum(from_(n), f) == real_infsum(from_(2 * n + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0))
    for l in real:
        q: real_sums(f, l, from_(n)) == real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)) = L.real_series_odd
    fe: (lambda l: real_sums(f, l, from_(n))) == (lambda l: real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1))) = L.extension
    c: (real_infsum(from_(n), f) == The(lambda l: real_sums(f, l, from_(n)))
        == The(lambda l: real_sums(lambda i: f(nat_divide(i, 2)) if odd(i) else 0, l, from_(2 * n + 1)))
        == real_infsum(from_(2 * n + 1), lambda i: f(nat_divide(i, 2)) if odd(i) else 0)) = by(L.real_infsum_def, fe, L.real_infsum_def)


@theorem(theory="realanalysis")
def real_infsum_eq(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat]):
    given(h=all(implies(x in s, f(x) == g(x)) for x in nat))
    show(implies(real_summable(s, f), implies(real_summable(s, g), real_infsum(s, f) == real_infsum(s, g))))
    for l in real:
        q: real_sums(f, l, s) == real_sums(g, l, s) = L.real_sums_iff
    fe: (lambda l: real_sums(f, l, s)) == (lambda l: real_sums(g, l, s)) = L.extension
    c: (real_infsum(s, f) == The(lambda l: real_sums(f, l, s)) == The(lambda l: real_sums(g, l, s))
        == real_infsum(s, g)) = by(L.real_infsum_def, fe, L.real_infsum_def)
    return by(auto, c)


@theorem(theory="realanalysis")
def real_infsum_restrict(f: Fn[nat, real], s: Set[nat]):
    show(real_infsum(Set[nat].univ, lambda i: f(i) if i in s else 0) == real_infsum(s, f))
    for l in real:
        q: real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ) == real_sums(f, l, s) = L.real_series_restrict
    fe: (lambda l: real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ)) == (lambda l: real_sums(f, l, s)) = L.extension
    c: (real_infsum(Set[nat].univ, lambda i: f(i) if i in s else 0) == The(lambda l: real_sums(lambda i: f(i) if i in s else 0, l, Set[nat].univ))
        == The(lambda l: real_sums(f, l, s)) == real_infsum(s, f)) = by(L.real_infsum_def, fe, L.real_infsum_def)


@theorem(theory="realanalysis")
def real_sums_finite_diff(f: Fn[nat, real], l: real, s: Set[nat], t: Set[nat]):
    given(sub=t <= s, ft=finite(t), h=real_sums(f, l, s))
    show(real_sums(f, l - sum(t, f), diff(s, t)))
    bd: any(all(implies(x in t, x <= m) for x in nat) for m in nat) = by(L.nat_finite, ft)
    m = choose(bd)
    for n in nat:
        if m <= n:
            mn: m <= n = auto
            for x in nat:
                if x in t:
                    xm: x <= m = auto
                    xn: x <= n = by(linarith, xm, mn)
                    zx: 0 <= x = linarith
                    cj: 0 <= x and x <= n = L.conjI(zx, xn)
                    xi: x in nat_interval(0, n) = by(L.member_natseg, cj)
                    xs: x in s = L.subsetE
                    cj2: x in s and x in nat_interval(0, n) = L.conjI(xs, xi)
                    xsi: x in s & nat_interval(0, n) = by(L.member_inter_iff, cj2)
            tsub: t <= s & nat_interval(0, n) = L.subsetI
            for x in nat:
                i1: (x in diff(s, t) & nat_interval(0, n)) == (x in diff(s, t) and x in nat_interval(0, n)) = L.member_inter_iff
                i2: (x in diff(s, t)) == (x in s and ~(x in t)) = L.member_diff
                i3: (x in diff(s & nat_interval(0, n), t)) == (x in s & nat_interval(0, n) and ~(x in t)) = L.member_diff
                i4: (x in s & nat_interval(0, n)) == (x in s and x in nat_interval(0, n)) = L.member_inter_iff
                q: (x in diff(s, t) & nat_interval(0, n)) == (x in diff(s & nat_interval(0, n), t)) = by(auto, i1, i2, i3, i4)
            se: diff(s, t) & nat_interval(0, n) == diff(s & nat_interval(0, n), t) = L.member_ext
            fn: finite(nat_interval(0, n)) = L.finite_natseg
            fo: finite(s) | finite(nat_interval(0, n)) = L.disjI2(fn)
            fi: finite(s & nat_interval(0, n)) = L.finite_inter
            d: sum(diff(s & nat_interval(0, n), t), f) == sum(s & nat_interval(0, n), f) - sum(t, f) = L.sum_diff(fi, tsub)
            d2: sum(diff(s, t) & nat_interval(0, n), f) == sum(diff(s & nat_interval(0, n), t), f) = by(se)
            d3: sum(diff(s, t) & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (0 - sum(t, f)) = by(linarith, d, d2)
    w: any(all(implies(N <= n, sum(diff(s, t) & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + (0 - sum(t, f))) for n in nat) for N in nat) = by(witness=m)
    r: real_sums(f, l + (0 - sum(t, f)), diff(s, t)) = L.real_sums_shift
    e: l + (0 - sum(t, f)) == l - sum(t, f) = linarith
    return by(e, r)


@theorem(theory="realanalysis")
def real_sums_finite_union(f: Fn[nat, real], l: real, s: Set[nat], t: Set[nat]):
    given(ft=finite(t), h=real_sums(f, l, s))
    show(real_sums(f, l + sum(diff(t, s), f), s | t))
    fd: finite(diff(t, s)) = L.finite_diff
    bd: any(all(implies(x in t, x <= m) for x in nat) for m in nat) = by(L.nat_finite, ft)
    m = choose(bd)
    for n in nat:
        if m <= n:
            mn: m <= n = auto
            for x in nat:
                i1: (x in (s | t) & nat_interval(0, n)) == (x in s | t and x in nat_interval(0, n)) = L.member_inter_iff
                i2: (x in s | t) == (x in s or x in t) = L.member_union_iff
                i3: (x in (s & nat_interval(0, n)) | diff(t, s)) == (x in s & nat_interval(0, n) or x in diff(t, s)) = L.member_union_iff
                i4: (x in s & nat_interval(0, n)) == (x in s and x in nat_interval(0, n)) = L.member_inter_iff
                i5: (x in diff(t, s)) == (x in t and ~(x in s)) = L.member_diff
                if x in t:
                    xm: x <= m = auto
                    xn: x <= n = by(linarith, xm, mn)
                    zx: 0 <= x = linarith
                    cj: 0 <= x and x <= n = L.conjI(zx, xn)
                    xi: x in nat_interval(0, n) = by(L.member_natseg, cj)
                q: (x in (s | t) & nat_interval(0, n)) == (x in (s & nat_interval(0, n)) | diff(t, s)) = by(auto, i1, i2, i3, i4, i5, xi)
            se: (s | t) & nat_interval(0, n) == (s & nat_interval(0, n)) | diff(t, s) = L.member_ext
            for x in nat:
                if x in (s & nat_interval(0, n)) & diff(t, s):
                    j0: (x in (s & nat_interval(0, n)) & diff(t, s)) == (x in s & nat_interval(0, n) and x in diff(t, s)) = L.member_inter_iff
                    j1: x in s & nat_interval(0, n) and x in diff(t, s) = by(auto, j0)
                    j2: x in s & nat_interval(0, n) = L.conjD1(j1)
                    j3: x in s and x in nat_interval(0, n) = by(L.member_inter_iff, j2)
                    j4: x in s = L.conjD1(j3)
                    j5: x in diff(t, s) = L.conjD2(j1)
                    j6: x in t and ~(x in s) = by(L.member_diff, j5)
                    j7: ~(x in s) = L.conjD2(j6)
                    bad: false = by(auto, j4, j7)
                e0: (x in (s & nat_interval(0, n)) & diff(t, s)) == (x in Set[nat]()) = by(auto, L.member_empty)
            dj: (s & nat_interval(0, n)) & diff(t, s) == Set[nat]() = L.member_ext
            fn: finite(nat_interval(0, n)) = L.finite_natseg
            fo: finite(s) | finite(nat_interval(0, n)) = L.disjI2(fn)
            fi: finite(s & nat_interval(0, n)) = L.finite_inter
            dis: disjoint(s & nat_interval(0, n), diff(t, s)) = by(L.disjoint_def, dj)
            u: sum((s & nat_interval(0, n)) | diff(t, s), f) == sum(s & nat_interval(0, n), f) + sum(diff(t, s), f) = L.sum_union(fi, fd, dis)
            u2: sum((s | t) & nat_interval(0, n), f) == sum((s & nat_interval(0, n)) | diff(t, s), f) = by(se)
            u3: sum((s | t) & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + sum(diff(t, s), f) = by(linarith, u, u2)
    w: any(all(implies(N <= n, sum((s | t) & nat_interval(0, n), f) == sum(s & nat_interval(0, n), f) + sum(diff(t, s), f)) for n in nat) for N in nat) = by(witness=m)
    return L.real_sums_shift


@theorem(theory="realanalysis")
def real_sums_offset_rev(f: Fn[nat, real], l: real, m: nat, n: nat):
    given(h=real_sums(f, l, from_(m)), lt=n < m)
    show(real_sums(f, l + sum(nat_interval(n, m - 1), f), from_(n)))
    t: tendsto_real(lambda k: sum(nat_interval(m, k), f), l, sequentially) = by(L.real_series_from, h)
    c: tendsto_real(lambda k: sum(nat_interval(n, m - 1), f), sum(nat_interval(n, m - 1), f), sequentially) = L.reallim_const
    a: tendsto_real(lambda k: sum(nat_interval(m, k), f) + sum(nat_interval(n, m - 1), f), l + sum(nat_interval(n, m - 1), f), sequentially) = L.reallim_add(t, c)
    for k in nat:
        if m <= k:
            mk: m <= k = auto
            p0: 0 < m = by(arith, lt)
            nm: n <= m = by(arith, lt)
            mk2: m <= k + 1 = by(arith, mk)
            cm: sum(nat_interval(n, m - 1), f) + sum(nat_interval(m, k), f) == sum(nat_interval(n, k), f) = L.sum_combine_l(p0, nm, mk2)
            e: sum(nat_interval(m, k), f) + sum(nat_interval(n, m - 1), f) == sum(nat_interval(n, k), f) = by(linarith, cm)
    w: any(all(implies(N <= k, sum(nat_interval(m, k), f) + sum(nat_interval(n, m - 1), f) == sum(nat_interval(n, k), f)) for k in nat) for N in nat) = by(witness=m)
    ev: eventually(lambda k: sum(nat_interval(m, k), f) + sum(nat_interval(n, m - 1), f) == sum(nat_interval(n, k), f), sequentially) = L.eventually_sequentially
    r: tendsto_real(lambda k: sum(nat_interval(n, k), f), l + sum(nat_interval(n, m - 1), f), sequentially) = L.reallim_transform_eventually(ev, a)
    return by(L.real_series_from, r)


@theorem(theory="realanalysis")
def real_series_le(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat], y: real, z: real):
    given(hf=real_sums(f, y, s), hg=real_sums(g, z, s), h=all(implies(i in s, f(i) <= g(i)) for i in nat))
    show(y <= z)
    tf: tendsto_real(lambda n: sum(s & nat_interval(0, n), f), y, sequentially) = by(L.real_sums_def, hf)
    tg: tendsto_real(lambda n: sum(s & nat_interval(0, n), g), z, sequentially) = by(L.real_sums_def, hg)
    for n in nat:
        for x in nat:
            if x in s & nat_interval(0, n):
                xs: x in s and x in nat_interval(0, n) = L.member_inter_iff
                x1: x in s = L.conjD1(xs)
                le: f(x) <= g(x) = h
        fn: finite(nat_interval(0, n)) = L.finite_natseg
        fo: finite(s) | finite(nat_interval(0, n)) = L.disjI2(fn)
        fi: finite(s & nat_interval(0, n)) = L.finite_inter
        r: sum(s & nat_interval(0, n), f) <= sum(s & nat_interval(0, n), g) = L.sum_le(fi)
    ev: eventually(lambda n: sum(s & nat_interval(0, n), f) <= sum(s & nat_interval(0, n), g), sequentially) = L.always_eventually
    nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
    return L.reallim_le(tf, tg, nt, ev)


@theorem(theory="realanalysis")
def real_series_comparison_bound(f: Fn[nat, real], g: Fn[nat, real], s: Set[nat], z: real):
    given(hg=real_sums(g, z, s), h=all(implies(i in s, abs(f(i)) <= g(i)) for i in nat))
    show(any(real_sums(f, y, s) and abs(y) <= z for y in real))
    ex: any(real_sums(g, l, s) for l in real) = by(witness=z)
    for i in nat:
        if greater_eq(i, 0):
            if i in s:
                a: abs(f(i)) <= g(i) = h
    ab: any(all(implies(greater_eq(i, N), implies(i in s, abs(f(i)) <= g(i))) for i in nat) for N in nat) = by(witness=0)
    sf: any(real_sums(f, l, s) for l in real) = L.real_series_comparison(ex, ab)
    y = choose(sf)
    hy: real_sums(f, y, s) = auto
    neg: real_sums(lambda i: -g(i), -z, s) = L.real_series_neg(hg)
    for i in nat:
        if i in s:
            a1: abs(f(i)) <= g(i) = h
            u: f(i) <= g(i) = by(arith, a1)
    up: all(implies(i in s, f(i) <= g(i)) for i in nat) = auto
    for i in nat:
        if i in s:
            a2: abs(f(i)) <= g(i) = h
            lo: -g(i) <= f(i) = by(arith, a2)
    low: all(implies(i in s, -g(i) <= f(i)) for i in nat) = auto
    y1: y <= z = L.real_series_le(hy, hg, up)
    y2: -z <= y = L.real_series_le(neg, hy, low)
    ay: abs(y) <= z = by(arith, y1, y2)
    both: real_sums(f, y, s) and abs(y) <= z = L.conjI(hy, ay)
    return by(witness=y)


@theorem(theory="realanalysis")
def real_partial_sums_le_infsum_gen(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    given(ft=finite(t), sub=t <= s, pos=all(implies(i in s, 0 <= f(i)) for i in nat), h=real_summable(s, f))
    show(sum(t, f) <= real_infsum(s, f))
    lim: real_sums(f, real_infsum(s, f), s) = by(L.real_sums_infsum, h)
    for x in nat:
        if ~(x in t & s):
            if x in t:
                xs: x in s = L.subsetE
                cj: x in t and x in s = L.conjI(x in t, xs)
                both: x in t & s = by(L.member_inter_iff, cj)
    for x in nat:
        i1: (x in t & s) == (x in t and x in s) = L.member_inter_iff
        if x in t:
            xs2: x in s = L.subsetE
        q: (x in t & s) == (x in t) = by(auto, i1, xs2)
    ts: t & s == t = L.member_ext
    fts: finite(t & s) = by(ts, ft)
    for x in nat:
        if ~(x in t & s):
            nt: ~(x in t & s) = auto
            q2: (x in t & s) == (x in t) = by(ts)
            nt2: ~(x in t) = by(auto, q2, nt)
            z: (f(x) if x in t else 0) == 0 = L.if_not_P
    r: real_sums(lambda x: f(x) if x in t else 0, sum(t & s, lambda x: f(x) if x in t else 0), s) = L.real_series_finite_support
    for x in nat:
        if x in t:
            v: (f(x) if x in t else 0) == f(x) = L.if_P
    sv: sum(t, lambda x: f(x) if x in t else 0) == sum(t, f) = L.sum_eq
    sv2: sum(t & s, lambda x: f(x) if x in t else 0) == sum(t, f) = by(ts, sv)
    r2: real_sums(lambda x: f(x) if x in t else 0, sum(t, f), s) = by(sv2, r)
    for x in nat:
        if x in s:
            p: 0 <= f(x) = pos
            if x in t:
                v1: (f(x) if x in t else 0) == f(x) = L.if_P
                c1: (f(x) if x in t else 0) <= f(x) = by(arith, v1)
            else:
                v2: (f(x) if x in t else 0) == 0 = L.if_not_P
                c2: (f(x) if x in t else 0) <= f(x) = by(arith, v2, p)
            c: (f(x) if x in t else 0) <= f(x) = auto
    le: all(implies(x in s, (f(x) if x in t else 0) <= f(x)) for x in nat) = auto
    return L.real_series_le(r2, lim, le)


@theorem(theory="realanalysis")
def real_partial_sums_le_infsum(f: Fn[nat, real], n: nat, s: Set[nat]):
    given(pos=all(implies(i in s, 0 <= f(i)) for i in nat), h=real_summable(s, f))
    show(sum(s & nat_interval(0, n), f) <= real_infsum(s, f))
    fn: finite(nat_interval(0, n)) = L.finite_natseg
    fo: finite(s) | finite(nat_interval(0, n)) = L.disjI2(fn)
    fi: finite(s & nat_interval(0, n)) = L.finite_inter
    for x in nat:
        if x in s & nat_interval(0, n):
            xs: x in s and x in nat_interval(0, n) = L.member_inter_iff
            x1: x in s = L.conjD1(xs)
    sub: s & nat_interval(0, n) <= s = L.subsetI
    return L.real_partial_sums_le_infsum_gen(fi, sub, pos, h)


@theorem(theory="realanalysis")
def rea_series_cauchy_uniform(P: Pred[a], f: Fn[a, nat, real], s: Set[nat]):
    show(any(all(implies(0 < e, any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e) for x in a) for n in nat) for N in nat)) for e in real) for l in real_functions)
         == all(implies(0 < e, any(all(all(all(implies(N <= m and P(x), abs(sum(s & nat_interval(m, n), f(x))) < e) for x in a) for n in nat) for m in nat) for N in nat)) for e in real))
    if any(all(implies(0 < e, any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e) for x in a) for n in nat) for N in nat)) for e in real) for l in real_functions):
        h1: any(all(implies(0 < e, any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e) for x in a) for n in nat) for N in nat)) for e in real) for l in real_functions) = auto
        l = choose(h1)
        H: all(implies(0 < e, any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e) for x in a) for n in nat) for N in nat)) for e in real) = auto
        for e in real:
            if 0 < e:
                e2: 0 < e / 2 = linarith
                g1: any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e / 2) for x in a) for n in nat) for N in nat) = H
                N = choose(g1)
                for m in nat:
                    for n in nat:
                        for x in a:
                            if N + 1 <= m and P(x):
                                mm: N + 1 <= m = L.conjD1
                                px: P(x) = L.conjD2
                                if m <= n:
                                    mn: m <= n = auto
                                    u1: N <= n = by(arith, mm, mn)
                                    u2: N <= m - 1 = by(arith, mm)
                                    a1: N <= n and P(x) = L.conjI(u1, px)
                                    a2: N <= m - 1 and P(x) = L.conjI(u2, px)
                                    big: abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e / 2 = auto
                                    small: abs(sum(s & nat_interval(0, m - 1), f(x)) - l(x)) < e / 2 = auto
                                    le: m - 1 <= n = by(arith, mm, mn)
                                    sp: sum(s & nat_interval(0, n), f(x)) == sum(s & nat_interval(0, m - 1), f(x)) + sum(s & nat_interval(m - 1 + 1, n), f(x)) = L.sum_inter_natseg_split(le)
                                    m1: m - 1 + 1 == m = by(arith, mm)
                                    sp2: sum(s & nat_interval(0, n), f(x)) == sum(s & nat_interval(0, m - 1), f(x)) + sum(s & nat_interval(m, n), f(x)) = by(m1, sp)
                                    r1: abs(sum(s & nat_interval(m, n), f(x))) < e = by(linarith, big, small, sp2)
                                if ~(m <= n):
                                    nm: ~(m <= n) = auto
                                    for y in nat:
                                        i1: (y in s & nat_interval(m, n)) == (y in s and y in nat_interval(m, n)) = L.member_inter_iff
                                        i2: (y in nat_interval(m, n)) == (m <= y and y <= n) = L.member_natseg
                                        if y in s & nat_interval(m, n):
                                            p1: m <= y and y <= n = by(auto, i1, i2)
                                            p2: m <= y = L.conjD1(p1)
                                            p3: y <= n = L.conjD2(p1)
                                            le9: m <= n = by(linarith, p2, p3)
                                            bad: false = by(auto, le9, nm)
                                        q: (y in s & nat_interval(m, n)) == (y in Set[nat]()) = by(auto, L.member_empty)
                                    emp: s & nat_interval(m, n) == Set[nat]() = L.member_ext
                                    z0: sum(s & nat_interval(m, n), f(x)) == sum(Set[nat](), f(x)) = by(emp)
                                    z1: sum(Set[nat](), f(x)) == 0 = L.sum_empty
                                    z: sum(s & nat_interval(m, n), f(x)) == 0 = by(auto, z0, z1)
                                    za: abs(sum(s & nat_interval(m, n), f(x))) == abs(real(0)) = by(z)
                                    zb: abs(real(0)) == 0 = L.real_abs_0
                                    ep: 0 < e = auto
                                    r2: abs(sum(s & nat_interval(m, n), f(x))) < e = by(linarith, za, zb, ep)
                                r: abs(sum(s & nat_interval(m, n), f(x))) < e = by(taut, r1, r2)
                out: any(all(all(all(implies(M <= m and P(x), abs(sum(s & nat_interval(m, n), f(x))) < e) for x in a) for n in nat) for m in nat) for M in nat) = by(witness=N + 1)
        right: all(implies(0 < e, any(all(all(all(implies(N <= m and P(x), abs(sum(s & nat_interval(m, n), f(x))) < e) for x in a) for n in nat) for m in nat) for N in nat)) for e in real) = auto
    if all(implies(0 < e, any(all(all(all(implies(N <= m and P(x), abs(sum(s & nat_interval(m, n), f(x))) < e) for x in a) for n in nat) for m in nat) for N in nat)) for e in real):
        C: all(implies(0 < e, any(all(all(all(implies(N <= m and P(x), abs(sum(s & nat_interval(m, n), f(x))) < e) for x in a) for n in nat) for m in nat) for N in nat)) for e in real) = auto
        for x in a:
            if P(x):
                for e in real:
                    if 0 < e:
                        c1: any(all(all(all(implies(N <= m and P(y), abs(sum(s & nat_interval(m, n), f(y))) < e) for y in a) for n in nat) for m in nat) for N in nat) = C
                        N = choose(c1)
                        for m in nat:
                            for n in nat:
                                if greater_eq(m, N):
                                    ge: N <= m = auto
                                    k: abs(sum(s & nat_interval(m, n), f(x))) < e = auto
                        w: any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), f(x))) < e) for n in nat) for m in nat) for N in nat) = by(witness=N)
                c2: all(implies(0 < e, any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), f(x))) < e) for n in nat) for m in nat) for N in nat)) for e in real) = auto
                sx: any(real_sums(f(x), l, s) for l in real) = by(L.real_series_cauchy, c2)
                sm: real_summable(s, f(x)) = by(L.real_summable_def, sx)
                ss: real_sums(f(x), real_infsum(s, f(x)), s) = by(L.real_sums_infsum, sm)
                lim: tendsto_real(lambda n: sum(s & nat_interval(0, n), f(x)), real_infsum(s, f(x)), sequentially) = by(L.real_sums_def, ss)
                T: all(implies(0 < e, any(all(implies(N <= n, abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, lim)
        for e in real:
            if 0 < e:
                e2: 0 < e / 2 = linarith
                c3: any(all(all(all(implies(N <= m and P(x), abs(sum(s & nat_interval(m, n), f(x))) < e / 2) for x in a) for n in nat) for m in nat) for N in nat) = C
                N = choose(c3)
                for n in nat:
                    for x in a:
                        if N <= n and P(x):
                            nn: N <= n = L.conjD1
                            px: P(x) = L.conjD2
                            tx: all(implies(0 < e, any(all(implies(M <= n, abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e) for n in nat) for M in nat)) for e in real) = T
                            t2: any(all(implies(M <= k, abs(sum(s & nat_interval(0, k), f(x)) - real_infsum(s, f(x))) < e / 2) for k in nat) for M in nat) = tx
                            M = choose(t2)
                            m1: M <= n + M = linarith
                            near: abs(sum(s & nat_interval(0, n + M), f(x)) - real_infsum(s, f(x))) < e / 2 = auto
                            le: n <= n + M = linarith
                            sp: sum(s & nat_interval(0, n + M), f(x)) == sum(s & nat_interval(0, n), f(x)) + sum(s & nat_interval(n + 1, n + M), f(x)) = L.sum_inter_natseg_split(le)
                            u3: N <= n + 1 = by(arith, nn)
                            cj: N <= n + 1 and P(x) = L.conjI(u3, px)
                            tail: abs(sum(s & nat_interval(n + 1, n + M), f(x))) < e / 2 = auto
                            r: abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e = by(linarith, near, tail, sp)
                out2: any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - real_infsum(s, f(x))) < e) for x in a) for n in nat) for N in nat) = by(witness=N)
        left: any(all(implies(0 < e, any(all(all(implies(N <= n and P(x), abs(sum(s & nat_interval(0, n), f(x)) - l(x)) < e) for x in a) for n in nat) for N in nat)) for e in real) for l in real_functions) = by(witness=lambda x: real_infsum(s, f(x)))
    return L.iffI


@theorem(theory="realanalysis")
def real_summable_pos_subset(f: Fn[nat, real], s: Set[nat], t: Set[nat]):
    given(pos=all(implies(x in t, 0 <= f(x)) for x in nat), h=real_summable(t, f), sub=s <= t)
    show(real_summable(s, f))
    for n in nat:
        if greater_eq(n, 0) and n in t:
                nt: n in t = L.conjD2
                p: 0 <= f(n) = pos
                if n in s:
                    v: (f(n) if n in s else 0) == f(n) = L.if_P
                    a1: abs(f(n) if n in s else 0) <= f(n) = by(arith, v, p)
                else:
                    v2: (f(n) if n in s else 0) == 0 = L.if_not_P
                    a2: abs(f(n) if n in s else 0) <= f(n) = by(arith, v2, p)
                a: abs(f(n) if n in s else 0) <= f(n) = auto
    ex: any(all(implies(greater_eq(n, N) and n in t, abs(f(n) if n in s else 0) <= f(n)) for n in nat) for N in nat) = by(witness=0)
    cj: real_summable(t, f) and any(all(implies(greater_eq(n, N) and n in t, abs(f(n) if n in s else 0) <= f(n)) for n in nat) for N in nat) = L.conjI(h, ex)
    g: real_summable(t, lambda i: f(i) if i in s else 0) = L.real_summable_comparison_conj(cj)
    return L.real_summable_subset


@theorem(theory="realanalysis")
def real_summable_zeta_integer(m: nat, n: nat):
    given(h=2 <= m)
    show(real_summable(from_(n), lambda k: real_inverse(power(real(k), m))))
    for e in real:
        if 0 < e:
            ev: eventually(lambda k: real_inverse(real(k)) < e, sequentially) = by(L.arch_eventually_inv)
            for k in nat:
                if real_inverse(real(k)) < e:
                    p: 0 <= real(k) = auto
                    if 0 < real(k):
                        lt0: 0 < real_inverse(real(k)) = L.real_lt_inv
                        q1: 0 <= real_inverse(real(k)) = by(linarith, lt0)
                    if ~(0 < real(k)):
                        np: ~(0 < real(k)) = auto
                        z0: real(k) == 0 = by(arith, np, p)
                        zi: real_inverse(real(k)) == real_inverse(real(0)) = by(z0)
                        iz: real_inverse(real(0)) == 0 = L.real_inv_0
                        q2: 0 <= real_inverse(real(k)) = by(linarith, zi, iz)
                    q: 0 <= real_inverse(real(k)) = by(taut, q1, q2)
                    a: abs(real_inverse(real(k)) - 0) < e = by(arith, q, real_inverse(real(k)) < e)
            ev2: eventually(lambda k: abs(real_inverse(real(k)) - 0) < e, sequentially) = L.eventually_mono
    g0: tendsto_real(lambda k: real_inverse(real(k)), 0, sequentially) = L.tendsto_real_def
    d = L.real_series_diffs(g0, f=Fn[nat, real](lambda k: real_inverse(real(k))), k=1)
    d2 = L.real_series_lmul(d, c=2)
    sg: real_summable(from_(1), lambda k: 2 * (real_inverse(real(k)) - real_inverse(real(k + 1)))) = L.real_sums_summable(d2)
    for k in nat:
        if greater_eq(k, 1) and k in from_(1):
                k1: 1 <= k = L.conjD1
                kp: 0 < real(k) = by(arith, k1)
                kq: 0 < real(k + 1) = by(arith, k1)
                rk: 1 <= real(k) = by(arith, k1)
                le2: power(real(k), 2) <= power(real(k), m) = by(L.real_pow_mono, h, rk)
                sq: power(real(k), 2) == real(k) * real(k) = by(L.real_pow_2)
                k2: real(k + 1) <= 2 * real(k) = by(arith, k1)
                kp0: 0 <= real(k) = by(arith, k1)
                k3: real(k) * real(k + 1) <= real(k) * (2 * real(k)) = L.real_le_lmul(kp0, k2)
                prod: real(k) * real(k + 1) <= 2 * power(real(k), m) = by(linarith, k3, sq, le2)
                pos: 0 < real(k) * real(k + 1) = L.real_lt_mul(kp, kq)
                pm: 0 < power(real(k), m) = L.real_pow_lt
                i1: real_inverse(2 * power(real(k), m)) <= real_inverse(real(k) * real(k + 1)) = L.real_le_inv2(pos, prod)
                i2: real_inverse(2 * power(real(k), m)) == real_inverse(real(2)) * real_inverse(power(real(k), m)) = L.real_inv_mul
                two: real(2) * real(1) / 2 == 1 = linarith
                i3: real_inverse(real(2)) == 1 / 2 = L.real_inverse_divide
                i4: real_inverse(2 * power(real(k), m)) == 1 / 2 * real_inverse(power(real(k), m)) = by(i2, i3)
                half: real_inverse(power(real(k), m)) <= 2 * real_inverse(real(k) * real(k + 1)) = by(linarith, i1, i4)
                nk: ~(real(k) == 0) = by(arith, kp)
                nk1: ~(real(k + 1) == 0) = by(arith, kq)
                l1: real_inverse(real(k)) * real(k) == 1 = L.real_mul_linv(nk)
                l2: real_inverse(real(k + 1)) * real(k + 1) == 1 = L.real_mul_linv(nk1)
                s1x: (real_inverse(real(k)) - real_inverse(real(k + 1))) * (real(k) * real(k + 1)) == (real_inverse(real(k)) * real(k)) * real(k + 1) - (real_inverse(real(k + 1)) * real(k + 1)) * real(k) = ring
                t1x: (real_inverse(real(k)) * real(k)) * real(k + 1) == 1 * real(k + 1) = by(l1)
                t2x: (real_inverse(real(k + 1)) * real(k + 1)) * real(k) == 1 * real(k) = by(l2)
                plus: real(k + 1) == real(k) + 1 = by(arith)
                s2x: (real_inverse(real(k)) - real_inverse(real(k + 1))) * (real(k) * real(k + 1)) == 1 = by(linarith, s1x, t1x, t2x, plus)
                diff1: real_inverse(real(k) * real(k + 1)) == real_inverse(real(k)) - real_inverse(real(k + 1)) = L.real_mul_linv_uniq(s2x)
                lp: 0 < real_inverse(power(real(k), m)) = L.real_lt_inv(pm)
                nonneg: 0 <= real_inverse(power(real(k), m)) = by(linarith, lp)
                ab: abs(real_inverse(power(real(k), m))) == real_inverse(power(real(k), m)) = by(arith, nonneg)
                res: abs(real_inverse(power(real(k), m))) <= 2 * (real_inverse(real(k)) - real_inverse(real(k + 1))) = by(linarith, ab, half, diff1)
    ex: any(all(implies(greater_eq(k, N) and k in from_(1), abs(real_inverse(power(real(k), m))) <= 2 * (real_inverse(real(k)) - real_inverse(real(k + 1)))) for k in nat) for N in nat) = by(witness=1)
    cj: real_summable(from_(1), lambda k: 2 * (real_inverse(real(k)) - real_inverse(real(k + 1)))) and any(all(implies(greater_eq(k, N) and k in from_(1), abs(real_inverse(power(real(k), m))) <= 2 * (real_inverse(real(k)) - real_inverse(real(k + 1)))) for k in nat) for N in nat) = L.conjI(sg, ex)
    s1: real_summable(from_(1), lambda k: real_inverse(power(real(k), m))) = L.real_summable_comparison_conj(cj)
    q: real_summable(from_(1), lambda k: real_inverse(power(real(k), m))) == real_summable(from_(n), lambda k: real_inverse(power(real(k), m))) = L.real_summable_from_elsewhere_eq
    return by(auto, q, s1)


@theorem(theory="realanalysis")
def power_real_series_conv_imp_absconv_weak(a: Fn[nat, real], s: Set[nat], w: real, z: real):
    given(h=real_summable(s, lambda k: a(k) * power(z, k)), hw=abs(w) < abs(z))
    show(real_summable(s, lambda k: abs(a(k)) * power(w, k)))
    g: real_summable(s, lambda k: abs(a(k) * power(w, k))) = L.real_power_series_conv_imp_absconv(h, hw)
    for k in nat:
        if greater_eq(k, 0) and k in s:
                v1: abs(abs(a(k)) * power(w, k)) == abs(a(k)) * abs(power(w, k)) = by(L.real_abs_mul, L.real_abs_abs)
                v2: abs(a(k) * power(w, k)) == abs(a(k)) * abs(power(w, k)) = L.real_abs_mul
                v: abs(abs(a(k)) * power(w, k)) == abs(a(k) * power(w, k)) = by(auto, v1, v2)
                r: abs(abs(a(k)) * power(w, k)) <= abs(a(k) * power(w, k)) = by(arith, v)
    ex: any(all(implies(greater_eq(k, N) and k in s, abs(abs(a(k)) * power(w, k)) <= abs(a(k) * power(w, k))) for k in nat) for N in nat) = by(witness=0)
    cj: real_summable(s, lambda k: abs(a(k) * power(w, k))) and any(all(implies(greater_eq(k, N) and k in s, abs(abs(a(k)) * power(w, k)) <= abs(a(k) * power(w, k))) for k in nat) for N in nat) = L.conjI(g, ex)
    return L.real_summable_comparison_conj(cj)


NEW += [
    ("real_series_absconv_imp_conv", {"name": "real_null_seq_bounded", "ty": "thm", "vars": {"f": "nat ⇒ real"},
     "prop": "tendsto_real f 0 sequentially ⟶ (∃M. 0 ≤ M ∧ (∀n. abs (f n) ≤ M))"}),
    ("real_null_seq_bounded", {"name": "real_cauchy_product_partial", "ty": "thm", "vars": {"x": "nat ⇒ real", "y": "nat ⇒ real", "n": "nat"},
     "prop": "sum ({0..n}) (λk. sum ({0..k}) (λi. x i * y (k - i))) = sum ({0..n}) (λi. x i * sum ({0..n - i}) y)"}),
    ("real_cauchy_product_partial", {"name": "real_convolution_null", "ty": "thm", "vars": {"x": "nat ⇒ real", "f": "nat ⇒ real"},
     "prop": "real_summable (from 0) (λn. abs (x n)) ⟶ tendsto_real f 0 sequentially ⟶ tendsto_real (λn. sum ({0..n}) (λi. x i * f (n - i))) 0 sequentially"}),
    ("real_convolution_null", {"name": "real_series_mul_left", "ty": "thm", "vars": {"x": "nat ⇒ real", "y": "nat ⇒ real", "a": "real", "b": "real"},
     "prop": "real_sums x a (from 0) ⟶ real_sums y b (from 0) ⟶ real_summable (from 0) (λn. abs (x n)) ⟶ real_sums (λn. sum ({0..n}) (λi. x i * y (n - i))) (a * b) (from 0)"}),
]


@theorem(theory="realanalysis")
def real_null_seq_bounded(f: Fn[nat, real]):
    given(h=tendsto_real(f, 0, sequentially))
    show(any(0 <= M and all(abs(f(n)) <= M for n in nat) for M in real))
    u: all(implies(0 < e, any(all(implies(N <= n, abs(f(n) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, h)
    one: 0 < real(1) = linarith
    v: any(all(implies(N <= n, abs(f(n) - 0) < 1) for n in nat) for N in nat) = u
    N = choose(v)
    for k in nat:
        if k in nat_interval(0, N):
            p: 0 <= abs(f(k)) = L.real_abs_pos
    pos: all(implies(k in nat_interval(0, N), 0 <= abs(f(k))) for k in nat) = auto
    fin: finite(nat_interval(0, N)) = L.finite_natseg
    tot: sum(nat_interval(0, N), lambda k: abs(f(k))) <= sum(nat_interval(0, N), lambda k: abs(f(k))) = L.real_le_refl
    each: all(implies(k in nat_interval(0, N), abs(f(k)) <= sum(nat_interval(0, N), lambda j: abs(f(j)))) for k in nat) = L.sum_pos_bound(fin, pos, tot)
    pz: 0 <= sum(nat_interval(0, N), lambda k: abs(f(k))) = L.sum_pos_le(pos)
    for n in nat:
        if n <= N:
            nl: n <= N = auto
            z: 0 <= n = linarith
            cj: 0 <= n and n <= N = L.conjI(z, nl)
            ni: n in nat_interval(0, N) = by(L.member_natseg, cj)
            b1: abs(f(n)) <= sum(nat_interval(0, N), lambda j: abs(f(j))) = each
            r1: abs(f(n)) <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 = by(linarith, b1)
        if ~(n <= N):
            nn: ~(n <= N) = auto
            ge: N <= n = by(arith, nn)
            t1: abs(f(n) - 0) < 1 = auto
            t2: abs(f(n)) < 1 = by(L.real_sub_rzero, t1)
            r2: abs(f(n)) <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 = by(linarith, t2, pz)
        r: abs(f(n)) <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 = by(taut, r1, r2)
    M0: 0 <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 = by(linarith, pz)
    al: all(abs(f(n)) <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 for n in nat) = auto
    both: 0 <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 and all(abs(f(n)) <= sum(nat_interval(0, N), lambda j: abs(f(j))) + 1 for n in nat) = L.conjI(M0, al)
    return by(witness=sum(nat_interval(0, N), lambda j: abs(f(j))) + 1)


@theorem(theory="realanalysis")
def real_cauchy_product_partial(x: Fn[nat, real], y: Fn[nat, real], n: nat):
    show(sum(nat_interval(0, n), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == sum(nat_interval(0, n), lambda i: x(i) * sum(nat_interval(0, n - i), y)))
    match n:
        case 0:
            a1: sum(nat_interval(0, 0), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == sum(nat_interval(0, 0), lambda i: x(i) * y(0 - i)) = L.sum_sing_natseg
            a2: sum(nat_interval(0, 0), lambda i: x(i) * y(0 - i)) == x(0) * y(0 - 0) = L.sum_sing_natseg
            a3: sum(nat_interval(0, 0), lambda i: x(i) * sum(nat_interval(0, 0 - i), y)) == x(0) * sum(nat_interval(0, 0 - 0), y) = L.sum_sing_natseg
            z: 0 - 0 == 0 = by(arith)
            a4: sum(nat_interval(0, 0 - 0), y) == sum(nat_interval(0, 0), y) = by(z)
            a5: sum(nat_interval(0, 0), y) == y(0) = L.sum_sing_natseg
            a6: y(0 - 0) == y(0) = by(z)
            return by(auto, a1, a2, a3, a4, a5, a6)
        case Suc(m):
            ih = real_cauchy_product_partial(x, y, m)
            p0: 0 < m + 1 = linarith
            le0: 0 <= m + 1 = linarith
            pm: m + 1 - 1 == m = by(arith)
            l1: sum(nat_interval(0, m + 1), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == sum(nat_interval(0, m + 1 - 1), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) + sum(nat_interval(0, m + 1), lambda i: x(i) * y(m + 1 - i)) = L.sum_clauses_right(p0, le0)
            l2: sum(nat_interval(0, m + 1 - 1), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == sum(nat_interval(0, m), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) = by(pm)
            r1: sum(nat_interval(0, m + 1), lambda i: x(i) * sum(nat_interval(0, m + 1 - i), y)) == sum(nat_interval(0, m + 1 - 1), lambda i: x(i) * sum(nat_interval(0, m + 1 - i), y)) + x(m + 1) * sum(nat_interval(0, m + 1 - (m + 1)), y) = L.sum_clauses_right(p0, le0)
            r2: sum(nat_interval(0, m + 1 - 1), lambda i: x(i) * sum(nat_interval(0, m + 1 - i), y)) == sum(nat_interval(0, m), lambda i: x(i) * sum(nat_interval(0, m + 1 - i), y)) = by(pm)
            for i in nat:
                if 0 <= i:
                    if i <= m:
                        im: i <= m = auto
                        q0: 0 < m + 1 - i = by(arith, im)
                        q1: 0 <= m + 1 - i = linarith
                        q2: m + 1 - i - 1 == m - i = by(arith, im)
                        s1: sum(nat_interval(0, m + 1 - i), y) == sum(nat_interval(0, m + 1 - i - 1), y) + y(m + 1 - i) = L.sum_clauses_right(q0, q1)
                        s2: sum(nat_interval(0, m + 1 - i - 1), y) == sum(nat_interval(0, m - i), y) = by(q2)
                        s3: sum(nat_interval(0, m + 1 - i), y) == sum(nat_interval(0, m - i), y) + y(m + 1 - i) = by(linarith, s1, s2)
                        s4: x(i) * sum(nat_interval(0, m + 1 - i), y) == x(i) * (sum(nat_interval(0, m - i), y) + y(m + 1 - i)) = by(s3)
                        s5: x(i) * (sum(nat_interval(0, m - i), y) + y(m + 1 - i)) == x(i) * sum(nat_interval(0, m - i), y) + x(i) * y(m + 1 - i) = L.real_add_ldistrib
                        t: x(i) * sum(nat_interval(0, m + 1 - i), y) == x(i) * sum(nat_interval(0, m - i), y) + x(i) * y(m + 1 - i) = by(linarith, s4, s5)
            r3: sum(nat_interval(0, m), lambda i: x(i) * sum(nat_interval(0, m + 1 - i), y)) == sum(nat_interval(0, m), lambda i: x(i) * sum(nat_interval(0, m - i), y) + x(i) * y(m + 1 - i)) = L.sum_eq_natseg
            r4: sum(nat_interval(0, m), lambda i: x(i) * sum(nat_interval(0, m - i), y) + x(i) * y(m + 1 - i)) == sum(nat_interval(0, m), lambda i: x(i) * sum(nat_interval(0, m - i), y)) + sum(nat_interval(0, m), lambda i: x(i) * y(m + 1 - i)) = L.sum_add_natseg
            l3: sum(nat_interval(0, m + 1), lambda i: x(i) * y(m + 1 - i)) == sum(nat_interval(0, m + 1 - 1), lambda i: x(i) * y(m + 1 - i)) + x(m + 1) * y(m + 1 - (m + 1)) = L.sum_clauses_right(p0, le0)
            l4: sum(nat_interval(0, m + 1 - 1), lambda i: x(i) * y(m + 1 - i)) == sum(nat_interval(0, m), lambda i: x(i) * y(m + 1 - i)) = by(pm)
            zz: m + 1 - (m + 1) == 0 = by(arith)
            y0: sum(nat_interval(0, m + 1 - (m + 1)), y) == sum(nat_interval(0, 0), y) = by(zz)
            y1: sum(nat_interval(0, 0), y) == y(0) = L.sum_sing_natseg
            y2: x(m + 1) * sum(nat_interval(0, m + 1 - (m + 1)), y) == x(m + 1) * y(0) = by(y0, y1)
            y3: x(m + 1) * y(m + 1 - (m + 1)) == x(m + 1) * y(0) = by(zz)
            return by(linarith, ih, l1, l2, r1, r2, r3, r4, l3, l4, y2, y3)


@theorem(theory="realanalysis")
def real_convolution_null(x: Fn[nat, real], f: Fn[nat, real]):
    given(hx=real_summable(from_(0), lambda n: abs(x(n))), hf=tendsto_real(f, 0, sequentially))
    show(tendsto_real(lambda n: sum(nat_interval(0, n), lambda i: x(i) * f(n - i)), 0, sequentially))
    K = real_infsum(from_(0), lambda n: abs(x(n)))
    sm: real_sums(lambda n: abs(x(n)), real_infsum(from_(0), lambda n: abs(x(n))), from_(0)) = by(L.real_sums_infsum, hx)
    tl: tendsto_real(lambda n: sum(nat_interval(0, n), lambda k: abs(x(k))), real_infsum(from_(0), lambda n: abs(x(n))), sequentially) = by(L.real_series_from, sm)
    for n in nat:
        for k in nat:
            if k in from_(0):
                p: 0 <= abs(x(k)) = L.real_abs_pos
        nn: all(implies(k in from_(0), 0 <= abs(x(k))) for k in nat) = auto
        a: sum(from_(0) & nat_interval(0, n), lambda k: abs(x(k))) <= real_infsum(from_(0), lambda n: abs(x(n))) = L.real_partial_sums_le_infsum(nn, hx)
        e: from_(0) & nat_interval(0, n) == nat_interval(0, n) = L.from_inter_natseg
        le: sum(nat_interval(0, n), lambda k: abs(x(k))) <= real_infsum(from_(0), lambda n: abs(x(n))) = by(e, a)
    bound: all(sum(nat_interval(0, n), lambda k: abs(x(k))) <= real_infsum(from_(0), lambda n: abs(x(n))) for n in nat) = auto
    z0: 0 <= sum(nat_interval(0, 0), lambda k: abs(x(k))) = by(L.sum_sing_natseg, L.real_abs_pos)
    b0: sum(nat_interval(0, 0), lambda k: abs(x(k))) <= real_infsum(from_(0), lambda n: abs(x(n))) = bound
    Kp: 0 <= real_infsum(from_(0), lambda n: abs(x(n))) = by(linarith, z0, b0)
    bd: any(0 <= M and all(abs(f(n)) <= M for n in nat) for M in real) = by(L.real_null_seq_bounded, hf)
    M = choose(bd)
    Mp: 0 <= M = auto
    Mb: all(abs(f(n)) <= M for n in nat) = auto
    uf: all(implies(0 < e, any(all(implies(N <= n, abs(f(n) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, hf)
    ux: all(implies(0 < e, any(all(implies(N <= n, abs(sum(nat_interval(0, n), lambda k: abs(x(k))) - real_infsum(from_(0), lambda n: abs(x(n)))) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, tl)
    for e in real:
        if 0 < e:
            k1: ~(2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1) == 0) = by(arith, Kp)
            m1: ~(2 * (M + 1) == 0) = by(arith, Mp)
            d1: e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)) * (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)) == e = L.real_div_rmul(k1)
            d2: e / (2 * (M + 1)) * (2 * (M + 1)) == e = L.real_div_rmul(m1)
            Kq: 0 < 2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1) = by(linarith, Kp)
            Mq: 0 < 2 * (M + 1) = by(linarith, Mp)
            e1p: 0 < e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)) = L.real_lt_div(Kq)
            e2p: 0 < e / (2 * (M + 1)) = L.real_lt_div(Mq)
            g1: any(all(implies(N <= n, abs(f(n) - 0) < e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) for n in nat) for N in nat) = uf
            g2: any(all(implies(N <= n, abs(sum(nat_interval(0, n), lambda k: abs(x(k))) - real_infsum(from_(0), lambda n: abs(x(n)))) < e / (2 * (M + 1))) for n in nat) for N in nat) = ux
            N1 = choose(g1)
            N2 = choose(g2)
            for n in nat:
                if N1 + N2 <= n:
                    nb: N1 + N2 <= n = auto
                    le2: N2 <= n = by(arith, nb)
                    z1: 0 <= N2 + 1 = linarith
                    sp: sum(nat_interval(0, N2), lambda i: x(i) * f(n - i)) + sum(nat_interval(N2 + 1, n), lambda i: x(i) * f(n - i)) == sum(nat_interval(0, n), lambda i: x(i) * f(n - i)) = L.sum_combine_r
                    spa: sum(nat_interval(0, N2), lambda i: abs(x(i))) + sum(nat_interval(N2 + 1, n), lambda i: abs(x(i))) == sum(nat_interval(0, n), lambda i: abs(x(i))) = L.sum_combine_r
                    for i in nat:
                        if 0 <= i:
                            if i <= N2:
                                iN: i <= N2 = auto
                                big: N1 <= n - i = by(arith, iN, nb)
                                s0: abs(f(n - i) - 0) < e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)) = auto
                                s1: abs(f(n - i)) <= e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)) = by(arith, s0)
                                ax: 0 <= abs(x(i)) = L.real_abs_pos
                                s2: abs(x(i)) * abs(f(n - i)) <= abs(x(i)) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = L.real_le_lmul(ax, s1)
                                ab: abs(x(i) * f(n - i)) == abs(x(i)) * abs(f(n - i)) = L.real_abs_mul
                                t1: abs(x(i) * f(n - i)) <= abs(x(i)) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = by(linarith, s2, ab)
                    for i in nat:
                        if N2 + 1 <= i:
                            if i <= n:
                                mb: abs(f(n - i)) <= M = Mb
                                ax2: 0 <= abs(x(i)) = L.real_abs_pos
                                u2: abs(x(i)) * abs(f(n - i)) <= abs(x(i)) * M = L.real_le_lmul(ax2, mb)
                                ab2: abs(x(i) * f(n - i)) == abs(x(i)) * abs(f(n - i)) = L.real_abs_mul
                                t2: abs(x(i) * f(n - i)) <= abs(x(i)) * M = by(linarith, u2, ab2)
                    fin1: finite(nat_interval(0, N2)) = L.finite_natseg
                    fin2: finite(nat_interval(N2 + 1, n)) = L.finite_natseg
                    A1: abs(sum(nat_interval(0, N2), lambda i: x(i) * f(n - i))) <= sum(nat_interval(0, N2), lambda i: abs(x(i) * f(n - i))) = L.sum_abs_natseg
                    A2: sum(nat_interval(0, N2), lambda i: abs(x(i) * f(n - i))) <= sum(nat_interval(0, N2), lambda i: abs(x(i)) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)))) = L.sum_le_natseg
                    A3: sum(nat_interval(0, N2), lambda i: abs(x(i)) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1)))) == sum(nat_interval(0, N2), lambda i: abs(x(i))) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = L.sum_rmul
                    B1: abs(sum(nat_interval(N2 + 1, n), lambda i: x(i) * f(n - i))) <= sum(nat_interval(N2 + 1, n), lambda i: abs(x(i) * f(n - i))) = L.sum_abs_natseg
                    B2: sum(nat_interval(N2 + 1, n), lambda i: abs(x(i) * f(n - i))) <= sum(nat_interval(N2 + 1, n), lambda i: abs(x(i)) * M) = L.sum_le_natseg
                    B3: sum(nat_interval(N2 + 1, n), lambda i: abs(x(i)) * M) == sum(nat_interval(N2 + 1, n), lambda i: abs(x(i))) * M = L.sum_rmul
                    S2: sum(nat_interval(0, N2), lambda i: abs(x(i))) <= real_infsum(from_(0), lambda n: abs(x(n))) = bound
                    Sn: sum(nat_interval(0, n), lambda i: abs(x(i))) <= real_infsum(from_(0), lambda n: abs(x(n))) = bound
                    refl: N2 <= N2 = linarith
                    near: abs(sum(nat_interval(0, N2), lambda k: abs(x(k))) - real_infsum(from_(0), lambda n: abs(x(n)))) < e / (2 * (M + 1)) = auto
                    tail: sum(nat_interval(N2 + 1, n), lambda i: abs(x(i))) <= e / (2 * (M + 1)) = by(arith, near, Sn, spa, S2)
                    e1n: 0 <= (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = by(linarith, e1p)
                    W0: (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) * sum(nat_interval(0, N2), lambda i: abs(x(i))) <= (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) * real_infsum(from_(0), lambda n: abs(x(n))) = L.real_le_lmul(e1n, S2)
                    c2: (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) * sum(nat_interval(0, N2), lambda i: abs(x(i))) == sum(nat_interval(0, N2), lambda i: abs(x(i))) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = L.real_mult_comm
                    c3: (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) * real_infsum(from_(0), lambda n: abs(x(n))) == real_infsum(from_(0), lambda n: abs(x(n))) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = L.real_mult_comm
                    W1: sum(nat_interval(0, N2), lambda i: abs(x(i))) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) <= real_infsum(from_(0), lambda n: abs(x(n))) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) = by(linarith, W0, c2, c3)
                    W2: M * sum(nat_interval(N2 + 1, n), lambda i: abs(x(i))) <= M * (e / (2 * (M + 1))) = L.real_le_lmul(Mp, tail)
                    c1: M * sum(nat_interval(N2 + 1, n), lambda i: abs(x(i))) == sum(nat_interval(N2 + 1, n), lambda i: abs(x(i))) * M = L.real_mult_comm
                    h1: real_infsum(from_(0), lambda n: abs(x(n))) * (e / (2 * (real_infsum(from_(0), lambda n: abs(x(n))) + 1))) < e / 2 = by(arith, d1, e1p)
                    h2: M * (e / (2 * (M + 1))) < e / 2 = by(arith, d2, e2p)
                    res: abs(sum(nat_interval(0, n), lambda i: x(i) * f(n - i)) - 0) < e = by(arith, sp, A1, A2, A3, B1, B2, B3, W1, W2, c1, h1, h2)
            out: any(all(implies(N <= n, abs(sum(nat_interval(0, n), lambda i: x(i) * f(n - i)) - 0) < e) for n in nat) for N in nat) = by(witness=N1 + N2)
    return L.reallim_sequentially


@theorem(theory="realanalysis")
def real_series_mul_left(x: Fn[nat, real], y: Fn[nat, real], a: real, b: real):
    given(hx=real_sums(x, a, from_(0)), hy=real_sums(y, b, from_(0)), hab=real_summable(from_(0), lambda n: abs(x(n))))
    show(real_sums(lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)), a * b, from_(0)))
    A: tendsto_real(lambda n: sum(nat_interval(0, n), x), a, sequentially) = by(L.real_series_from, hx)
    B: tendsto_real(lambda n: sum(nat_interval(0, n), y), b, sequentially) = by(L.real_series_from, hy)
    k: tendsto_real(lambda n: b, b, sequentially) = L.reallim_const
    beta: tendsto_real(lambda n: sum(nat_interval(0, n), y) - b, b - b, sequentially) = L.reallim_sub(B, k)
    bz: b - b == 0 = linarith
    beta0: tendsto_real(lambda n: sum(nat_interval(0, n), y) - b, 0, sequentially) = by(bz, beta)
    cn: tendsto_real(lambda n: sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b)), 0, sequentially) = L.real_convolution_null(hab, beta0, f=Fn[nat, real](lambda n: sum(nat_interval(0, n), y) - b), x=x)
    la: tendsto_real(lambda n: b * sum(nat_interval(0, n), x), b * a, sequentially) = L.reallim_lmul(A)
    s: tendsto_real(lambda n: sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b)) + b * sum(nat_interval(0, n), x), 0 + b * a, sequentially) = L.reallim_add(cn, la)
    for n in nat:
        p: sum(nat_interval(0, n), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == sum(nat_interval(0, n), lambda i: x(i) * sum(nat_interval(0, n - i), y)) = L.real_cauchy_product_partial
        for i in nat:
            if 0 <= i:
                if i <= n:
                    q: x(i) * (sum(nat_interval(0, n - i), y) - b) + b * x(i) == x(i) * sum(nat_interval(0, n - i), y) = ring
        q1: sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b) + b * x(i)) == sum(nat_interval(0, n), lambda i: x(i) * sum(nat_interval(0, n - i), y)) = L.sum_eq_natseg
        q2: sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b) + b * x(i)) == sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b)) + sum(nat_interval(0, n), lambda i: b * x(i)) = L.sum_add_natseg
        q3: sum(nat_interval(0, n), lambda i: b * x(i)) == b * sum(nat_interval(0, n), x) = L.sum_lmul
        r: sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b)) + b * sum(nat_interval(0, n), x) == sum(nat_interval(0, n), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) = by(linarith, p, q1, q2, q3)
    ev: eventually(lambda n: sum(nat_interval(0, n), lambda i: x(i) * (sum(nat_interval(0, n - i), y) - b)) + b * sum(nat_interval(0, n), x) == sum(nat_interval(0, n), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))), sequentially) = L.always_eventually
    t: tendsto_real(lambda n: sum(nat_interval(0, n), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))), 0 + b * a, sequentially) = L.reallim_transform_eventually(ev, s)
    vv: 0 + b * a == a * b = ring
    t2: tendsto_real(lambda n: sum(nat_interval(0, n), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))), a * b, sequentially) = by(vv, t)
    return by(L.real_series_from, t2)


@theorem(theory="realanalysis")
def real_series_mul(x: Fn[nat, real], y: Fn[nat, real], a: real, b: real):
    given(hx=real_sums(x, a, from_(0)), hy=real_sums(y, b, from_(0)),
          hab=real_summable(from_(0), lambda n: abs(x(n))) or real_summable(from_(0), lambda n: abs(y(n))))
    show(real_sums(lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)), a * b, from_(0)))
    if real_summable(from_(0), lambda n: abs(x(n))):
        u: real_summable(from_(0), lambda n: abs(x(n))) = auto
        r1: real_sums(lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)), a * b, from_(0)) = L.real_series_mul_left(hx, hy, u)
    if real_summable(from_(0), lambda n: abs(y(n))):
        v: real_summable(from_(0), lambda n: abs(y(n))) = auto
        s: real_sums(lambda n: sum(nat_interval(0, n), lambda i: y(i) * x(n - i)), b * a, from_(0)) = L.real_series_mul_left(hy, hx, v)
        for n in nat:
            rf: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) == (0 if n < 0 else sum(nat_interval(0, n - 0), lambda i: x(n - i) * y(n - (n - i)))) = L.sum_reflect
            nz: ~(n < 0) = by(arith)
            rf2: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) == sum(nat_interval(0, n - 0), lambda i: x(n - i) * y(n - (n - i))) = by(L.if_not_P, rf, nz)
            z: n - 0 == n = by(arith)
            rf3: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) == sum(nat_interval(0, n), lambda i: x(n - i) * y(n - (n - i))) = by(z, rf2)
            for i in nat:
                if 0 <= i:
                    if i <= n:
                        w: n - (n - i) == i = by(arith, i <= n)
                        w2: x(n - i) * y(n - (n - i)) == x(n - i) * y(i) = by(w)
                        w3: x(n - i) * y(i) == y(i) * x(n - i) = L.real_mult_comm
                        w4: x(n - i) * y(n - (n - i)) == y(i) * x(n - i) = by(linarith, w2, w3)
            rf4: sum(nat_interval(0, n), lambda i: x(n - i) * y(n - (n - i))) == sum(nat_interval(0, n), lambda i: y(i) * x(n - i)) = L.sum_eq_natseg
            fin: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) == sum(nat_interval(0, n), lambda i: y(i) * x(n - i)) = by(linarith, rf3, rf4)
        fe: (lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))) == (lambda n: sum(nat_interval(0, n), lambda i: y(i) * x(n - i))) = L.extension
        cm: b * a == a * b = ring
        r2: real_sums(lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)), a * b, from_(0)) = by(fe, cm, s)
    return by(taut, hab, r1, r2)


@theorem(theory="realanalysis")
def real_summable_mul_left(x: Fn[nat, real], y: Fn[nat, real], m: nat, n: nat, p: nat):
    given(hx=real_summable(from_(m), lambda k: abs(x(k))), hy=real_summable(from_(n), y))
    show(real_summable(from_(p), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))))
    e1: real_summable(from_(m), lambda k: abs(x(k))) == real_summable(from_(0), lambda k: abs(x(k))) = L.real_summable_from_elsewhere_eq
    ax: real_summable(from_(0), lambda k: abs(x(k))) = by(auto, e1, hx)
    e2: real_summable(from_(n), y) == real_summable(from_(0), y) = L.real_summable_from_elsewhere_eq
    ay: real_summable(from_(0), y) = by(auto, e2, hy)
    sx: real_summable(from_(0), x) = L.real_series_absconv_imp_conv(ax)
    ex: any(real_sums(x, l, from_(0)) for l in real) = by(L.real_summable_def, sx)
    ey: any(real_sums(y, l, from_(0)) for l in real) = by(L.real_summable_def, ay)
    A = choose(ex)
    B = choose(ey)
    disj: real_summable(from_(0), lambda n: abs(x(n))) or real_summable(from_(0), lambda n: abs(y(n))) = auto
    r: real_sums(lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i)), A * B, from_(0)) = L.real_series_mul
    s: real_summable(from_(0), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) = L.real_sums_summable(r)
    e3: real_summable(from_(0), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == real_summable(from_(p), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) = L.real_summable_from_elsewhere_eq
    return by(auto, e3, s)


@theorem(theory="realanalysis")
def real_summable_mul_right(x: Fn[nat, real], y: Fn[nat, real], m: nat, n: nat, p: nat):
    given(hx=real_summable(from_(m), x), hy=real_summable(from_(n), lambda k: abs(y(k))))
    show(real_summable(from_(p), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))))
    e1: real_summable(from_(n), lambda k: abs(y(k))) == real_summable(from_(0), lambda k: abs(y(k))) = L.real_summable_from_elsewhere_eq
    ay: real_summable(from_(0), lambda k: abs(y(k))) = by(auto, e1, hy)
    e2: real_summable(from_(m), x) == real_summable(from_(0), x) = L.real_summable_from_elsewhere_eq
    ax: real_summable(from_(0), x) = by(auto, e2, hx)
    sy: real_summable(from_(0), y) = L.real_series_absconv_imp_conv(ay)
    ex: any(real_sums(x, l, from_(0)) for l in real) = by(L.real_summable_def, ax)
    ey: any(real_sums(y, l, from_(0)) for l in real) = by(L.real_summable_def, sy)
    A = choose(ex)
    B = choose(ey)
    disj: real_summable(from_(0), lambda n: abs(x(n))) or real_summable(from_(0), lambda n: abs(y(n))) = auto
    r: real_sums(lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i)), A * B, from_(0)) = L.real_series_mul
    s: real_summable(from_(0), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) = L.real_sums_summable(r)
    e3: real_summable(from_(0), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) == real_summable(from_(p), lambda k: sum(nat_interval(0, k), lambda i: x(i) * y(k - i))) = L.real_summable_from_elsewhere_eq
    return by(auto, e3, s)


NEW += [
    ("reallim_null_comparison", {"name": "real_step_mono", "ty": "thm", "vars": {"s": "nat ⇒ real", "m": "nat", "k": "nat"},
     "prop": "(∀n. s n ≤ s (Suc n)) ⟶ s m ≤ s (m + k)"}),
]


@theorem(theory="realanalysis")
def real_step_mono(s: Fn[nat, real], m: nat, k: nat):
    given(h=all(s(n) <= s(Suc(n)) for n in nat))
    show(s(m) <= s(m + k))
    match k:
        case 0:
            e: m + 0 == m = by(arith)
            r: s(m) <= s(m) = linarith
            return by(e, r)
        case Suc(j):
            ih: s(m) <= s(m + j) = real_step_mono(s, m, j)
            st: s(m + j) <= s(m + j + 1) = h
            eq: m + (j + 1) == m + j + 1 = by(arith)
            st3: s(m + j) <= s(m + (j + 1)) = by(eq, st)
            return L.real_le_trans(ih, st3)


@theorem(theory="realanalysis")
def convergent_real_bounded_monotone(s: Fn[nat, real]):
    given(hb=real_bounded(image(s, Set[nat].univ)),
          hm=all(s(n) <= s(Suc(n)) for n in nat) or all(s(Suc(n)) <= s(n) for n in nat))
    show(any(tendsto_real(s, l, sequentially) for l in real))
    bd: any(all(implies(y in image(s, Set[nat].univ), abs(y) <= B) for y in real) for B in real) = by(L.real_bounded_def, hb)
    B = choose(bd)
    Bb: all(implies(y in image(s, Set[nat].univ), abs(y) <= B) for y in real) = auto
    for n in nat:
        nu: n in Set[nat].univ = L.member_univ
        cj: s(n) == s(n) and n in Set[nat].univ = L.conjI(s(n) == s(n), nu)
        ex: any(s(n) == s(x) and x in Set[nat].univ for x in nat) = by(witness=n)
        im: s(n) in image(s, Set[nat].univ) = L.in_image
        b: abs(s(n)) <= B = Bb
    bs: all(abs(s(n)) <= B for n in nat) = auto
    if all(s(n) <= s(Suc(n)) for n in nat):
        inc: all(s(n) <= s(Suc(n)) for n in nat) = auto
        for m in nat:
            for n in nat:
                if m <= n:
                    mn: m <= n = auto
                    st: s(m) <= s(m + (n - m)) = L.real_step_mono
                    e: m + (n - m) == n = by(arith, mn)
                    r: s(m) <= s(n) = by(e, st)
        mo1: all(all(implies(m <= n, s(m) <= s(n)) for n in nat) for m in nat) = auto
        both1: all(all(implies(m <= n, s(m) <= s(n)) for n in nat) for m in nat) or all(all(implies(m <= n, s(n) <= s(m)) for n in nat) for m in nat) = L.disjI1(mo1)
    if all(s(Suc(n)) <= s(n) for n in nat):
        dec: all(s(Suc(n)) <= s(n) for n in nat) = auto
        for n in nat:
            d: s(Suc(n)) <= s(n) = dec
            g: -s(n) <= -s(Suc(n)) = by(linarith, d)
        ginc: all(-s(n) <= -s(Suc(n)) for n in nat) = auto
        for m in nat:
            for n in nat:
                if m <= n:
                    mn2: m <= n = auto
                    st2: -s(m) <= -s(m + (n - m)) = L.real_step_mono(ginc, s=Fn[nat, real](lambda i: -s(i)), m=m, k=n - m)
                    e2: m + (n - m) == n = by(arith, mn2)
                    st3: -s(m) <= -s(n) = by(e2, st2)
                    r2: s(n) <= s(m) = by(linarith, st3)
        mo2: all(all(implies(m <= n, s(n) <= s(m)) for n in nat) for m in nat) = auto
        both2: all(all(implies(m <= n, s(m) <= s(n)) for n in nat) for m in nat) or all(all(implies(m <= n, s(n) <= s(m)) for n in nat) for m in nat) = L.disjI2(mo2)
    both: all(all(implies(m <= n, s(m) <= s(n)) for n in nat) for m in nat) or all(all(implies(m <= n, s(n) <= s(m)) for n in nat) for m in nat) = by(taut, hm, both1, both2)
    lim: any(all(implies(0 < e, any(all(implies(N <= n, abs(s(n) - l) < e) for n in nat) for N in nat)) for e in real) for l in real) = L.convergent_bounded_monotone(bs, both)
    l = choose(lim)
    hl: all(implies(0 < e, any(all(implies(N <= n, abs(s(n) - l) < e) for n in nat) for N in nat)) for e in real) = auto
    t: tendsto_real(s, l, sequentially) = L.reallim_sequentially
    return by(witness=l)


@theorem(theory="realanalysis")
def reallim_transform_withinreal_set_imp(a: real, f: Fn[real, real], l: real, s: Set[real], t: Set[real]):
    given(h=eventually(lambda x: (x in s) == (x in t), atreal(a)))
    show(implies(tendsto_real(f, l, within(atreal(a), s)), tendsto_real(f, l, within(atreal(a), t))))
    if tendsto_real(f, l, within(atreal(a), s)):
        H: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real) for d in real)) for e in real) = by(L.reallim_withinreal)
        ev: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, (x in s) == (x in t))) for x in real) for d in real) = by(L.eventually_atreal, h)
        d0 = choose(ev)
        d0p: 0 < d0 = auto
        d0h: all(implies(0 < abs(x - a), implies(abs(x - a) < d0, (x in s) == (x in t))) for x in real) = auto
        for e in real:
            if 0 < e:
                ex: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real) for d in real) = H
                d = choose(ex)
                dp: 0 < d = auto
                dh: all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e))) for x in real) = auto
                mp: 0 < min(d, d0) = by(linarith, dp, d0p)
                for x in real:
                    if x in t:
                        if 0 < abs(x - a):
                            if abs(x - a) < min(d, d0):
                                c1: abs(x - a) < d0 = linarith
                                c2: abs(x - a) < d = linarith
                                eq: (x in s) == (x in t) = d0h
                                xs: x in s = by(auto, eq)
                                r: abs(f(x) - l) < e = dh
                al: all(implies(x in t, implies(0 < abs(x - a), implies(abs(x - a) < min(d, d0), abs(f(x) - l) < e))) for x in real) = auto
                cj: 0 < min(d, d0) and all(implies(x in t, implies(0 < abs(x - a), implies(abs(x - a) < min(d, d0), abs(f(x) - l) < e))) for x in real) = L.conjI(mp, al)
                out: any(0 < dd and all(implies(x in t, implies(0 < abs(x - a), implies(abs(x - a) < dd, abs(f(x) - l) < e))) for x in real) for dd in real) = by(witness=min(d, d0))
        r2: tendsto_real(f, l, within(atreal(a), t)) = L.reallim_withinreal


@theorem(theory="realanalysis")
def reallim_transform_withinreal_set(a: real, f: Fn[real, real], l: real, s: Set[real], t: Set[real]):
    given(h=eventually(lambda x: (x in s) == (x in t), atreal(a)))
    show(tendsto_real(f, l, within(atreal(a), s)) == tendsto_real(f, l, within(atreal(a), t)))
    for x in real:
        if (x in s) == (x in t):
            q: (x in t) == (x in s) = by(auto)
    h2: eventually(lambda x: (x in t) == (x in s), atreal(a)) = L.eventually_mono
    if tendsto_real(f, l, within(atreal(a), s)):
        r1: tendsto_real(f, l, within(atreal(a), t)) = L.reallim_transform_withinreal_set_imp
    if tendsto_real(f, l, within(atreal(a), t)):
        r2: tendsto_real(f, l, within(atreal(a), s)) = L.reallim_transform_withinreal_set_imp
    return L.iffI


@theorem(theory="realanalysis")
def reallim_compose_within(f: Fn[a, real], g: Fn[real, real], net: "'a net", s: Set[real], y: real, z: real):
    given(hf=tendsto_real(f, y, net), he=eventually(lambda w: f(w) in s and implies(f(w) == y, g(y) == z), net),
          hg=tendsto_real(g, z, within(atreal(y), s)))
    show(tendsto_real(comp_fun(g, f), z, net))
    G: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(0 < abs(x - y), implies(abs(x - y) < d, abs(g(x) - z) < e))) for x in real) for d in real)) for e in real) = by(L.reallim_withinreal, hg)
    F: all(implies(0 < e, eventually(lambda w: abs(f(w) - y) < e, net)) for e in real) = by(L.tendsto_real_def, hf)
    for e in real:
        if 0 < e:
            ex: any(0 < d and all(implies(x in s, implies(0 < abs(x - y), implies(abs(x - y) < d, abs(g(x) - z) < e))) for x in real) for d in real) = G
            d = choose(ex)
            dp: 0 < d = auto
            dh: all(implies(x in s, implies(0 < abs(x - y), implies(abs(x - y) < d, abs(g(x) - z) < e))) for x in real) = auto
            e1: eventually(lambda w: abs(f(w) - y) < d, net) = F
            j: eventually(lambda w: abs(f(w) - y) < d and (f(w) in s and implies(f(w) == y, g(y) == z)), net) = by(L.eventually_and, L.conjI(e1, he))
            for w in a:
                if abs(f(w) - y) < d and (f(w) in s and implies(f(w) == y, g(y) == z)):
                    p1: abs(f(w) - y) < d = auto
                    p2: f(w) in s = auto
                    if f(w) == y:
                        gz: g(y) == z = auto
                        fe: g(f(w)) == g(y) = by(f(w) == y)
                        zz: g(f(w)) - z == 0 = by(linarith, gz, fe)
                        za: abs(g(f(w)) - z) == abs(real(0)) = by(zz)
                        zb: abs(real(0)) == 0 = L.real_abs_0
                        ep: 0 < e = auto
                        r1: abs(g(f(w)) - z) < e = by(linarith, za, zb, ep)
                    if ~(f(w) == y):
                        ne: ~(f(w) == y) = auto
                        pos: 0 < abs(f(w) - y) = by(arith, ne)
                        r2: abs(g(f(w)) - z) < e = dh
                    r: abs(g(f(w)) - z) < e = by(taut, r1, r2)
            ev: eventually(lambda w: abs(g(f(w)) - z) < e, net) = L.eventually_mono
    t: tendsto_real(lambda w: g(f(w)), z, net) = L.tendsto_real_def
    fe2: comp_fun(g, f) == (lambda w: g(f(w))) = L.comp_fun_def
    return by(fe2, t)


@theorem(theory="realanalysis")
def reallim_compose_at(f: Fn[a, real], g: Fn[real, real], net: "'a net", y: real, z: real):
    given(hf=tendsto_real(f, y, net), he=eventually(lambda w: implies(f(w) == y, g(y) == z), net),
          hg=tendsto_real(g, z, atreal(y)))
    show(tendsto_real(comp_fun(g, f), z, net))
    for w in a:
        if implies(f(w) == y, g(y) == z):
            mu: f(w) in Set[real].univ = L.member_univ
            both: f(w) in Set[real].univ and implies(f(w) == y, g(y) == z) = L.conjI
    e2: eventually(lambda w: f(w) in Set[real].univ and implies(f(w) == y, g(y) == z), net) = L.eventually_mono
    g2: tendsto_real(g, z, within(atreal(y), Set[real].univ)) = by(L.net_within_univ, hg)
    return by(L.reallim_compose_within, e2, g2, hf)


@theorem(theory="realanalysis")
def reallim_atreal_zero(a: real, f: Fn[real, real], l: real):
    show(tendsto_real(f, l, atreal(a)) == tendsto_real(lambda x: f(a + x), l, atreal(0)))
    if tendsto_real(f, l, atreal(a)):
        H: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal)
        for e in real:
            if 0 < e:
                ex: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) for d in real) = H
                d = choose(ex)
                dp: 0 < d = auto
                dh: all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) = auto
                for x in real:
                    if 0 < abs(x - 0):
                        if abs(x - 0) < d:
                            v: a + x - a == x - 0 = ring
                            p1: 0 < abs(a + x - a) = by(v)
                            p2: abs(a + x - a) < d = by(v)
                            r: abs(f(a + x) - l) < e = dh
                al: all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(a + x) - l) < e)) for x in real) = auto
                cj: 0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(a + x) - l) < e)) for x in real) = L.conjI(dp, al)
                out: any(0 < dd and all(implies(0 < abs(x - 0), implies(abs(x - 0) < dd, abs(f(a + x) - l) < e)) for x in real) for dd in real) = by(witness=d)
        fwd: tendsto_real(lambda x: f(a + x), l, atreal(0)) = L.reallim_atreal
    if tendsto_real(lambda x: f(a + x), l, atreal(0)):
        H2: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(a + x) - l) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal)
        for e in real:
            if 0 < e:
                ex2: any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(a + x) - l) < e)) for x in real) for d in real) = H2
                d = choose(ex2)
                dp2: 0 < d = auto
                dh2: all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(f(a + x) - l) < e)) for x in real) = auto
                for x in real:
                    if 0 < abs(x - a):
                        if abs(x - a) < d:
                            v2: x - a - 0 == x - a = ring
                            q1: 0 < abs(x - a - 0) = by(v2)
                            q2: abs(x - a - 0) < d = by(v2)
                            r0: abs(f(a + (x - a)) - l) < e = dh2
                            w: a + (x - a) == x = ring
                            r2: abs(f(x) - l) < e = by(w, r0)
                al2: all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) = auto
                cj2: 0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - l) < e)) for x in real) = L.conjI(dp2, al2)
                out2: any(0 < dd and all(implies(0 < abs(x - a), implies(abs(x - a) < dd, abs(f(x) - l) < e)) for x in real) for dd in real) = by(witness=d)
        bwd: tendsto_real(f, l, atreal(a)) = L.reallim_atreal
    return L.iffI


@theorem(theory="realanalysis")
def reallim_cong_withinreal(a: real, f: Fn[real, real], g: Fn[real, real], l: real, s: Set[real]):
    given(h=all(implies(~(x == a), f(x) == g(x)) for x in real))
    show(tendsto_real(f, l, within(atreal(a), s)) == tendsto_real(g, l, within(atreal(a), s)))
    one: 0 < real(1) = linarith
    for x in real:
        if 0 < abs(x - a):
            if abs(x - a) < 1:
                ne: ~(x == a) = by(arith)
                fg: f(x) == g(x) = h
                gf: g(x) == f(x) = by(auto, fg)
                both: f(x) == g(x) and g(x) == f(x) = L.conjI(fg, gf)
    al: all(implies(0 < abs(x - a), implies(abs(x - a) < 1, f(x) == g(x) and g(x) == f(x))) for x in real) = auto
    cj: 0 < real(1) and all(implies(0 < abs(x - a), implies(abs(x - a) < 1, f(x) == g(x) and g(x) == f(x))) for x in real) = L.conjI(one, al)
    ex: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, f(x) == g(x) and g(x) == f(x))) for x in real) for d in real) = by(witness=1)
    ev: eventually(lambda x: f(x) == g(x) and g(x) == f(x), atreal(a)) = by(L.eventually_atreal, ex)
    for x in real:
        if f(x) == g(x) and g(x) == f(x):
            u1: f(x) == g(x) = L.conjD1
    ev1: eventually(lambda x: f(x) == g(x), atreal(a)) = L.eventually_mono
    for x in real:
        if f(x) == g(x) and g(x) == f(x):
            u2: g(x) == f(x) = L.conjD2
    ev2: eventually(lambda x: g(x) == f(x), atreal(a)) = L.eventually_mono
    w1: eventually(lambda x: f(x) == g(x), within(atreal(a), s)) = L.eventually_imp_within
    w2: eventually(lambda x: g(x) == f(x), within(atreal(a), s)) = L.eventually_imp_within
    if tendsto_real(f, l, within(atreal(a), s)):
        r1: tendsto_real(g, l, within(atreal(a), s)) = L.reallim_transform_eventually(w1)
    if tendsto_real(g, l, within(atreal(a), s)):
        r2: tendsto_real(f, l, within(atreal(a), s)) = L.reallim_transform_eventually(w2)
    return L.iffI


@theorem(theory="realanalysis")
def reallim_cong_atreal(a: real, f: Fn[real, real], g: Fn[real, real], l: real):
    given(h=all(implies(~(x == a), f(x) == g(x)) for x in real))
    show(tendsto_real(f, l, atreal(a)) == tendsto_real(g, l, atreal(a)))
    q: tendsto_real(f, l, within(atreal(a), Set[real].univ)) == tendsto_real(g, l, within(atreal(a), Set[real].univ)) = L.reallim_cong_withinreal
    return by(L.net_within_univ, q)


NEW += [
    ("reallim_compose_at", {"name": "alternating_sum_step", "ty": "thm", "vars": {"a": "nat ⇒ real", "k": "nat"},
     "prop": "(∀n. abs (a (Suc n)) ≤ abs (a n)) ⟶ (∀n. even n ⟶ 0 ≤ a n) ⟶ (∀n. odd n ⟶ a n ≤ 0) ⟶ (∀m. (even m ⟶ 0 ≤ sum ({m..m + k}) a ∧ sum ({m..m + k}) a ≤ a m) ∧ (odd m ⟶ a m ≤ sum ({m..m + k}) a ∧ sum ({m..m + k}) a ≤ 0))"}),
]


@theorem(theory="realanalysis")
def alternating_sum_step(a: Fn[nat, real], k: nat):
    given(hd=all(abs(a(Suc(n))) <= abs(a(n)) for n in nat), he=all(implies(even(n), 0 <= a(n)) for n in nat),
          ho=all(implies(odd(n), a(n) <= 0) for n in nat))
    show(all(implies(even(m), 0 <= sum(nat_interval(m, m + k), a) and sum(nat_interval(m, m + k), a) <= a(m))
             and implies(odd(m), a(m) <= sum(nat_interval(m, m + k), a) and sum(nat_interval(m, m + k), a) <= 0) for m in nat))
    match k:
        case 0:
            for m in nat:
                e: m + 0 == m = by(arith)
                v: sum(nat_interval(m, m), a) == a(m) = L.sum_sing_natseg
                w: sum(nat_interval(m, m + 0), a) == a(m) = by(e, v)
                if even(m):
                    p: 0 <= a(m) = he
                    u1: 0 <= sum(nat_interval(m, m + 0), a) = by(linarith, p, w)
                    u2: sum(nat_interval(m, m + 0), a) <= a(m) = by(linarith, w)
                    u: 0 <= sum(nat_interval(m, m + 0), a) and sum(nat_interval(m, m + 0), a) <= a(m) = L.conjI(u1, u2)
                if odd(m):
                    q: a(m) <= 0 = ho
                    o1: a(m) <= sum(nat_interval(m, m + 0), a) = by(linarith, w)
                    o2: sum(nat_interval(m, m + 0), a) <= 0 = by(linarith, w, q)
                    o: a(m) <= sum(nat_interval(m, m + 0), a) and sum(nat_interval(m, m + 0), a) <= 0 = L.conjI(o1, o2)
                both: implies(even(m), 0 <= sum(nat_interval(m, m + 0), a) and sum(nat_interval(m, m + 0), a) <= a(m)) and implies(odd(m), a(m) <= sum(nat_interval(m, m + 0), a) and sum(nat_interval(m, m + 0), a) <= 0) = L.conjI(u, o)
            return by(auto)
        case Suc(j):
            ih = alternating_sum_step(a, j)
            for m in nat:
                e: m + 1 + j == m + (j + 1) = by(arith)
                le: m <= m + (j + 1) = linarith
                cl: sum(nat_interval(m, m + (j + 1)), a) == a(m) + sum(nat_interval(m + 1, m + (j + 1)), a) = L.sum_clauses_left(le)
                c2: sum(nat_interval(m, m + (j + 1)), a) == a(m) + sum(nat_interval(m + 1, m + 1 + j), a) = by(e, cl)
                nx: implies(even(m + 1), 0 <= sum(nat_interval(m + 1, m + 1 + j), a) and sum(nat_interval(m + 1, m + 1 + j), a) <= a(m + 1)) and implies(odd(m + 1), a(m + 1) <= sum(nat_interval(m + 1, m + 1 + j), a) and sum(nat_interval(m + 1, m + 1 + j), a) <= 0) = ih
                n1: implies(even(m + 1), 0 <= sum(nat_interval(m + 1, m + 1 + j), a) and sum(nat_interval(m + 1, m + 1 + j), a) <= a(m + 1)) = L.conjD1(nx)
                n2: implies(odd(m + 1), a(m + 1) <= sum(nat_interval(m + 1, m + 1 + j), a) and sum(nat_interval(m + 1, m + 1 + j), a) <= 0) = L.conjD2(nx)
                dk1: abs(a(m + 1)) <= abs(a(m)) = hd
                if even(m):
                    p: 0 <= a(m) = he
                    ex: any(m == 2 * i for i in nat) = by(L.even_exists)
                    i = choose(ex)
                    od1: odd(Suc(2 * i)) = L.odd_double
                    sc: Suc(2 * i) == m + 1 = by(arith, m == 2 * i)
                    od: odd(m + 1) = by(sc, od1)
                    qq: a(m + 1) <= 0 = ho
                    t: a(m + 1) <= sum(nat_interval(m + 1, m + 1 + j), a) and sum(nat_interval(m + 1, m + 1 + j), a) <= 0 = n2
                    t1: a(m + 1) <= sum(nat_interval(m + 1, m + 1 + j), a) = L.conjD1(t)
                    t2: sum(nat_interval(m + 1, m + 1 + j), a) <= 0 = L.conjD2(t)
                    u1: 0 <= sum(nat_interval(m, m + (j + 1)), a) = by(arith, c2, t1, dk1, p, qq)
                    u2: sum(nat_interval(m, m + (j + 1)), a) <= a(m) = by(linarith, c2, t2)
                    u: 0 <= sum(nat_interval(m, m + (j + 1)), a) and sum(nat_interval(m, m + (j + 1)), a) <= a(m) = L.conjI(u1, u2)
                if odd(m):
                    exo: any(m == Suc(2 * i) for i in nat) = by(L.odd_exists)
                    i = choose(exo)
                    ev0: even(2 * (i + 1)) = L.even_double
                    sc2: 2 * (i + 1) == m + 1 = by(arith, m == Suc(2 * i))
                    ev1: even(m + 1) = by(sc2, ev0)
                    q: a(m) <= 0 = ho
                    pp: 0 <= a(m + 1) = he
                    s: 0 <= sum(nat_interval(m + 1, m + 1 + j), a) and sum(nat_interval(m + 1, m + 1 + j), a) <= a(m + 1) = n1
                    s1: 0 <= sum(nat_interval(m + 1, m + 1 + j), a) = L.conjD1(s)
                    s2: sum(nat_interval(m + 1, m + 1 + j), a) <= a(m + 1) = L.conjD2(s)
                    o1: a(m) <= sum(nat_interval(m, m + (j + 1)), a) = by(linarith, c2, s1)
                    o2: sum(nat_interval(m, m + (j + 1)), a) <= 0 = by(arith, c2, s2, dk1, q, pp)
                    o: a(m) <= sum(nat_interval(m, m + (j + 1)), a) and sum(nat_interval(m, m + (j + 1)), a) <= 0 = L.conjI(o1, o2)
                both: implies(even(m), 0 <= sum(nat_interval(m, m + (j + 1)), a) and sum(nat_interval(m, m + (j + 1)), a) <= a(m)) and implies(odd(m), a(m) <= sum(nat_interval(m, m + (j + 1)), a) and sum(nat_interval(m, m + (j + 1)), a) <= 0) = L.conjI(u, o)
            return by(auto)


@theorem(theory="realanalysis")
def alternating_sum_bounds(a: Fn[nat, real]):
    given(hd=all(abs(a(Suc(n))) <= abs(a(n)) for n in nat), he=all(implies(even(n), 0 <= a(n)) for n in nat),
          ho=all(implies(odd(n), a(n) <= 0) for n in nat))
    show(all(all(implies(even(m), 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m))
                 and all(all(implies(odd(m1), a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0) for n1 in nat) for m1 in nat)
                 for n in nat) for m in nat))
    for m1 in nat:
        for n1 in nat:
            if odd(m1):
                q: a(m1) <= 0 = ho
                if m1 <= n1:
                    e: m1 + (n1 - m1) == n1 = by(arith, m1 <= n1)
                    st = L.alternating_sum_step(hd, he, ho, k=n1 - m1, a=a)
                    at: implies(even(m1), 0 <= sum(nat_interval(m1, m1 + (n1 - m1)), a) and sum(nat_interval(m1, m1 + (n1 - m1)), a) <= a(m1)) and implies(odd(m1), a(m1) <= sum(nat_interval(m1, m1 + (n1 - m1)), a) and sum(nat_interval(m1, m1 + (n1 - m1)), a) <= 0) = st
                    at1: implies(odd(m1), a(m1) <= sum(nat_interval(m1, m1 + (n1 - m1)), a) and sum(nat_interval(m1, m1 + (n1 - m1)), a) <= 0) = L.conjD2(at)
                    at2: a(m1) <= sum(nat_interval(m1, m1 + (n1 - m1)), a) and sum(nat_interval(m1, m1 + (n1 - m1)), a) <= 0 = at1
                    r1: a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0 = by(e, at2)
                if ~(m1 <= n1):
                    lt: n1 < m1 = by(arith, ~(m1 <= n1))
                    z: sum(nat_interval(m1, n1), a) == 0 = L.sum_triv_natseg(lt)
                    z1: a(m1) <= sum(nat_interval(m1, n1), a) = by(linarith, z, q)
                    z2: sum(nat_interval(m1, n1), a) <= 0 = by(linarith, z)
                    r2: a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0 = L.conjI(z1, z2)
                r: a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0 = by(taut, r1, r2)
    odds: all(all(implies(odd(m1), a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0) for n1 in nat) for m1 in nat) = auto
    for m in nat:
        for n in nat:
            if even(m):
                p: 0 <= a(m) = he
                if m <= n:
                    e: m + (n - m) == n = by(arith, m <= n)
                    st = L.alternating_sum_step(hd, he, ho, k=n - m, a=a)
                    at: implies(even(m), 0 <= sum(nat_interval(m, m + (n - m)), a) and sum(nat_interval(m, m + (n - m)), a) <= a(m)) and implies(odd(m), a(m) <= sum(nat_interval(m, m + (n - m)), a) and sum(nat_interval(m, m + (n - m)), a) <= 0) = st
                    at1: implies(even(m), 0 <= sum(nat_interval(m, m + (n - m)), a) and sum(nat_interval(m, m + (n - m)), a) <= a(m)) = L.conjD1(at)
                    at2: 0 <= sum(nat_interval(m, m + (n - m)), a) and sum(nat_interval(m, m + (n - m)), a) <= a(m) = at1
                    r1: 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m) = by(e, at2)
                if ~(m <= n):
                    lt: n < m = by(arith, ~(m <= n))
                    z: sum(nat_interval(m, n), a) == 0 = L.sum_triv_natseg(lt)
                    z1: 0 <= sum(nat_interval(m, n), a) = by(linarith, z)
                    z2: sum(nat_interval(m, n), a) <= a(m) = by(linarith, z, p)
                    r2: 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m) = L.conjI(z1, z2)
                r: 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m) = by(taut, r1, r2)
            both: implies(even(m), 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m)) and all(all(implies(odd(m1), a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0) for n1 in nat) for m1 in nat) = L.conjI(r, odds)
    return by(auto)


@theorem(theory="realanalysis")
def alternating_sum_bound(a: Fn[nat, real]):
    given(hd=all(abs(a(Suc(n))) <= abs(a(n)) for n in nat), he=all(implies(even(n), 0 <= a(n)) for n in nat),
          ho=all(implies(odd(n), a(n) <= 0) for n in nat))
    show(all(all(abs(sum(nat_interval(m, n), a)) <= abs(a(m)) for n in nat) for m in nat))
    B: all(all(implies(even(m), 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m))
                 and all(all(implies(odd(m1), a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0) for n1 in nat) for m1 in nat)
                 for n in nat) for m in nat) = L.alternating_sum_bounds
    for m in nat:
        for n in nat:
            b: implies(even(m), 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m)) and all(all(implies(odd(m1), a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0) for n1 in nat) for m1 in nat) = B
            if even(m):
                p: 0 <= a(m) = he
                b1: implies(even(m), 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m)) = L.conjD1(b)
                t: 0 <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= a(m) = b1
                t1: 0 <= sum(nat_interval(m, n), a) = L.conjD1(t)
                t2: sum(nat_interval(m, n), a) <= a(m) = L.conjD2(t)
                r1: abs(sum(nat_interval(m, n), a)) <= abs(a(m)) = by(arith, t1, t2, p)
            if odd(m):
                q: a(m) <= 0 = ho
                b2: all(all(implies(odd(m1), a(m1) <= sum(nat_interval(m1, n1), a) and sum(nat_interval(m1, n1), a) <= 0) for n1 in nat) for m1 in nat) = L.conjD2(b)
                s: a(m) <= sum(nat_interval(m, n), a) and sum(nat_interval(m, n), a) <= 0 = b2
                s1: a(m) <= sum(nat_interval(m, n), a) = L.conjD1(s)
                s2: sum(nat_interval(m, n), a) <= 0 = L.conjD2(s)
                r2: abs(sum(nat_interval(m, n), a)) <= abs(a(m)) = by(arith, s1, s2, q)
            eo: even(m) or odd(m) = L.even_or_odd
            r: abs(sum(nat_interval(m, n), a)) <= abs(a(m)) = by(taut, eo, r1, r2)
    return by(auto)


@theorem(theory="realanalysis")
def real_summable_alternating_series(a: Fn[nat, real], m: nat):
    given(hd=all(abs(a(Suc(n))) <= abs(a(n)) for n in nat), he=all(implies(even(n), 0 <= a(n)) for n in nat),
          ho=all(implies(odd(n), a(n) <= 0) for n in nat), h0=tendsto_real(a, 0, sequentially))
    show(real_summable(from_(m), a))
    B: all(all(abs(sum(nat_interval(p, n), a)) <= abs(a(p)) for n in nat) for p in nat) = L.alternating_sum_bound
    u: all(implies(0 < e, any(all(implies(N <= n, abs(a(n) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, h0)
    for e in real:
        if 0 < e:
            g: any(all(implies(N <= n, abs(a(n) - 0) < e) for n in nat) for N in nat) = u
            N = choose(g)
            for p in nat:
                for n in nat:
                    if greater_eq(p, N):
                        pN: N <= p = auto
                        md: max(m, p) == (p if m <= p else m) = L.max_def
                        if m <= p:
                            v1: (p if m <= p else m) == p = L.if_P
                            x1: N <= max(m, p) = by(arith, md, v1, pN)
                        if ~(m <= p):
                            v2: (p if m <= p else m) == m = L.if_not_P
                            x2: N <= max(m, p) = by(arith, md, v2, pN, ~(m <= p))
                        le1: N <= max(m, p) = by(taut, x1, x2)
                        small: abs(a(max(m, p)) - 0) < e = auto
                        sm2: abs(a(max(m, p))) < e = by(L.real_sub_rzero, small)
                        bd: abs(sum(nat_interval(max(m, p), n), a)) <= abs(a(max(m, p))) = B
                        i: from_(m) & nat_interval(p, n) == nat_interval(max(m, p), n) = L.from_inter_natseg_max
                        r0: abs(sum(nat_interval(max(m, p), n), a)) < e = by(linarith, bd, sm2)
                        r: abs(sum(from_(m) & nat_interval(p, n), a)) < e = by(i, r0)
            w: any(all(all(implies(greater_eq(p, N), abs(sum(from_(m) & nat_interval(p, n), a)) < e) for n in nat) for p in nat) for N in nat) = by(witness=N)
    c: all(implies(0 < e, any(all(all(implies(greater_eq(p, N), abs(sum(from_(m) & nat_interval(p, n), a)) < e) for n in nat) for p in nat) for N in nat)) for e in real) = auto
    ex: any(real_sums(a, l, from_(m)) for l in real) = by(L.real_series_cauchy, c)
    return by(L.real_summable_def, ex)


@theorem(theory="realanalysis")
def real_continuous_transform_withinreal(f: Fn[real, real], g: Fn[real, real], x: real, d: real, s: Set[real]):
    given(dp=0 < d, xs=x in s, eq=all(implies(x1 in s and abs(x1 - x) < d, f(x1) == g(x1)) for x1 in real),
          hf=real_continuous(f, within(atreal(x), s)))
    show(real_continuous(g, within(atreal(x), s)))
    tf: tendsto_real(f, f(x), within(atreal(x), s)) = by(L.real_continuous_within_tendsto, hf)
    u: all(implies(0 < e, any(0 < d1 and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e))) for x1 in real) for d1 in real)) for e in real) = by(L.reallim_withinreal, tf)
    z: abs(x - x) < d = by(linarith, dp)
    fx: f(x) == g(x) = by(auto, eq, xs, z)
    for e in real:
        if 0 < e:
            w: any(0 < d1 and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e))) for x1 in real) for d1 in real) = u
            d1, h1 = choose(w)
            d1p: 0 < d1 = L.conjD1(h1)
            a1: all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e))) for x1 in real) = L.conjD2(h1)
            mp: 0 < min(d, d1) = by(linarith, dp, d1p)
            for x1 in real:
                if x1 in s:
                    if 0 < abs(x1 - x):
                        if abs(x1 - x) < min(d, d1):
                            m1: abs(x1 - x) < d and abs(x1 - x) < d1 = by(L.real_lt_min, auto)
                            c1: abs(x1 - x) < d = L.conjD1(m1)
                            c2: abs(x1 - x) < d1 = L.conjD2(m1)
                            eq1: f(x1) == g(x1) = by(auto, eq, c1)
                            r1: abs(f(x1) - f(x)) < e = by(auto, a1, c2)
                            r2: abs(g(x1) - g(x)) < e = by(auto, r1, eq1, fx)
            al: all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < min(d, d1), abs(g(x1) - g(x)) < e))) for x1 in real) = auto
            cj: 0 < min(d, d1) and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < min(d, d1), abs(g(x1) - g(x)) < e))) for x1 in real) = L.conjI(mp, al)
            out: any(0 < dd and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < dd, abs(g(x1) - g(x)) < e))) for x1 in real) for dd in real) = by(witness=min(d, d1))
    c: all(implies(0 < e, any(0 < dd and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < dd, abs(g(x1) - g(x)) < e))) for x1 in real) for dd in real)) for e in real) = auto
    tg: tendsto_real(g, g(x), within(atreal(x), s)) = by(L.reallim_withinreal, c)
    return by(L.real_continuous_within_tendsto, tg)


@theorem(theory="realanalysis")
def real_continuous_transform_atreal(f: Fn[real, real], g: Fn[real, real], x: real, d: real):
    given(dp=0 < d, eq=all(implies(abs(x1 - x) < d, f(x1) == g(x1)) for x1 in real), hf=real_continuous(f, atreal(x)))
    show(real_continuous(g, atreal(x)))
    u: all(implies(0 < e, any(0 < d1 and all(implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e) for x1 in real) for d1 in real)) for e in real) = by(L.real_continuous_atreal1, hf)
    z: abs(x - x) < d = by(linarith, dp)
    fx: f(x) == g(x) = by(auto, eq, z)
    for e in real:
        if 0 < e:
            w: any(0 < d1 and all(implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e) for x1 in real) for d1 in real) = u
            d1, h1 = choose(w)
            d1p: 0 < d1 = L.conjD1(h1)
            a1: all(implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h1)
            mp: 0 < min(d, d1) = by(linarith, dp, d1p)
            for x1 in real:
                if abs(x1 - x) < min(d, d1):
                    m1: abs(x1 - x) < d and abs(x1 - x) < d1 = by(L.real_lt_min, auto)
                    c1: abs(x1 - x) < d = L.conjD1(m1)
                    c2: abs(x1 - x) < d1 = L.conjD2(m1)
                    eq1: f(x1) == g(x1) = by(auto, eq, c1)
                    r1: abs(f(x1) - f(x)) < e = by(auto, a1, c2)
                    r2: abs(g(x1) - g(x)) < e = by(auto, r1, eq1, fx)
            al: all(implies(abs(x1 - x) < min(d, d1), abs(g(x1) - g(x)) < e) for x1 in real) = auto
            cj: 0 < min(d, d1) and all(implies(abs(x1 - x) < min(d, d1), abs(g(x1) - g(x)) < e) for x1 in real) = L.conjI(mp, al)
            out: any(0 < dd and all(implies(abs(x1 - x) < dd, abs(g(x1) - g(x)) < e) for x1 in real) for dd in real) = by(witness=min(d, d1))
    c: all(implies(0 < e, any(0 < dd and all(implies(abs(x1 - x) < dd, abs(g(x1) - g(x)) < e) for x1 in real) for dd in real)) for e in real) = auto
    return by(L.real_continuous_atreal1, c)


@theorem(theory="realanalysis")
def real_continuous_withinreal_compose(f: Fn[real, real], g: Fn[real, real], x: real, s: Set[real]):
    given(hf=real_continuous(f, within(atreal(x), s)), hg=real_continuous(g, within(atreal(f(x)), image(f, s))))
    show(real_continuous(lambda x1: g(f(x1)), within(atreal(x), s)))
    tf: tendsto_real(f, f(x), within(atreal(x), s)) = by(L.real_continuous_within_tendsto, hf)
    uf: all(implies(0 < e, any(0 < d1 and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e))) for x1 in real) for d1 in real)) for e in real) = by(L.reallim_withinreal, tf)
    tg: tendsto_real(g, g(f(x)), within(atreal(f(x)), image(f, s))) = by(L.real_continuous_within_tendsto, hg)
    ug: all(implies(0 < e, any(0 < d1 and all(implies(y in image(f, s), implies(0 < abs(y - f(x)), implies(abs(y - f(x)) < d1, abs(g(y) - g(f(x))) < e))) for y in real) for d1 in real)) for e in real) = by(L.reallim_withinreal, tg)
    for e in real:
        if 0 < e:
            wg: any(0 < d1 and all(implies(y in image(f, s), implies(0 < abs(y - f(x)), implies(abs(y - f(x)) < d1, abs(g(y) - g(f(x))) < e))) for y in real) for d1 in real) = ug
            d1, h1 = choose(wg)
            d1p: 0 < d1 = L.conjD1(h1)
            a1: all(implies(y in image(f, s), implies(0 < abs(y - f(x)), implies(abs(y - f(x)) < d1, abs(g(y) - g(f(x))) < e))) for y in real) = L.conjD2(h1)
            wf: any(0 < d2 and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d2, abs(f(x1) - f(x)) < d1))) for x1 in real) for d2 in real) = by(auto, uf, d1p)
            d2, h2 = choose(wf)
            d2p: 0 < d2 = L.conjD1(h2)
            a2: all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d2, abs(f(x1) - f(x)) < d1))) for x1 in real) = L.conjD2(h2)
            for x1 in real:
                if x1 in s:
                    if 0 < abs(x1 - x):
                        if abs(x1 - x) < d2:
                            c1: abs(f(x1) - f(x)) < d1 = by(auto, a2)
                            ri: f(x1) == f(x1) and x1 in s = auto
                            ex: any(f(x1) == f(x2) and x2 in s for x2 in real) = by(witness=x1)
                            im: f(x1) in image(f, s) = by(L.in_image, ex)
                            if f(x1) == f(x):
                                ge: g(f(x1)) == g(f(x)) = by(auto, f(x1) == f(x))
                                z: abs(g(f(x1)) - g(f(x))) < e = by(arith, ge, 0 < e)
                            if ~(f(x1) == f(x)):
                                p: 0 < abs(f(x1) - f(x)) = by(arith, ~(f(x1) == f(x)))
                                nz: abs(g(f(x1)) - g(f(x))) < e = by(auto, a1, im, p, c1)
                            r: abs(g(f(x1)) - g(f(x))) < e = by(taut, z, nz)
            al: all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d2, abs(g(f(x1)) - g(f(x))) < e))) for x1 in real) = auto
            cj: 0 < d2 and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < d2, abs(g(f(x1)) - g(f(x))) < e))) for x1 in real) = L.conjI(d2p, al)
            out: any(0 < dd and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < dd, abs(g(f(x1)) - g(f(x))) < e))) for x1 in real) for dd in real) = by(witness=d2)
    c: all(implies(0 < e, any(0 < dd and all(implies(x1 in s, implies(0 < abs(x1 - x), implies(abs(x1 - x) < dd, abs(g(f(x1)) - g(f(x))) < e))) for x1 in real) for dd in real)) for e in real) = auto
    r: tendsto_real(lambda x1: g(f(x1)), g(f(x)), within(atreal(x), s)) = by(L.reallim_withinreal, c)
    return by(L.real_continuous_within_tendsto, r)


@theorem(theory="realanalysis")
def real_continuous_atreal_compose(f: Fn[real, real], g: Fn[real, real], x: real):
    given(hf=real_continuous(f, atreal(x)), hg=real_continuous(g, atreal(f(x))))
    show(real_continuous(lambda x1: g(f(x1)), atreal(x)))
    uf: all(implies(0 < e, any(0 < d1 and all(implies(abs(x1 - x) < d1, abs(f(x1) - f(x)) < e) for x1 in real) for d1 in real)) for e in real) = by(L.real_continuous_atreal1, hf)
    ug: all(implies(0 < e, any(0 < d1 and all(implies(abs(y - f(x)) < d1, abs(g(y) - g(f(x))) < e) for y in real) for d1 in real)) for e in real) = by(L.real_continuous_atreal1, hg)
    for e in real:
        if 0 < e:
            wg: any(0 < d1 and all(implies(abs(y - f(x)) < d1, abs(g(y) - g(f(x))) < e) for y in real) for d1 in real) = ug
            d1, h1 = choose(wg)
            d1p: 0 < d1 = L.conjD1(h1)
            a1: all(implies(abs(y - f(x)) < d1, abs(g(y) - g(f(x))) < e) for y in real) = L.conjD2(h1)
            wf: any(0 < d2 and all(implies(abs(x1 - x) < d2, abs(f(x1) - f(x)) < d1) for x1 in real) for d2 in real) = by(auto, uf, d1p)
            d2, h2 = choose(wf)
            d2p: 0 < d2 = L.conjD1(h2)
            a2: all(implies(abs(x1 - x) < d2, abs(f(x1) - f(x)) < d1) for x1 in real) = L.conjD2(h2)
            for x1 in real:
                if abs(x1 - x) < d2:
                    c1: abs(f(x1) - f(x)) < d1 = by(auto, a2)
                    r: abs(g(f(x1)) - g(f(x))) < e = by(auto, a1, c1)
            al: all(implies(abs(x1 - x) < d2, abs(g(f(x1)) - g(f(x))) < e) for x1 in real) = auto
            cj: 0 < d2 and all(implies(abs(x1 - x) < d2, abs(g(f(x1)) - g(f(x))) < e) for x1 in real) = L.conjI(d2p, al)
            out: any(0 < dd and all(implies(abs(x1 - x) < dd, abs(g(f(x1)) - g(f(x))) < e) for x1 in real) for dd in real) = by(witness=d2)
    c: all(implies(0 < e, any(0 < dd and all(implies(abs(x1 - x) < dd, abs(g(f(x1)) - g(f(x))) < e) for x1 in real) for dd in real)) for e in real) = auto
    return by(L.real_continuous_atreal1, c)


@theorem(theory="realanalysis")
def real_continuous_on_union(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(cs=real_closed(s), ct=real_closed(t), hs=real_continuous_on(f, s), ht=real_continuous_on(f, t))
    show(real_continuous_on(f, s | t))
    us: all(implies(x in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(L.real_continuous_on_def, hs)
    ut: all(implies(x in t, all(implies(0 < e, any(0 < d and all(implies(x1 in t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(L.real_continuous_on_def, ht)
    ds: real_open(diff(Set[real].univ, s)) = by(L.real_closed_def, cs)
    dt: real_open(diff(Set[real].univ, t)) = by(L.real_closed_def, ct)
    ms: all(implies(x in diff(Set[real].univ, s), any(0 < r and all(implies(abs(x1 - x) < r, x1 in diff(Set[real].univ, s)) for x1 in real) for r in real)) for x in real) = by(L.real_open_def, ds)
    mt: all(implies(x in diff(Set[real].univ, t), any(0 < r and all(implies(abs(x1 - x) < r, x1 in diff(Set[real].univ, t)) for x1 in real) for r in real)) for x in real) = by(L.real_open_def, dt)
    for x in real:
        if x in s | t:
            mu: x in s or x in t = by(L.member_union_iff, x in s | t)
            for e in real:
                if 0 < e:
                    for y in real:
                        uni: y in Set[real].univ = L.member_univ
                    if x in s and x in t:
                        xs: x in s = auto
                        xt: x in t = auto
                        a1: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(auto, us, xs)
                        a2: any(0 < d and all(implies(x1 in t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(auto, ut, xt)
                        d1, h1 = choose(a1)
                        d2, h2 = choose(a2)
                        p1: 0 < d1 = L.conjD1(h1)
                        p2: 0 < d2 = L.conjD1(h2)
                        q1: all(implies(x1 in s and abs(x1 - x) < d1, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h1)
                        q2: all(implies(x1 in t and abs(x1 - x) < d2, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h2)
                        mp: 0 < min(d1, d2) = by(linarith, p1, p2)
                        for x1 in real:
                            if x1 in s | t and abs(x1 - x) < min(d1, d2):
                                m: abs(x1 - x) < d1 and abs(x1 - x) < d2 = by(L.real_lt_min, auto)
                                m1: abs(x1 - x) < d1 = L.conjD1(m)
                                m2: abs(x1 - x) < d2 = L.conjD2(m)
                                u1: x1 in s or x1 in t = by(L.member_union_iff, auto)
                                if x1 in s:
                                    r1: abs(f(x1) - f(x)) < e = by(auto, q1, x1 in s, m1)
                                if x1 in t:
                                    r2: abs(f(x1) - f(x)) < e = by(auto, q2, x1 in t, m2)
                                r: abs(f(x1) - f(x)) < e = by(taut, u1, r1, r2)
                        al: all(implies(x1 in s | t and abs(x1 - x) < min(d1, d2), abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        cj: 0 < min(d1, d2) and all(implies(x1 in s | t and abs(x1 - x) < min(d1, d2), abs(f(x1) - f(x)) < e) for x1 in real) = L.conjI(mp, al)
                        both: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=min(d1, d2))
                    if x in s and ~(x in t):
                        xs2: x in s = auto
                        a3: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(auto, us, xs2)
                        uni2: x in Set[real].univ = L.member_univ
                        xo: x in diff(Set[real].univ, t) = by(L.member_diff, uni2, ~(x in t))
                        a4: any(0 < r and all(implies(abs(x1 - x) < r, x1 in diff(Set[real].univ, t)) for x1 in real) for r in real) = by(auto, mt, xo)
                        d3, h3 = choose(a3)
                        d4, h4 = choose(a4)
                        p3: 0 < d3 = L.conjD1(h3)
                        p4: 0 < d4 = L.conjD1(h4)
                        q3: all(implies(x1 in s and abs(x1 - x) < d3, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h3)
                        q4: all(implies(abs(x1 - x) < d4, x1 in diff(Set[real].univ, t)) for x1 in real) = L.conjD2(h4)
                        mp3: 0 < min(d3, d4) = by(linarith, p3, p4)
                        for x1 in real:
                            if x1 in s | t and abs(x1 - x) < min(d3, d4):
                                m3: abs(x1 - x) < d3 and abs(x1 - x) < d4 = by(L.real_lt_min, auto)
                                m31: abs(x1 - x) < d3 = L.conjD1(m3)
                                m32: abs(x1 - x) < d4 = L.conjD2(m3)
                                o: x1 in diff(Set[real].univ, t) = by(auto, q4, m32)
                                od: x1 in Set[real].univ and ~(x1 in t) = by(L.member_diff, o)
                                nt: ~(x1 in t) = L.conjD2(od)
                                u3: x1 in s or x1 in t = by(L.member_union_iff, auto)
                                xs1: x1 in s = by(taut, u3, nt)
                                r3: abs(f(x1) - f(x)) < e = by(auto, q3, xs1, m31)
                        al3: all(implies(x1 in s | t and abs(x1 - x) < min(d3, d4), abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        cj3: 0 < min(d3, d4) and all(implies(x1 in s | t and abs(x1 - x) < min(d3, d4), abs(f(x1) - f(x)) < e) for x1 in real) = L.conjI(mp3, al3)
                        onlys: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=min(d3, d4))
                    if x in t and ~(x in s):
                        xt2: x in t = auto
                        a5: any(0 < d and all(implies(x1 in t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(auto, ut, xt2)
                        uni3: x in Set[real].univ = L.member_univ
                        xo5: x in diff(Set[real].univ, s) = by(L.member_diff, uni3, ~(x in s))
                        a6: any(0 < r and all(implies(abs(x1 - x) < r, x1 in diff(Set[real].univ, s)) for x1 in real) for r in real) = by(auto, ms, xo5)
                        d5, h5 = choose(a5)
                        d6, h6 = choose(a6)
                        p5: 0 < d5 = L.conjD1(h5)
                        p6: 0 < d6 = L.conjD1(h6)
                        q5: all(implies(x1 in t and abs(x1 - x) < d5, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h5)
                        q6: all(implies(abs(x1 - x) < d6, x1 in diff(Set[real].univ, s)) for x1 in real) = L.conjD2(h6)
                        mp5: 0 < min(d5, d6) = by(linarith, p5, p6)
                        for x1 in real:
                            if x1 in s | t and abs(x1 - x) < min(d5, d6):
                                m5: abs(x1 - x) < d5 and abs(x1 - x) < d6 = by(L.real_lt_min, auto)
                                m51: abs(x1 - x) < d5 = L.conjD1(m5)
                                m52: abs(x1 - x) < d6 = L.conjD2(m5)
                                o5: x1 in diff(Set[real].univ, s) = by(auto, q6, m52)
                                od5: x1 in Set[real].univ and ~(x1 in s) = by(L.member_diff, o5)
                                ns: ~(x1 in s) = L.conjD2(od5)
                                u5: x1 in s or x1 in t = by(L.member_union_iff, auto)
                                xt1: x1 in t = by(taut, u5, ns)
                                r5: abs(f(x1) - f(x)) < e = by(auto, q5, xt1, m51)
                        al5: all(implies(x1 in s | t and abs(x1 - x) < min(d5, d6), abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        cj5: 0 < min(d5, d6) and all(implies(x1 in s | t and abs(x1 - x) < min(d5, d6), abs(f(x1) - f(x)) < e) for x1 in real) = L.conjI(mp5, al5)
                        onlyt: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=min(d5, d6))
                    res: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(taut, mu, both, onlys, onlyt)
    c: all(implies(x in s | t, all(implies(0 < e, any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = auto
    return by(L.real_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_continuous_on_union_open(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(os=real_open(s), ot=real_open(t), hs=real_continuous_on(f, s), ht=real_continuous_on(f, t))
    show(real_continuous_on(f, s | t))
    us: all(implies(x in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(L.real_continuous_on_def, hs)
    ut: all(implies(x in t, all(implies(0 < e, any(0 < d and all(implies(x1 in t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(L.real_continuous_on_def, ht)
    ms: all(implies(x in s, any(0 < r and all(implies(abs(x1 - x) < r, x1 in s) for x1 in real) for r in real)) for x in real) = by(L.real_open_def, os)
    mt: all(implies(x in t, any(0 < r and all(implies(abs(x1 - x) < r, x1 in t) for x1 in real) for r in real)) for x in real) = by(L.real_open_def, ot)
    for x in real:
        if x in s | t:
            mu: x in s or x in t = by(L.member_union_iff, x in s | t)
            for e in real:
                if 0 < e:
                    if x in s:
                        a3: any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(auto, us, x in s)
                        a4: any(0 < r and all(implies(abs(x1 - x) < r, x1 in s) for x1 in real) for r in real) = by(auto, ms, x in s)
                        d3, h3 = choose(a3)
                        d4, h4 = choose(a4)
                        p3: 0 < d3 = L.conjD1(h3)
                        p4: 0 < d4 = L.conjD1(h4)
                        q3: all(implies(x1 in s and abs(x1 - x) < d3, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h3)
                        q4: all(implies(abs(x1 - x) < d4, x1 in s) for x1 in real) = L.conjD2(h4)
                        mp3: 0 < min(d3, d4) = by(linarith, p3, p4)
                        for x1 in real:
                            if x1 in s | t and abs(x1 - x) < min(d3, d4):
                                m3: abs(x1 - x) < d3 and abs(x1 - x) < d4 = by(L.real_lt_min, auto)
                                m31: abs(x1 - x) < d3 = L.conjD1(m3)
                                m32: abs(x1 - x) < d4 = L.conjD2(m3)
                                xs1: x1 in s = by(auto, q4, m32)
                                r3: abs(f(x1) - f(x)) < e = by(auto, q3, xs1, m31)
                        al3: all(implies(x1 in s | t and abs(x1 - x) < min(d3, d4), abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        cj3: 0 < min(d3, d4) and all(implies(x1 in s | t and abs(x1 - x) < min(d3, d4), abs(f(x1) - f(x)) < e) for x1 in real) = L.conjI(mp3, al3)
                        onlys: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=min(d3, d4))
                    if x in t:
                        a5: any(0 < d and all(implies(x1 in t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(auto, ut, x in t)
                        a6: any(0 < r and all(implies(abs(x1 - x) < r, x1 in t) for x1 in real) for r in real) = by(auto, mt, x in t)
                        d5, h5 = choose(a5)
                        d6, h6 = choose(a6)
                        p5: 0 < d5 = L.conjD1(h5)
                        p6: 0 < d6 = L.conjD1(h6)
                        q5: all(implies(x1 in t and abs(x1 - x) < d5, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjD2(h5)
                        q6: all(implies(abs(x1 - x) < d6, x1 in t) for x1 in real) = L.conjD2(h6)
                        mp5: 0 < min(d5, d6) = by(linarith, p5, p6)
                        for x1 in real:
                            if x1 in s | t and abs(x1 - x) < min(d5, d6):
                                m5: abs(x1 - x) < d5 and abs(x1 - x) < d6 = by(L.real_lt_min, auto)
                                m51: abs(x1 - x) < d5 = L.conjD1(m5)
                                m52: abs(x1 - x) < d6 = L.conjD2(m5)
                                xt1: x1 in t = by(auto, q6, m52)
                                r5: abs(f(x1) - f(x)) < e = by(auto, q5, xt1, m51)
                        al5: all(implies(x1 in s | t and abs(x1 - x) < min(d5, d6), abs(f(x1) - f(x)) < e) for x1 in real) = auto
                        cj5: 0 < min(d5, d6) and all(implies(x1 in s | t and abs(x1 - x) < min(d5, d6), abs(f(x1) - f(x)) < e) for x1 in real) = L.conjI(mp5, al5)
                        onlyt: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(witness=min(d5, d6))
                    res: any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real) = by(taut, mu, onlys, onlyt)
    c: all(implies(x in s | t, all(implies(0 < e, any(0 < d and all(implies(x1 in s | t and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = auto
    return by(L.real_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_continuous_on_cases(s: Set[real], t: Set[real], f: Fn[real, real], g: Fn[real, real], P: Pred[real]):
    given(cs=real_closed(s), ct=real_closed(t), hs=real_continuous_on(f, s), ht=real_continuous_on(g, t),
          eq=all(implies(x in s and ~P(x) or x in t and P(x), f(x) == g(x)) for x in real))
    show(real_continuous_on(lambda x: f(x) if P(x) else g(x), s | t))
    for x in real:
        if x in s:
            if P(x):
                v1: (f(x) if P(x) else g(x)) == f(x) = L.if_P
                r1: f(x) == (f(x) if P(x) else g(x)) = by(auto, v1)
            if ~P(x):
                v2: (f(x) if P(x) else g(x)) == g(x) = L.if_not_P
                np: x in s and ~P(x) or x in t and P(x) = by(taut, x in s, ~P(x))
                q: f(x) == g(x) = by(auto, eq, np)
                r2: f(x) == (f(x) if P(x) else g(x)) = by(auto, v2, q)
            r: f(x) == (f(x) if P(x) else g(x)) = by(taut, r1, r2)
    es: all(implies(x in s, f(x) == (f(x) if P(x) else g(x))) for x in real) = auto
    for x in real:
        if x in t:
            if P(x):
                v1: (f(x) if P(x) else g(x)) == f(x) = L.if_P
                tp: x in t and P(x) = auto
                pp: x in s and ~P(x) or x in t and P(x) = by(taut, tp)
                q: f(x) == g(x) = by(auto, eq, pp)
                r1: g(x) == (f(x) if P(x) else g(x)) = by(auto, v1, q)
            if ~P(x):
                v2: (f(x) if P(x) else g(x)) == g(x) = L.if_not_P
                r2: g(x) == (f(x) if P(x) else g(x)) = by(auto, v2)
            r: g(x) == (f(x) if P(x) else g(x)) = by(taut, r1, r2)
    et: all(implies(x in t, g(x) == (f(x) if P(x) else g(x))) for x in real) = auto
    ha: real_continuous_on(lambda x: f(x) if P(x) else g(x), s) = by(L.real_continuous_on_eq, es, hs)
    hb: real_continuous_on(lambda x: f(x) if P(x) else g(x), t) = by(L.real_continuous_on_eq, et, ht)
    return by(L.real_continuous_on_union, cs, ct, ha, hb)


@theorem(theory="realanalysis")
def real_continuous_on_cases_open(s: Set[real], t: Set[real], f: Fn[real, real], g: Fn[real, real], P: Pred[real]):
    given(os=real_open(s), ot=real_open(t), hs=real_continuous_on(f, s), ht=real_continuous_on(g, t),
          eq=all(implies(x in s and ~P(x) or x in t and P(x), f(x) == g(x)) for x in real))
    show(real_continuous_on(lambda x: f(x) if P(x) else g(x), s | t))
    for x in real:
        if x in s:
            if P(x):
                v1: (f(x) if P(x) else g(x)) == f(x) = L.if_P
                r1: f(x) == (f(x) if P(x) else g(x)) = by(auto, v1)
            if ~P(x):
                v2: (f(x) if P(x) else g(x)) == g(x) = L.if_not_P
                np: x in s and ~P(x) or x in t and P(x) = by(taut, x in s, ~P(x))
                q: f(x) == g(x) = by(auto, eq, np)
                r2: f(x) == (f(x) if P(x) else g(x)) = by(auto, v2, q)
            r: f(x) == (f(x) if P(x) else g(x)) = by(taut, r1, r2)
    es: all(implies(x in s, f(x) == (f(x) if P(x) else g(x))) for x in real) = auto
    for x in real:
        if x in t:
            if P(x):
                v1: (f(x) if P(x) else g(x)) == f(x) = L.if_P
                tp: x in t and P(x) = auto
                pp: x in s and ~P(x) or x in t and P(x) = by(taut, tp)
                q: f(x) == g(x) = by(auto, eq, pp)
                r1: g(x) == (f(x) if P(x) else g(x)) = by(auto, v1, q)
            if ~P(x):
                v2: (f(x) if P(x) else g(x)) == g(x) = L.if_not_P
                r2: g(x) == (f(x) if P(x) else g(x)) = by(auto, v2)
            r: g(x) == (f(x) if P(x) else g(x)) = by(taut, r1, r2)
    et: all(implies(x in t, g(x) == (f(x) if P(x) else g(x))) for x in real) = auto
    ha: real_continuous_on(lambda x: f(x) if P(x) else g(x), s) = by(L.real_continuous_on_eq, es, hs)
    hb: real_continuous_on(lambda x: f(x) if P(x) else g(x), t) = by(L.real_continuous_on_eq, et, ht)
    return by(L.real_continuous_on_union_open, os, ot, ha, hb)


@theorem(theory="realanalysis")
def real_continuous_sum(s: Set[a], f: Fn[a, b, real], net: "'b net"):
    given(fs=finite(s), h=all(implies(i in s, real_continuous(f(i), net)) for i in a))
    show(real_continuous(lambda x: sum(s, lambda i: f(i, x)), net))
    for i in a:
        if i in s:
            c: real_continuous(f(i), net) = by(auto, h)
            t: tendsto_real(f(i), f(i, netlimit(net)), net) = by(L.real_continuous_def, c)
    ts: all(implies(i in s, tendsto_real(f(i), f(i, netlimit(net)), net)) for i in a) = auto
    r: tendsto_real(lambda x: sum(s, lambda i: f(i, x)), sum(s, lambda i: f(i, netlimit(net))), net) = by(L.reallim_sum, fs, ts)
    return by(L.real_continuous_def, r)


@theorem(theory="realanalysis")
def real_continuous_product(s: Set[a], f: Fn[a, b, real], net: "'b net"):
    given(fs=finite(s), h=all(implies(i in s, real_continuous(f(i), net)) for i in a))
    show(real_continuous(lambda x: product(s, lambda i: f(i, x)), net))
    base_fn: (lambda x: product(Set[a](), lambda i: f(i, x))) == (lambda x: real(1)) = by(L.product_empty)
    zc: real_continuous(lambda x: real(1), net) = L.real_continuous_const
    b0: real_continuous(lambda x: product(Set[a](), lambda i: f(i, x)), net) = by(base_fn, zc)
    for y in a:
        for r in type(s):
            if implies(all(implies(i in r, real_continuous(f(i), net)) for i in a), real_continuous(lambda x: product(r, lambda i: f(i, x)), net)):
                if ~(y in r):
                    if finite(r):
                        if all(implies(i in insert(y, r), real_continuous(f(i), net)) for i in a):
                            for i in a:
                                if i in r:
                                    di: i == y or i in r = by(taut, i in r)
                                    ii: i in insert(y, r) = by(L.member_insert, di)
                                    ci: real_continuous(f(i), net) = by(auto, all(implies(i in insert(y, r), real_continuous(f(i), net)) for i in a), ii)
                            ar: all(implies(i in r, real_continuous(f(i), net)) for i in a) = auto
                            rc: real_continuous(lambda x: product(r, lambda i: f(i, x)), net) = by(auto, ar, implies(all(implies(i in r, real_continuous(f(i), net)) for i in a), real_continuous(lambda x: product(r, lambda i: f(i, x)), net)))
                            yy: y == y or y in r = auto
                            fr: finite(r) = auto
                            yi: y in insert(y, r) = by(L.member_insert, yy)
                            cy: real_continuous(f(y), net) = by(auto, all(implies(i in insert(y, r), real_continuous(f(i), net)) for i in a), yi)
                            m: real_continuous(lambda x: f(y, x) * product(r, lambda i: f(i, x)), net) = by(L.real_continuous_mul, cy, rc)
                            for x in b:
                                st: product(insert(y, r), lambda i: f(i, x)) == (product(r, lambda i: f(i, x)) if y in r else f(y, x) * product(r, lambda i: f(i, x))) = by(L.product_insert, fr)
                                np: (product(r, lambda i: f(i, x)) if y in r else f(y, x) * product(r, lambda i: f(i, x))) == f(y, x) * product(r, lambda i: f(i, x)) = L.if_not_P
                                eq: product(insert(y, r), lambda i: f(i, x)) == f(y, x) * product(r, lambda i: f(i, x)) = by(st, np)
                            al: all(product(insert(y, r), lambda i: f(i, x)) == f(y, x) * product(r, lambda i: f(i, x)) for x in b) = auto
                            fe: (lambda x: product(insert(y, r), lambda i: f(i, x))) == (lambda x: f(y, x) * product(r, lambda i: f(i, x))) = by(L.extension, al)
                            out: real_continuous(lambda x: product(insert(y, r), lambda i: f(i, x)), net) = by(fe, m)
    ih: all(implies(i in s, real_continuous(f(i), net)) for i in a) == all(implies(i in s, real_continuous(f(i), net)) for i in a) = auto
    main: implies(all(implies(i in s, real_continuous(f(i), net)) for i in a), real_continuous(lambda x: product(s, lambda i: f(i, x)), net)) = induct(L.finite_induct_strong, s)
    return by(auto, main, h)


@theorem(theory="realanalysis")
def real_continuous_on_sum(s: Set[a], f: Fn[a, real, real], t: Set[real]):
    given(fs=finite(s), h=all(implies(i in s, real_continuous_on(f(i), t)) for i in a))
    show(real_continuous_on(lambda x: sum(s, lambda i: f(i, x)), t))
    for x in real:
        if x in t:
            for i in a:
                if i in s:
                    c: real_continuous_on(f(i), t) = by(auto, h)
                    ae: all(implies(y in t, real_continuous(f(i), within(atreal(y), t))) for y in real) = by(L.real_continuous_on_eq_continuous_within, c)
                    w: real_continuous(f(i), within(atreal(x), t)) = by(auto, ae)
            ws: all(implies(i in s, real_continuous(f(i), within(atreal(x), t))) for i in a) = auto
            r: real_continuous(lambda y: sum(s, lambda i: f(i, y)), within(atreal(x), t)) = by(L.real_continuous_sum, fs, ws)
    c2: all(implies(x in t, real_continuous(lambda y: sum(s, lambda i: f(i, y)), within(atreal(x), t))) for x in real) = auto
    return by(L.real_continuous_on_eq_continuous_within, c2)


@theorem(theory="realanalysis")
def real_continuous_on_product(s: Set[a], f: Fn[a, real, real], t: Set[real]):
    given(fs=finite(s), h=all(implies(i in s, real_continuous_on(f(i), t)) for i in a))
    show(real_continuous_on(lambda x: product(s, lambda i: f(i, x)), t))
    for x in real:
        if x in t:
            for i in a:
                if i in s:
                    c: real_continuous_on(f(i), t) = by(auto, h)
                    ae: all(implies(y in t, real_continuous(f(i), within(atreal(y), t))) for y in real) = by(L.real_continuous_on_eq_continuous_within, c)
                    w: real_continuous(f(i), within(atreal(x), t)) = by(auto, ae)
            ws: all(implies(i in s, real_continuous(f(i), within(atreal(x), t))) for i in a) = auto
            r: real_continuous(lambda y: product(s, lambda i: f(i, y)), within(atreal(x), t)) = by(L.real_continuous_product, fs, ws)
    c2: all(implies(x in t, real_continuous(lambda y: product(s, lambda i: f(i, y)), within(atreal(x), t))) for x in real) = auto
    return by(L.real_continuous_on_eq_continuous_within, c2)


@theorem(theory="realanalysis")
def real_continuous_on_eq_real_continuous_at(f: Fn[real, real], s: Set[real]):
    given(os=real_open(s))
    show(real_continuous_on(f, s) == all(implies(x in s, real_continuous(f, atreal(x))) for x in real))
    for x in real:
        if x in s:
            a1: real_continuous(f, within(atreal(x), s)) == tendsto_real(f, f(x), within(atreal(x), s)) = L.real_continuous_within_tendsto
            a2: tendsto_real(f, f(x), within(atreal(x), s)) == tendsto_real(f, f(x), atreal(x)) = by(L.reallim_within_real_open, x in s, os)
            a3: real_continuous(f, atreal(x)) == tendsto_real(f, f(x), atreal(x)) = L.real_continuous_atreal
            e: real_continuous(f, within(atreal(x), s)) == real_continuous(f, atreal(x)) = by(auto, a1, a2, a3)
    q: all(implies(x in s, real_continuous(f, within(atreal(x), s)) == real_continuous(f, atreal(x))) for x in real) = auto
    w: real_continuous_on(f, s) == all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = L.real_continuous_on_eq_continuous_within
    if all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real):
        for x in real:
            if x in s:
                p1: real_continuous(f, within(atreal(x), s)) = by(auto, all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real), x in s)
                qx: real_continuous(f, within(atreal(x), s)) == real_continuous(f, atreal(x)) = by(auto, q, x in s)
                p2: real_continuous(f, atreal(x)) = by(auto, p1, qx)
        fw: all(implies(x in s, real_continuous(f, atreal(x))) for x in real) = auto
    if all(implies(x in s, real_continuous(f, atreal(x))) for x in real):
        for x in real:
            if x in s:
                p3: real_continuous(f, atreal(x)) = by(auto, all(implies(x in s, real_continuous(f, atreal(x))) for x in real), x in s)
                qy: real_continuous(f, within(atreal(x), s)) == real_continuous(f, atreal(x)) = by(auto, q, x in s)
                p4: real_continuous(f, within(atreal(x), s)) = by(auto, p3, qy)
        bw: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = auto
    return by(auto, w, fw, bw)


NEW += [
    ("real_uniformly_continuous_imp_real_continuous", {"name": "reallim_inverse_suc", "ty": "thm", "vars": {},
     "prop": "tendsto_real (λn. real_inverse (of_nat n + 1)) 0 sequentially"}),
]


@theorem(theory="realanalysis")
def reallim_inverse_suc():
    show(tendsto_real(lambda n: real_inverse(real(n) + 1), 0, sequentially))
    for e in real:
        if 0 < e:
            ar: any(~(N == 0) and 0 < real_inverse(real(N)) and real_inverse(real(N)) < e for N in nat) = by(L.real_arch_inv, 0 < e)
            N, hN = choose(ar)
            n1: ~(N == 0) and 0 < real_inverse(real(N)) = by(auto, hN)
            lt: real_inverse(real(N)) < e = by(auto, hN)
            nz: ~(N == 0) = by(auto, n1)
            for n in nat:
                if greater_eq(n, N):
                    le: N <= n = auto
                    p: 0 < real(N) = by(arith, nz)
                    q: real(N) <= real(n) + 1 = by(arith, le)
                    i1: real_inverse(real(n) + 1) <= real_inverse(real(N)) = L.real_le_inv2(p, q)
                    pn: 0 < real(n) + 1 = by(arith)
                    i0: 0 < real_inverse(real(n) + 1) = L.real_lt_inv(pn)
                    r: abs(real_inverse(real(n) + 1) - 0) < e = by(arith, i1, i0, lt)
            w: any(all(implies(greater_eq(n, N), abs(real_inverse(real(n) + 1) - 0) < e) for n in nat) for N in nat) = by(witness=N)
    c: all(implies(0 < e, any(all(implies(greater_eq(n, N), abs(real_inverse(real(n) + 1) - 0) < e) for n in nat) for N in nat)) for e in real) = auto
    return by(L.reallim_sequentially, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_imp_real_continuous(f: Fn[real, real], s: Set[real]):
    given(h=real_uniformly_continuous_on(f, s))
    show(real_continuous_on(f, s))
    u: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, h)
    for x in real:
        if x in s:
            for e in real:
                if 0 < e:
                    w: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real) = by(auto, u, 0 < e)
                    d, hd = choose(w)
                    dp: 0 < d = L.conjD1(hd)
                    a1: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) = L.conjD2(hd)
                    for x1 in real:
                        if x1 in s and abs(x1 - x) < d:
                            r: abs(f(x1) - f(x)) < e = by(auto, a1, x in s)
                    al: all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) = auto
                    cj: 0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) = L.conjI(dp, al)
                    out: any(0 < dd and all(implies(x1 in s and abs(x1 - x) < dd, abs(f(x1) - f(x)) < e) for x1 in real) for dd in real) = by(witness=d)
    c: all(implies(x in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = auto
    return by(L.real_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_sequentially(f: Fn[real, real], s: Set[real]):
    show(real_uniformly_continuous_on(f, s) == all(all(implies(all(x(n) in s for n in nat), implies(all(y(n) in s for n in nat), implies(tendsto_real(lambda n: x(n) - y(n), 0, sequentially), tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially)))) for y in Fn[nat, real]) for x in Fn[nat, real]))
    if real_uniformly_continuous_on(f, s):
        huc: real_uniformly_continuous_on(f, s) = auto
        u: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, huc)
        for x in Fn[nat, real]:
            for y in Fn[nat, real]:
                if all(x(n) in s for n in nat):
                    if all(y(n) in s for n in nat):
                        if tendsto_real(lambda n: x(n) - y(n), 0, sequentially):
                            tx: tendsto_real(lambda n: x(n) - y(n), 0, sequentially) = auto
                            v: all(implies(0 < e, any(all(implies(N <= n, abs((x(n) - y(n)) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, tx)
                            for e in real:
                                if 0 < e:
                                    w: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real) = by(auto, u, 0 < e)
                                    d, hd = choose(w)
                                    dp: 0 < d = L.conjD1(hd)
                                    a1: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) = L.conjD2(hd)
                                    w2: any(all(implies(N <= n, abs((x(n) - y(n)) - 0) < d) for n in nat) for N in nat) = by(auto, v, dp)
                                    N = choose(w2)
                                    for n in nat:
                                        if greater_eq(n, N):
                                            le: N <= n = auto
                                            sm: abs((x(n) - y(n)) - 0) < d = auto
                                            sm2: abs(x(n) - y(n)) < d = by(L.real_sub_rzero, sm)
                                            xs: x(n) in s = auto
                                            ys: y(n) in s = auto
                                            r0: abs(f(x(n)) - f(y(n))) < e = by(auto, a1, ys, xs, sm2)
                                            r: abs((f(x(n)) - f(y(n))) - 0) < e = by(L.real_sub_rzero, r0)
                                    wit: any(all(implies(greater_eq(n, N), abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat) = by(witness=N)
                            c: all(implies(0 < e, any(all(implies(greater_eq(n, N), abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat)) for e in real) = auto
                            out: tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially) = by(L.reallim_sequentially, c)
        fw: all(all(implies(all(x(n) in s for n in nat), implies(all(y(n) in s for n in nat), implies(tendsto_real(lambda n: x(n) - y(n), 0, sequentially), tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially)))) for y in Fn[nat, real]) for x in Fn[nat, real]) = auto
    if all(all(implies(all(x(n) in s for n in nat), implies(all(y(n) in s for n in nat), implies(tendsto_real(lambda n: x(n) - y(n), 0, sequentially), tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially)))) for y in Fn[nat, real]) for x in Fn[nat, real]):
        if ~real_uniformly_continuous_on(f, s):
            nh: ~real_uniformly_continuous_on(f, s) = auto
            nu: ~all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, nh)
            ex: any(~implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.not_all, nu)
            e, he = choose(ex)
            ni: 0 < e and ~any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real) = by(L.not_imp, he)
            ep: 0 < e = L.conjD1(ni)
            ne: ~any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real) for d in real) = L.conjD2(ni)
            na: all(~(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs(f(x1) - f(x)) < e))) for x in real for x1 in real)) for d in real) = by(L.not_exists, ne)
            for n in nat:
                pn: 0 < real(n) + 1 = by(arith)
                ip: 0 < real_inverse(real(n) + 1) = L.real_lt_inv(pn)
                nr: ~(0 < real_inverse(real(n) + 1) and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < real_inverse(real(n) + 1), abs(f(x1) - f(x)) < e))) for x in real for x1 in real)) = by(auto, na)
                nb: ~all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < real_inverse(real(n) + 1), abs(f(x1) - f(x)) < e))) for x in real for x1 in real) = by(taut, nr, ip)
                w1: any(~all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < real_inverse(real(n) + 1), abs(f(x1) - f(x)) < e))) for x1 in real) for x in real) = by(L.not_all, nb)
                u1, hu = choose(w1)
                w2: any(~implies(u1 in s, implies(x1 in s, implies(abs(x1 - u1) < real_inverse(real(n) + 1), abs(f(x1) - f(u1)) < e))) for x1 in real) = by(L.not_all, hu)
                v1, hv = choose(w2)
                z1: u1 in s and ~implies(v1 in s, implies(abs(v1 - u1) < real_inverse(real(n) + 1), abs(f(v1) - f(u1)) < e)) = by(L.not_imp, hv)
                z1a: u1 in s = L.conjD1(z1)
                z1b: ~implies(v1 in s, implies(abs(v1 - u1) < real_inverse(real(n) + 1), abs(f(v1) - f(u1)) < e)) = L.conjD2(z1)
                z2: v1 in s and ~implies(abs(v1 - u1) < real_inverse(real(n) + 1), abs(f(v1) - f(u1)) < e) = by(L.not_imp, z1b)
                z2a: v1 in s = L.conjD1(z2)
                z2b: ~implies(abs(v1 - u1) < real_inverse(real(n) + 1), abs(f(v1) - f(u1)) < e) = L.conjD2(z2)
                z3: abs(v1 - u1) < real_inverse(real(n) + 1) and ~(abs(f(v1) - f(u1)) < e) = by(L.not_imp, z2b)
                z4: u1 in s and v1 in s and abs(v1 - u1) < real_inverse(real(n) + 1) and ~(abs(f(v1) - f(u1)) < e) = by(taut, z1a, z2a, z3)
                in1: any(u1 in s and v in s and abs(v - u1) < real_inverse(real(n) + 1) and ~(abs(f(v) - f(u1)) < e) for v in real) = by(witness=v1)
                one: any(u in s and v in s and abs(v - u) < real_inverse(real(n) + 1) and ~(abs(f(v) - f(u)) < e) for u in real for v in real) = by(witness=u1)
            pairs: all(any(u in s and v in s and abs(v - u) < real_inverse(real(n) + 1) and ~(abs(f(v) - f(u)) < e) for u in real for v in real) for n in nat) = auto
            xs: any(all(any(x(n) in s and v in s and abs(v - x(n)) < real_inverse(real(n) + 1) and ~(abs(f(v) - f(x(n))) < e) for v in real) for n in nat) for x in Fn[nat, real]) = by(L.skolem_thm, pairs)
            x, hx = choose(xs)
            ys: any(all(x(n) in s and y(n) in s and abs(y(n) - x(n)) < real_inverse(real(n) + 1) and ~(abs(f(y(n)) - f(x(n))) < e) for n in nat) for y in Fn[nat, real]) = by(L.skolem_thm, hx)
            y, hy = choose(ys)
            props: all(x(n) in s and y(n) in s and abs(y(n) - x(n)) < real_inverse(real(n) + 1) and ~(abs(f(y(n)) - f(x(n))) < e) for n in nat) = by(auto, hy)
            for n in nat:
                p: x(n) in s and y(n) in s and abs(y(n) - x(n)) < real_inverse(real(n) + 1) and ~(abs(f(y(n)) - f(x(n))) < e) = by(auto, props)
                p1: x(n) in s = by(auto, p)
                p2: y(n) in s = by(auto, p)
                p3: abs(y(n) - x(n)) < real_inverse(real(n) + 1) = by(auto, p)
                p4: abs(y(n) - x(n)) == abs(x(n) - y(n)) = by(arith)
                p5: abs(x(n) - y(n)) <= real_inverse(real(n) + 1) = by(arith, p3, p4)
            xin: all(x(n) in s for n in nat) = auto
            yin: all(y(n) in s for n in nat) = auto
            bnd: all(abs(x(n) - y(n)) <= real_inverse(real(n) + 1) for n in nat) = auto
            ev: eventually(lambda n: abs(x(n) - y(n)) <= real_inverse(real(n) + 1), sequentially) = by(L.always_eventually, bnd)
            sz: tendsto_real(lambda n: real_inverse(real(n) + 1), 0, sequentially) = L.reallim_inverse_suc
            z: tendsto_real(lambda n: x(n) - y(n), 0, sequentially) = by(L.reallim_null_comparison, ev, sz)
            fz: tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially) = by(auto, all(all(implies(all(x(n) in s for n in nat), implies(all(y(n) in s for n in nat), implies(tendsto_real(lambda n: x(n) - y(n), 0, sequentially), tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially)))) for y in Fn[nat, real]) for x in Fn[nat, real]), xin, yin, z)
            v2: all(implies(0 < e, any(all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, fz)
            w3: any(all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat) = by(auto, v2, ep)
            N = choose(w3)
            r1: abs((f(x(N)) - f(y(N))) - 0) < e = auto
            r2: abs(f(x(N)) - f(y(N))) < e = by(L.real_sub_rzero, r1)
            r3: abs(f(y(N)) - f(x(N))) == abs(f(x(N)) - f(y(N))) = by(arith)
            r4: abs(f(y(N)) - f(x(N))) < e = by(arith, r2, r3)
            pN: x(N) in s and y(N) in s and abs(y(N) - x(N)) < real_inverse(real(N) + 1) and ~(abs(f(y(N)) - f(x(N))) < e) = by(auto, props)
            r5: ~(abs(f(y(N)) - f(x(N))) < e) = by(auto, pN)
            no: false = by(taut, r4, r5)
        bw: real_uniformly_continuous_on(f, s) = auto
    return by(auto, fw, bw)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_subset(f: Fn[real, real], s: Set[real], t: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s), ts=t <= s)
    show(real_uniformly_continuous_on(f, t))
    uf: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, hf)
    for x in real:
        if x in t:
            xs: x in s = L.subsetE
    sub: all(implies(x in t, x in s) for x in real) = auto
    for e in real:
        if 0 < e:
            wf: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real) = by(auto, uf, 0 < e)
            d, hf = choose(wf)
            pf: 0 < d = L.conjD1(hf)
            af: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) = L.conjD2(hf)
            for x in real:
                for x1 in real:
                    if x in t:
                        if x1 in t:
                            if abs(x1 - x) < d:
                                m: x in s = by(auto, sub)
                                m1: x1 in s = by(auto, sub)
                                r: abs(f(x1) - f(x)) < e = by(auto, af, m, m1)
            al: all(implies(x in t, implies(x1 in t, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) = auto
            cj: 0 < d and all(implies(x in t, implies(x1 in t, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) = L.conjI(pf, al)
            out: any(0 < d and all(implies(x in t, implies(x1 in t, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real) = by(witness=d)
    c: all(implies(0 < e, any(0 < d and all(implies(x in t, implies(x1 in t, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = auto
    return by(L.real_uniformly_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_const(c: real, s: Set[real]):
    
    show(real_uniformly_continuous_on(lambda x: c, s))
    for e in real:
        if 0 < e:
            one: 0 < 1 = by(arith)
            z: abs((c) - (c)) < e = by(arith, 0 < e)
            al: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < 1, abs((c) - (c)) < e))) for x in real for x1 in real) = by(auto, z)
            cj: 0 < 1 and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < 1, abs((c) - (c)) < e))) for x in real for x1 in real) = L.conjI(one, al)
            out: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((c) - (c)) < e))) for x in real for x1 in real) for d in real) = by(witness=real(1))
    c: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((c) - (c)) < e))) for x in real for x1 in real) for d in real)) for e in real) = auto
    return by(L.real_uniformly_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_id(s: Set[real]):
    
    show(real_uniformly_continuous_on(lambda x: x, s))
    for e in real:
        if 0 < e:
            al: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < e, abs((x1) - (x)) < e))) for x in real for x1 in real) = auto
            cj: 0 < e and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < e, abs((x1) - (x)) < e))) for x in real for x1 in real) = L.conjI(0 < e, al)
            out: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((x1) - (x)) < e))) for x in real for x1 in real) for d in real) = by(witness=e)
    c: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((x1) - (x)) < e))) for x in real for x1 in real) for d in real)) for e in real) = auto
    return by(L.real_uniformly_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_compose(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s), hg=real_uniformly_continuous_on(g, image(f, s)))
    show(real_uniformly_continuous_on(comp_fun(g, f), s))
    uf: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, hf)
    ug: all(implies(0 < e, any(0 < d and all(implies(x in image(f, s), implies(x1 in image(f, s), implies(abs(x1 - x) < d, abs((g(x1)) - (g(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, hg)
    for x in real:
        if x in s:
            ri: f(x) == f(x) and x in s = auto
            ex: any(f(x) == f(x2) and x2 in s for x2 in real) = by(witness=x)
            m: f(x) in image(f, s) = by(L.in_image, ex)
    im: all(implies(x in s, f(x) in image(f, s)) for x in real) = auto
    for e in real:
        if 0 < e:
            wg: any(0 < d and all(implies(x in image(f, s), implies(x1 in image(f, s), implies(abs(x1 - x) < d, abs((g(x1)) - (g(x))) < e))) for x in real for x1 in real) for d in real) = by(auto, ug, 0 < e)
            d1, hg = choose(wg)
            pg: 0 < d1 = L.conjD1(hg)
            ag: all(implies(x in image(f, s), implies(x1 in image(f, s), implies(abs(x1 - x) < d1, abs((g(x1)) - (g(x))) < e))) for x in real for x1 in real) = L.conjD2(hg)
            wf: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < d1))) for x in real for x1 in real) for d in real) = by(auto, uf, 0 < d1)
            d, hf = choose(wf)
            pf: 0 < d = L.conjD1(hf)
            af: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < d1))) for x in real for x1 in real) = L.conjD2(hf)
            for x in real:
                for x1 in real:
                    if x in s:
                        if x1 in s:
                            if abs(x1 - x) < d:
                                c1: abs(f(x1) - f(x)) < d1 = by(auto, af)
                                m1: f(x) in image(f, s) = by(auto, im)
                                m2: f(x1) in image(f, s) = by(auto, im)
                                r: abs(g(f(x1)) - g(f(x))) < e = by(auto, ag, m1, m2, c1)
            al: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((g(f(x1))) - (g(f(x)))) < e))) for x in real for x1 in real) = auto
            cj: 0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((g(f(x1))) - (g(f(x)))) < e))) for x in real for x1 in real) = L.conjI(pf, al)
            out: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((g(f(x1))) - (g(f(x)))) < e))) for x in real for x1 in real) for d in real) = by(witness=d)
    c: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((g(f(x1))) - (g(f(x)))) < e))) for x in real for x1 in real) for d in real)) for e in real) = auto
    r0: real_uniformly_continuous_on(lambda x: g(f(x)), s) = by(L.real_uniformly_continuous_on_def, c)
    for x in real:
        e1: comp_fun(g, f)(x) == g(f(x)) = by(L.comp_fun_def)
    al: all(comp_fun(g, f)(x) == g(f(x)) for x in real) = auto
    fe: comp_fun(g, f) == (lambda x: g(f(x))) = by(L.extension, al)
    return by(fe, r0)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_lmul(c: real, f: Fn[real, real], s: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s))
    show(real_uniformly_continuous_on(lambda x: c * f(x), s))
    uf: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, hf)
    for e in real:
        if 0 < e:
            cp: 0 < abs(c) + 1 = by(arith)
            ip: 0 < real_inverse(abs(c) + 1) = L.real_lt_inv(cp)
            ep: 0 < e * real_inverse(abs(c) + 1) = L.real_lt_mul(0 < e, ip)
            wf: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e * real_inverse(abs(c) + 1)))) for x in real for x1 in real) for d in real) = by(auto, uf, ep)
            d, hf = choose(wf)
            pf: 0 < d = L.conjD1(hf)
            af: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e * real_inverse(abs(c) + 1)))) for x in real for x1 in real) = L.conjD2(hf)
            for x in real:
                for x1 in real:
                    if x in s:
                        if x1 in s:
                            if abs(x1 - x) < d:
                                sm: abs(f(x1) - f(x)) < e * real_inverse(abs(c) + 1) = by(auto, af)
                                ab: abs(c * (f(x1) - f(x))) == abs(c) * abs(f(x1) - f(x)) = L.real_abs_mul
                                z: 0 <= abs(f(x1) - f(x)) = by(arith)
                                cz: 0 <= abs(c) = by(arith)
                                sl: abs(f(x1) - f(x)) <= e * real_inverse(abs(c) + 1) = by(arith, sm)
                                m1: abs(c) * abs(f(x1) - f(x)) <= abs(c) * (e * real_inverse(abs(c) + 1)) = L.real_le_lmul(cz, sl)
                                nz: ~(abs(c) + 1 == 0) = by(arith, cp)
                                inv: real_inverse(abs(c) + 1) * (abs(c) + 1) == 1 = L.real_mul_linv(nz)
                                k1: abs(c) * real_inverse(abs(c) + 1) == 1 - real_inverse(abs(c) + 1) = by(arith, inv)
                                k2: abs(c) * (e * real_inverse(abs(c) + 1)) == e * (abs(c) * real_inverse(abs(c) + 1)) = by(arith)
                                k3: e * (abs(c) * real_inverse(abs(c) + 1)) == e * (1 - real_inverse(abs(c) + 1)) = by(k1)
                                k4: e * (1 - real_inverse(abs(c) + 1)) == e - e * real_inverse(abs(c) + 1) = by(arith)
                                m3: abs(c) * (e * real_inverse(abs(c) + 1)) == e - e * real_inverse(abs(c) + 1) = by(arith, k2, k3, k4)
                                df: (c * f(x1)) - (c * f(x)) == c * (f(x1) - f(x)) = by(arith)
                                r: abs((c * f(x1)) - (c * f(x))) < e = by(arith, df, ab, m1, m3, ep)
            al: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((c * f(x1)) - (c * f(x))) < e))) for x in real for x1 in real) = auto
            cj: 0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((c * f(x1)) - (c * f(x))) < e))) for x in real for x1 in real) = L.conjI(pf, al)
            out: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((c * f(x1)) - (c * f(x))) < e))) for x in real for x1 in real) for d in real) = by(witness=d)
    c: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((c * f(x1)) - (c * f(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = auto
    return by(L.real_uniformly_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_rmul(c: real, f: Fn[real, real], s: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s))
    show(real_uniformly_continuous_on(lambda x: f(x) * c, s))
    l: real_uniformly_continuous_on(lambda x: c * f(x), s) = by(L.real_uniformly_continuous_on_lmul, hf)
    for x in real:
        e1: f(x) * c == c * f(x) = L.real_mult_comm
    al: all(f(x) * c == c * f(x) for x in real) = auto
    fe: (lambda x: f(x) * c) == (lambda x: c * f(x)) = by(L.extension, al)
    return by(fe, l)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_neg(f: Fn[real, real], s: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s))
    show(real_uniformly_continuous_on(lambda x: -f(x), s))
    l: real_uniformly_continuous_on(lambda x: real(-1) * f(x), s) = by(L.real_uniformly_continuous_on_lmul, hf)
    for x in real:
        e1: -f(x) == real(-1) * f(x) = by(arith)
    al: all(-f(x) == real(-1) * f(x) for x in real) = auto
    fe: (lambda x: -f(x)) == (lambda x: real(-1) * f(x)) = by(L.extension, al)
    return by(fe, l)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_add(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s), hg=real_uniformly_continuous_on(g, s))
    show(real_uniformly_continuous_on(lambda x: f(x) + g(x), s))
    uf: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, hf)
    ug: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((g(x1)) - (g(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = by(L.real_uniformly_continuous_on_def, hg)
    for e in real:
        if 0 < e:
            ep: 0 < e / 2 = by(arith, 0 < e)
            wf: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1)) - (f(x))) < e / 2))) for x in real for x1 in real) for d in real) = by(auto, uf, ep)
            d1, hf = choose(wf)
            pf: 0 < d1 = L.conjD1(hf)
            af: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d1, abs((f(x1)) - (f(x))) < e / 2))) for x in real for x1 in real) = L.conjD2(hf)
            wg: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((g(x1)) - (g(x))) < e / 2))) for x in real for x1 in real) for d in real) = by(auto, ug, ep)
            d2, hg = choose(wg)
            pg: 0 < d2 = L.conjD1(hg)
            ag: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d2, abs((g(x1)) - (g(x))) < e / 2))) for x in real for x1 in real) = L.conjD2(hg)
            mp: 0 < min(d1, d2) = by(linarith, pf, pg)
            for x in real:
                for x1 in real:
                    if x in s:
                        if x1 in s:
                            if abs(x1 - x) < min(d1, d2):
                                m: abs(x1 - x) < d1 and abs(x1 - x) < d2 = by(L.real_lt_min, auto)
                                m1: abs(x1 - x) < d1 = L.conjD1(m)
                                m2: abs(x1 - x) < d2 = L.conjD2(m)
                                r1: abs(f(x1) - f(x)) < e / 2 = by(auto, af, m1)
                                r2: abs(g(x1) - g(x)) < e / 2 = by(auto, ag, m2)
                                r: abs((f(x1) + g(x1)) - (f(x) + g(x))) < e = by(arith, r1, r2)
            al: all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < min(d1, d2), abs((f(x1) + g(x1)) - (f(x) + g(x))) < e))) for x in real for x1 in real) = auto
            cj: 0 < min(d1, d2) and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < min(d1, d2), abs((f(x1) + g(x1)) - (f(x) + g(x))) < e))) for x in real for x1 in real) = L.conjI(mp, al)
            out: any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1) + g(x1)) - (f(x) + g(x))) < e))) for x in real for x1 in real) for d in real) = by(witness=min(d1, d2))
    c: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(x1 in s, implies(abs(x1 - x) < d, abs((f(x1) + g(x1)) - (f(x) + g(x))) < e))) for x in real for x1 in real) for d in real)) for e in real) = auto
    return by(L.real_uniformly_continuous_on_def, c)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_sub(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_uniformly_continuous_on(f, s), hg=real_uniformly_continuous_on(g, s))
    show(real_uniformly_continuous_on(lambda x: f(x) - g(x), s))
    ng: real_uniformly_continuous_on(lambda x: -g(x), s) = by(L.real_uniformly_continuous_on_neg, hg)
    ad: real_uniformly_continuous_on(lambda x: f(x) + -g(x), s) = by(L.real_uniformly_continuous_on_add, hf, ng)
    for x in real:
        e1: f(x) - g(x) == f(x) + -g(x) = by(arith)
    al: all(f(x) - g(x) == f(x) + -g(x) for x in real) = auto
    fe: (lambda x: f(x) - g(x)) == (lambda x: f(x) + -g(x)) = by(L.extension, al)
    return by(fe, ad)


@theorem(theory="realanalysis")
def real_uniformly_continuous_on_sum(s: Set[a], f: Fn[a, real, real], t: Set[real]):
    given(fs=finite(s), h=all(implies(i in s, real_uniformly_continuous_on(f(i), t)) for i in a))
    show(real_uniformly_continuous_on(lambda x: sum(s, lambda i: f(i, x)), t))
    base_fn: (lambda x: sum(Set[a](), lambda i: f(i, x))) == (lambda x: real(0)) = by(L.sum_empty)
    zc: real_uniformly_continuous_on(lambda x: real(0), t) = L.real_uniformly_continuous_on_const
    b0: real_uniformly_continuous_on(lambda x: sum(Set[a](), lambda i: f(i, x)), t) = by(base_fn, zc)
    for y in a:
        for r in type(s):
            if implies(all(implies(i in r, real_uniformly_continuous_on(f(i), t)) for i in a), real_uniformly_continuous_on(lambda x: sum(r, lambda i: f(i, x)), t)):
                if ~(y in r):
                    if finite(r):
                        if all(implies(i in insert(y, r), real_uniformly_continuous_on(f(i), t)) for i in a):
                            for i in a:
                                if i in r:
                                    di: i == y or i in r = by(taut, i in r)
                                    ii: i in insert(y, r) = by(L.member_insert, di)
                                    ci: real_uniformly_continuous_on(f(i), t) = by(auto, all(implies(i in insert(y, r), real_uniformly_continuous_on(f(i), t)) for i in a), ii)
                            ar: all(implies(i in r, real_uniformly_continuous_on(f(i), t)) for i in a) = auto
                            rc: real_uniformly_continuous_on(lambda x: sum(r, lambda i: f(i, x)), t) = by(auto, ar, implies(all(implies(i in r, real_uniformly_continuous_on(f(i), t)) for i in a), real_uniformly_continuous_on(lambda x: sum(r, lambda i: f(i, x)), t)))
                            yy: y == y or y in r = auto
                            fr: finite(r) = auto
                            yi: y in insert(y, r) = by(L.member_insert, yy)
                            cy: real_uniformly_continuous_on(f(y), t) = by(auto, all(implies(i in insert(y, r), real_uniformly_continuous_on(f(i), t)) for i in a), yi)
                            m: real_uniformly_continuous_on(lambda x: f(y, x) + sum(r, lambda i: f(i, x)), t) = by(L.real_uniformly_continuous_on_add, cy, rc)
                            for x in real:
                                st: sum(insert(y, r), lambda i: f(i, x)) == (sum(r, lambda i: f(i, x)) if y in r else f(y, x) + sum(r, lambda i: f(i, x))) = by(L.sum_insert, fr)
                                np: (sum(r, lambda i: f(i, x)) if y in r else f(y, x) + sum(r, lambda i: f(i, x))) == f(y, x) + sum(r, lambda i: f(i, x)) = L.if_not_P
                                eq: sum(insert(y, r), lambda i: f(i, x)) == f(y, x) + sum(r, lambda i: f(i, x)) = by(st, np)
                            al: all(sum(insert(y, r), lambda i: f(i, x)) == f(y, x) + sum(r, lambda i: f(i, x)) for x in real) = auto
                            fe: (lambda x: sum(insert(y, r), lambda i: f(i, x))) == (lambda x: f(y, x) + sum(r, lambda i: f(i, x))) = by(L.extension, al)
                            out: real_uniformly_continuous_on(lambda x: sum(insert(y, r), lambda i: f(i, x)), t) = by(fe, m)
    main: implies(all(implies(i in s, real_uniformly_continuous_on(f(i), t)) for i in a), real_uniformly_continuous_on(lambda x: sum(s, lambda i: f(i, x)), t)) = induct(L.finite_induct_strong, s)
    return by(auto, main, h)


NEW += [
    ("reallim_inverse_suc", {"name": "seq_strict_mono_ge", "ty": "thm", "vars": {"r": "nat ⇒ nat", "n": "nat"},
     "prop": "(∀i. ∀j. i < j ⟶ r i < r j) ⟶ n ≤ r n"}),
    ("seq_strict_mono_ge", {"name": "reallim_subsequence_mono", "ty": "thm", "vars": {"x": "nat ⇒ real", "r": "nat ⇒ nat", "l": "real"},
     "prop": "tendsto_real x l sequentially ⟶ (∀m. ∀n. m < n ⟶ r m < r n) ⟶ tendsto_real (λn. x (r n)) l sequentially"}),
    ("reallim_subsequence_mono", {"name": "real_compact_subsequence", "ty": "thm", "vars": {"s": "real set", "x": "nat ⇒ real"},
     "prop": "real_compact s ⟶ (∀n. x n ∈ s) ⟶ (∃l. l ∈ s ∧ (∃r. (∀m. ∀n. m < n ⟶ r m < r n) ∧ tendsto_real (λn. x (r n)) l sequentially))"}),
    ("real_compact_subsequence", {"name": "real_continuous_on_seqlim", "ty": "thm", "vars": {"f": "real ⇒ real", "s": "real set", "x": "nat ⇒ real", "l": "real"},
     "prop": "real_continuous_on f s ⟶ (∀n. x n ∈ s) ⟶ l ∈ s ⟶ tendsto_real x l sequentially ⟶ tendsto_real (λn. f (x n)) (f l) sequentially"}),
]


@theorem(theory="realanalysis")
def seq_strict_mono_ge(r: Fn[nat, nat], n: nat):
    given(h=all(implies(i < j, r(i) < r(j)) for i in nat for j in nat))
    show(n <= r(n))
    match n:
        case 0:
            z: 0 <= r(0) = by(arith)
        case Suc(k):
            ih: k <= r(k) = seq_strict_mono_ge(r, k)
            lt: k < Suc(k) = by(arith)
            s1: r(k) < r(Suc(k)) = by(auto, h, lt)
            z1: Suc(k) <= r(Suc(k)) = by(arith, ih, s1)


@theorem(theory="realanalysis")
def reallim_subsequence_mono(x: Fn[nat, real], r: Fn[nat, nat], l: real):
    given(h=tendsto_real(x, l, sequentially), m=all(implies(p < n, r(p) < r(n)) for p in nat for n in nat))
    show(tendsto_real(lambda n: x(r(n)), l, sequentially))
    for n in nat:
        g1: n <= r(n) = by(L.seq_strict_mono_ge, m)
    ge: all(n <= r(n) for n in nat) = auto
    u: all(implies(0 < e, any(all(implies(N <= n, abs(x(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, h)
    for e in real:
        if 0 < e:
            w: any(all(implies(N <= n, abs(x(n) - l) < e) for n in nat) for N in nat) = by(auto, u, 0 < e)
            N, hN = choose(w)
            for n in nat:
                if greater_eq(n, N):
                    a1: N <= n = auto
                    a2: n <= r(n) = by(auto, ge)
                    a3: N <= r(n) = by(arith, a1, a2)
                    q: abs(x(r(n)) - l) < e = by(auto, hN, a3)
            wit: any(all(implies(greater_eq(n, N), abs(x(r(n)) - l) < e) for n in nat) for N in nat) = by(witness=N)
    c: all(implies(0 < e, any(all(implies(greater_eq(n, N), abs(x(r(n)) - l) < e) for n in nat) for N in nat)) for e in real) = auto
    return by(L.reallim_sequentially, c)


@theorem(theory="realanalysis")
def real_compact_subsequence(s: Set[real], x: Fn[nat, real]):
    given(hc=real_compact(s), xs=all(x(n) in s for n in nat))
    show(any(l in s and any(all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and tendsto_real(lambda n: x(r(n)), l, sequentially) for r in Fn[nat, nat]) for l in real))
    cp: real_bounded(s) and real_closed(s) = by(L.real_compact_def, hc)
    bd: real_bounded(s) = L.conjD1(cp)
    cl: real_closed(s) = L.conjD2(cp)
    bb: any(all(implies(y in s, abs(y) <= B) for y in real) for B in real) = by(L.real_bounded_def, bd)
    B, hB = choose(bb)
    ms: any(all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and (all(implies(m < n, x(r(m)) <= x(r(n))) for m in nat for n in nat) or all(implies(m < n, x(r(n)) <= x(r(m))) for m in nat for n in nat)) for r in Fn[nat, nat]) = L.monotone_subsequence
    r, hr = choose(ms)
    sm: all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) = L.conjD1(hr)
    mo: all(implies(m < n, x(r(m)) <= x(r(n))) for m in nat for n in nat) or all(implies(m < n, x(r(n)) <= x(r(m))) for m in nat for n in nat) = L.conjD2(hr)
    for n in nat:
        a1: x(r(n)) in s = by(auto, xs)
        a2: abs(x(r(n))) <= B = by(auto, hB, a1)
    bnd: all(abs(x(r(n))) <= B for n in nat) = auto
    if all(implies(m < n, x(r(m)) <= x(r(n))) for m in nat for n in nat):
        for m in nat:
            for n in nat:
                if m <= n:
                    if m == n:
                        em: m == n = auto
                        rm: x(r(m)) <= x(r(m)) = by(arith)
                        e1: x(r(m)) <= x(r(n)) = by(em, rm)
                    if ~(m == n):
                        lt: m < n = by(arith, m <= n, ~(m == n))
                        e2: x(r(m)) <= x(r(n)) = by(auto, all(implies(m < n, x(r(m)) <= x(r(n))) for m in nat for n in nat), lt)
                    e3: x(r(m)) <= x(r(n)) = by(taut, e1, e2)
        up: all(implies(m <= n, x(r(m)) <= x(r(n))) for m in nat for n in nat) = auto
    if all(implies(m < n, x(r(n)) <= x(r(m))) for m in nat for n in nat):
        for m in nat:
            for n in nat:
                if m <= n:
                    if m == n:
                        em: m == n = auto
                        rm: x(r(m)) <= x(r(m)) = by(arith)
                        f1: x(r(n)) <= x(r(m)) = by(em, rm)
                    if ~(m == n):
                        lt2: m < n = by(arith, m <= n, ~(m == n))
                        f2: x(r(n)) <= x(r(m)) = by(auto, all(implies(m < n, x(r(n)) <= x(r(m))) for m in nat for n in nat), lt2)
                    f3: x(r(n)) <= x(r(m)) = by(taut, f1, f2)
        dn: all(implies(m <= n, x(r(n)) <= x(r(m))) for m in nat for n in nat) = auto
    either: all(implies(m <= n, x(r(m)) <= x(r(n))) for m in nat for n in nat) or all(implies(m <= n, x(r(n)) <= x(r(m))) for m in nat for n in nat) = by(taut, mo, up, dn)
    cv: any(all(implies(0 < e, any(all(implies(N <= n, abs(x(r(n)) - l) < e) for n in nat) for N in nat)) for e in real) for l in real) = by(L.convergent_bounded_monotone, bnd, either)
    l, hl = choose(cv)
    t: tendsto_real(lambda n: x(r(n)), l, sequentially) = by(L.reallim_sequentially, hl)
    if ~(l in s):
        op: real_open(diff(Set[real].univ, s)) = by(L.real_closed_def, cl)
        ms2: all(implies(y in diff(Set[real].univ, s), any(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, s)) for z in real) for d in real)) for y in real) = by(L.real_open_def, op)
        uni: l in Set[real].univ = L.member_univ
        lo: l in diff(Set[real].univ, s) = by(L.member_diff, uni, ~(l in s))
        dd: any(0 < d and all(implies(abs(z - l) < d, z in diff(Set[real].univ, s)) for z in real) for d in real) = by(auto, ms2, lo)
        d, hd = choose(dd)
        dp: 0 < d = L.conjD1(hd)
        ball: all(implies(abs(z - l) < d, z in diff(Set[real].univ, s)) for z in real) = L.conjD2(hd)
        nn: any(all(implies(N <= n, abs(x(r(n)) - l) < d) for n in nat) for N in nat) = by(auto, hl, dp)
        N, hN = choose(nn)
        nr: N <= N = by(arith)
        near: abs(x(r(N)) - l) < d = by(auto, hN, nr)
        out: x(r(N)) in diff(Set[real].univ, s) = by(auto, ball, near)
        od: x(r(N)) in Set[real].univ and ~(x(r(N)) in s) = by(L.member_diff, out)
        no1: ~(x(r(N)) in s) = L.conjD2(od)
        yes1: x(r(N)) in s = by(auto, xs)
        no: false = by(taut, no1, yes1)
    ls: l in s = auto
    inner: all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and tendsto_real(lambda n: x(r(n)), l, sequentially) = L.conjI(sm, t)
    ex: any(all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and tendsto_real(lambda n: x(r(n)), l, sequentially) for r in Fn[nat, nat]) = by(witness=r)
    both: l in s and any(all(implies(m < n, r(m) < r(n)) for m in nat for n in nat) and tendsto_real(lambda n: x(r(n)), l, sequentially) for r in Fn[nat, nat]) = L.conjI(ls, ex)
    return by(witness=l)


@theorem(theory="realanalysis")
def real_continuous_on_seqlim(f: Fn[real, real], s: Set[real], x: Fn[nat, real], l: real):
    given(hc=real_continuous_on(f, s), xs=all(x(n) in s for n in nat), ls=l in s, t=tendsto_real(x, l, sequentially))
    show(tendsto_real(lambda n: f(x(n)), f(l), sequentially))
    u: all(implies(y in s, all(implies(0 < e, any(0 < d and all(implies(x1 in s and abs(x1 - y) < d, abs(f(x1) - f(y)) < e) for x1 in real) for d in real)) for e in real)) for y in real) = by(L.real_continuous_on_def, hc)
    v: all(implies(0 < e, any(all(implies(N <= n, abs(x(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, t)
    for e in real:
        if 0 < e:
            w: any(0 < d and all(implies(x1 in s and abs(x1 - l) < d, abs(f(x1) - f(l)) < e) for x1 in real) for d in real) = by(auto, u, ls, 0 < e)
            d, hd = choose(w)
            dp: 0 < d = L.conjD1(hd)
            a1: all(implies(x1 in s and abs(x1 - l) < d, abs(f(x1) - f(l)) < e) for x1 in real) = L.conjD2(hd)
            w2: any(all(implies(N <= n, abs(x(n) - l) < d) for n in nat) for N in nat) = by(auto, v, dp)
            N, hN = choose(w2)
            for n in nat:
                if greater_eq(n, N):
                    le: N <= n = auto
                    near: abs(x(n) - l) < d = by(auto, hN, le)
                    xm: x(n) in s = by(auto, xs)
                    both: x(n) in s and abs(x(n) - l) < d = L.conjI(xm, near)
                    r: abs(f(x(n)) - f(l)) < e = by(auto, a1, both)
            wit: any(all(implies(greater_eq(n, N), abs(f(x(n)) - f(l)) < e) for n in nat) for N in nat) = by(witness=N)
    c: all(implies(0 < e, any(all(implies(greater_eq(n, N), abs(f(x(n)) - f(l)) < e) for n in nat) for N in nat)) for e in real) = auto
    return by(L.reallim_sequentially, c)


@theorem(theory="realanalysis")
def real_compact_uniformly_continuous(f: Fn[real, real], s: Set[real]):
    given(hc=real_continuous_on(f, s), hk=real_compact(s))
    show(real_uniformly_continuous_on(f, s))
    for x in Fn[nat, real]:
        for y in Fn[nat, real]:
            if all(x(n) in s for n in nat):
                if all(y(n) in s for n in nat):
                    if tendsto_real(lambda n: x(n) - y(n), 0, sequentially):
                        tx: tendsto_real(lambda n: x(n) - y(n), 0, sequentially) = auto
                        if ~tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially):
                            nt: ~tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially) = auto
                            nu: ~all(implies(0 < e, any(all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, nt)
                            ex: any(~implies(0 < e, any(all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat)) for e in real) = by(L.not_all, nu)
                            e, he = choose(ex)
                            ni: 0 < e and ~any(all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat) = by(L.not_imp, he)
                            ep: 0 < e = L.conjD1(ni)
                            ne: ~any(all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat) = L.conjD2(ni)
                            na: all(~all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat) = by(L.not_exists, ne)
                            for N in nat:
                                nb: ~all(implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) = by(auto, na)
                                w1: any(~implies(N <= n, abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) = by(L.not_all, nb)
                                n1, h1 = choose(w1)
                                z1: N <= n1 and ~(abs((f(x(n1)) - f(y(n1))) - 0) < e) = by(L.not_imp, h1)
                                one: any(N <= n and ~(abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) = by(witness=n1)
                            pairs: all(any(N <= n and ~(abs((f(x(n)) - f(y(n))) - 0) < e) for n in nat) for N in nat) = auto
                            ms: any(all(N <= m(N) and ~(abs((f(x(m(N))) - f(y(m(N)))) - 0) < e) for N in nat) for m in Fn[nat, nat]) = by(L.skolem_thm, pairs)
                            m, hm = choose(ms)
                            for k in nat:
                                xk: x(m(k)) in s = by(auto, all(x(n) in s for n in nat))
                            xms: all(x(m(k)) in s for k in nat) = auto
                            sq: any(l in s and any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(m(r(k))), l, sequentially) for r in Fn[nat, nat]) for l in real) = L.real_compact_subsequence(hk, xms, x=Fn[nat, real](lambda k: x(m(k))))
                            l, hl = choose(sq)
                            ls: l in s = L.conjD1(hl)
                            h2: any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(m(r(k))), l, sequentially) for r in Fn[nat, nat]) = L.conjD2(hl)
                            r, hr = choose(h2)
                            rm: all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) = L.conjD1(hr)
                            xl: tendsto_real(lambda k: x(m(r(k))), l, sequentially) = L.conjD2(hr)
                            for k in nat:
                                g1: k <= r(k) = by(L.seq_strict_mono_ge, rm)
                                g0: r(k) <= m(r(k)) and ~(abs((f(x(m(r(k)))) - f(y(m(r(k))))) - 0) < e) = by(auto, hm)
                                g2: r(k) <= m(r(k)) = L.conjD1(g0)
                                g3: k <= m(r(k)) = by(arith, g1, g2)
                            big: all(k <= m(r(k)) for k in nat) = auto
                            v: all(implies(0 < d, any(all(implies(N <= n, abs((x(n) - y(n)) - 0) < d) for n in nat) for N in nat)) for d in real) = by(L.reallim_sequentially, tx)
                            for d in real:
                                if 0 < d:
                                    w: any(all(implies(N <= n, abs((x(n) - y(n)) - 0) < d) for n in nat) for N in nat) = by(auto, v, 0 < d)
                                    N, hN = choose(w)
                                    for k in nat:
                                        if greater_eq(k, N):
                                            le: N <= k = auto
                                            bg: k <= m(r(k)) = by(auto, big)
                                            le2: N <= m(r(k)) = by(arith, le, bg)
                                            q: abs((x(m(r(k))) - y(m(r(k)))) - 0) < d = by(auto, hN, le2)
                                    wit: any(all(implies(greater_eq(k, N), abs((x(m(r(k))) - y(m(r(k)))) - 0) < d) for k in nat) for N in nat) = by(witness=N)
                            c: all(implies(0 < d, any(all(implies(greater_eq(k, N), abs((x(m(r(k))) - y(m(r(k)))) - 0) < d) for k in nat) for N in nat)) for d in real) = auto
                            dl: tendsto_real(lambda k: x(m(r(k))) - y(m(r(k))), 0, sequentially) = by(L.reallim_sequentially, c)
                            sb: tendsto_real(lambda k: x(m(r(k))) - (x(m(r(k))) - y(m(r(k)))), l - 0, sequentially) = L.reallim_sub(xl, dl)
                            for k in nat:
                                c1: x(m(r(k))) - (x(m(r(k))) - y(m(r(k)))) == y(m(r(k))) = by(arith)
                            al: all(x(m(r(k))) - (x(m(r(k))) - y(m(r(k)))) == y(m(r(k))) for k in nat) = auto
                            fe: (lambda k: x(m(r(k))) - (x(m(r(k))) - y(m(r(k))))) == (lambda k: y(m(r(k)))) = by(L.extension, al)
                            l0: l - 0 == l = L.real_sub_rzero
                            yl: tendsto_real(lambda k: y(m(r(k))), l, sequentially) = by(fe, l0, sb)
                            for k in nat:
                                yk: y(m(r(k))) in s = by(auto, all(y(n) in s for n in nat))
                                xk2: x(m(r(k))) in s = by(auto, all(x(n) in s for n in nat))
                            yms: all(y(m(r(k))) in s for k in nat) = auto
                            xms2: all(x(m(r(k))) in s for k in nat) = auto
                            fx: tendsto_real(lambda k: f(x(m(r(k)))), f(l), sequentially) = by(L.real_continuous_on_seqlim, hc, xms2, ls, xl)
                            fy: tendsto_real(lambda k: f(y(m(r(k)))), f(l), sequentially) = by(L.real_continuous_on_seqlim, hc, yms, ls, yl)
                            df: tendsto_real(lambda k: f(x(m(r(k)))) - f(y(m(r(k)))), f(l) - f(l), sequentially) = L.reallim_sub(fx, fy)
                            u: all(implies(0 < d, any(all(implies(N <= k, abs((f(x(m(r(k)))) - f(y(m(r(k))))) - (f(l) - f(l))) < d) for k in nat) for N in nat)) for d in real) = by(L.reallim_sequentially, df)
                            w3: any(all(implies(N <= k, abs((f(x(m(r(k)))) - f(y(m(r(k))))) - (f(l) - f(l))) < e) for k in nat) for N in nat) = by(auto, u, ep)
                            N, hN2 = choose(w3)
                            nr: N <= N = by(arith)
                            a1: abs((f(x(m(r(N)))) - f(y(m(r(N))))) - (f(l) - f(l))) < e = by(auto, hN2, nr)
                            a2: abs((f(x(m(r(N)))) - f(y(m(r(N))))) - 0) < e = by(arith, a1)
                            b1: r(N) <= m(r(N)) and ~(abs((f(x(m(r(N)))) - f(y(m(r(N))))) - 0) < e) = by(auto, hm)
                            no: false = by(taut, a2, b1)
                        res: tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially) = auto
    c: all(all(implies(all(x(n) in s for n in nat), implies(all(y(n) in s for n in nat), implies(tendsto_real(lambda n: x(n) - y(n), 0, sequentially), tendsto_real(lambda n: f(x(n)) - f(y(n)), 0, sequentially)))) for y in Fn[nat, real]) for x in Fn[nat, real]) = auto
    return by(L.real_uniformly_continuous_on_sequentially, c)


@theorem(theory="realanalysis")
def real_compact_continuous_image(f: Fn[real, real], s: Set[real]):
    given(hc=real_continuous_on(f, s), hk=real_compact(s))
    show(real_compact(image(f, s)))
    if ~real_bounded(image(f, s)):
        nb: ~real_bounded(image(f, s)) = auto
        n1: ~any(all(implies(y in image(f, s), abs(y) <= B) for y in real) for B in real) = by(L.real_bounded_def, nb)
        na: all(~all(implies(y in image(f, s), abs(y) <= B) for y in real) for B in real) = by(L.not_exists, n1)
        for n in nat:
            z: ~all(implies(y in image(f, s), abs(y) <= real(n)) for y in real) = by(auto, na)
            w: any(~implies(y in image(f, s), abs(y) <= real(n)) for y in real) = by(L.not_all, z)
            y0, hy = choose(w)
            zz: y0 in image(f, s) and ~(abs(y0) <= real(n)) = by(L.not_imp, hy)
            yi: y0 in image(f, s) = L.conjD1(zz)
            big: ~(abs(y0) <= real(n)) = L.conjD2(zz)
            ex: any(y0 == f(x) and x in s for x in real) = by(L.in_image, yi)
            x0, h0 = choose(ex)
            e0: y0 == f(x0) = L.conjD1(h0)
            x0s: x0 in s = L.conjD2(h0)
            bg: ~(abs(f(x0)) <= real(n)) = by(auto, big, e0)
            one: any(x in s and ~(abs(f(x)) <= real(n)) for x in real) = by(witness=x0)
        pairs: all(any(x in s and ~(abs(f(x)) <= real(n)) for x in real) for n in nat) = auto
        xs: any(all(x(n) in s and ~(abs(f(x(n))) <= real(n)) for n in nat) for x in Fn[nat, real]) = by(L.skolem_thm, pairs)
        x, hx = choose(xs)
        for n in nat:
            p: x(n) in s and ~(abs(f(x(n))) <= real(n)) = by(auto, hx)
            p1: x(n) in s = L.conjD1(p)
        xin: all(x(n) in s for n in nat) = auto
        sq: any(l in s and any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(r(k)), l, sequentially) for r in Fn[nat, nat]) for l in real) = by(L.real_compact_subsequence, hk, xin)
        l, hl = choose(sq)
        ls: l in s = L.conjD1(hl)
        h2: any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(r(k)), l, sequentially) for r in Fn[nat, nat]) = L.conjD2(hl)
        r, hr = choose(h2)
        rm: all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) = L.conjD1(hr)
        xl: tendsto_real(lambda k: x(r(k)), l, sequentially) = L.conjD2(hr)
        for k in nat:
            rk: x(r(k)) in s = by(auto, xin)
        rin: all(x(r(k)) in s for k in nat) = auto
        fx: tendsto_real(lambda k: f(x(r(k))), f(l), sequentially) = by(L.real_continuous_on_seqlim, hc, rin, ls, xl)
        u: all(implies(0 < d, any(all(implies(N <= k, abs(f(x(r(k))) - f(l)) < d) for k in nat) for N in nat)) for d in real) = by(L.reallim_sequentially, fx)
        one1: 0 < 1 = by(arith)
        w1: any(all(implies(N <= k, abs(f(x(r(k))) - f(l)) < 1) for k in nat) for N in nat) = by(auto, u, one1)
        N, hN = choose(w1)
        ar: any(abs(f(l)) + 1 <= real(M) for M in nat) = L.real_arch_simple
        M, hM = choose(ar)
        mx: max(N, M) == (M if N <= M else N) = L.max_def
        if N <= M:
            v1: (M if N <= M else N) == M = L.if_P
            a1x: N <= max(N, M) and M <= max(N, M) = by(arith, mx, v1, N <= M)
        if ~(N <= M):
            v2: (M if N <= M else N) == N = L.if_not_P
            a2x: N <= max(N, M) and M <= max(N, M) = by(arith, mx, v2, ~(N <= M))
        mk: N <= max(N, M) and M <= max(N, M) = by(taut, a1x, a2x)
        k0: N <= max(N, M) = L.conjD1(mk)
        k1: M <= max(N, M) = L.conjD2(mk)
        cl: abs(f(x(r(max(N, M)))) - f(l)) < 1 = by(auto, hN, k0)
        g1: max(N, M) <= r(max(N, M)) = by(L.seq_strict_mono_ge, rm)
        g2: M <= r(max(N, M)) = by(arith, k1, g1)
        g3: real(M) <= real(r(max(N, M))) = by(arith, g2)
        bad: x(r(max(N, M))) in s and ~(abs(f(x(r(max(N, M))))) <= real(r(max(N, M)))) = by(auto, hx)
        bad2: ~(abs(f(x(r(max(N, M))))) <= real(r(max(N, M)))) = L.conjD2(bad)
        no: false = by(arith, bad2, cl, hM, g3)
    bd: real_bounded(image(f, s)) = auto
    if ~real_closed(image(f, s)):
        nc: ~real_closed(image(f, s)) = auto
        o1: ~real_open(diff(Set[real].univ, image(f, s))) = by(L.real_closed_def, nc)
        o2: ~all(implies(y in diff(Set[real].univ, image(f, s)), any(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, image(f, s))) for z in real) for d in real)) for y in real) = by(L.real_open_def, o1)
        o3: any(~implies(y in diff(Set[real].univ, image(f, s)), any(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, image(f, s))) for z in real) for d in real)) for y in real) = by(L.not_all, o2)
        y, hy = choose(o3)
        o4: y in diff(Set[real].univ, image(f, s)) and ~any(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, image(f, s))) for z in real) for d in real) = by(L.not_imp, hy)
        yd: y in diff(Set[real].univ, image(f, s)) = L.conjD1(o4)
        yd2: y in Set[real].univ and ~(y in image(f, s)) = by(L.member_diff, yd)
        yni: ~(y in image(f, s)) = L.conjD2(yd2)
        nd: ~any(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, image(f, s))) for z in real) for d in real) = L.conjD2(o4)
        na: all(~(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, image(f, s))) for z in real)) for d in real) = by(L.not_exists, nd)
        for n in nat:
            pn: 0 < real(n) + 1 = by(arith)
            ip: 0 < real_inverse(real(n) + 1) = L.real_lt_inv(pn)
            nr: ~(0 < real_inverse(real(n) + 1) and all(implies(abs(z - y) < real_inverse(real(n) + 1), z in diff(Set[real].univ, image(f, s))) for z in real)) = by(auto, na)
            nb: ~all(implies(abs(z - y) < real_inverse(real(n) + 1), z in diff(Set[real].univ, image(f, s))) for z in real) = by(taut, nr, ip)
            w: any(~implies(abs(z - y) < real_inverse(real(n) + 1), z in diff(Set[real].univ, image(f, s))) for z in real) = by(L.not_all, nb)
            z0, hz = choose(w)
            z1: abs(z0 - y) < real_inverse(real(n) + 1) and ~(z0 in diff(Set[real].univ, image(f, s))) = by(L.not_imp, hz)
            za: abs(z0 - y) < real_inverse(real(n) + 1) = L.conjD1(z1)
            zb: ~(z0 in diff(Set[real].univ, image(f, s))) = L.conjD2(z1)
            uni: z0 in Set[real].univ = L.member_univ
            if ~(z0 in image(f, s)):
                zd: z0 in diff(Set[real].univ, image(f, s)) = by(L.member_diff, uni, ~(z0 in image(f, s)))
                no1: false = by(taut, zd, zb)
            zi: z0 in image(f, s) = auto
            ex: any(z0 == f(x) and x in s for x in real) = by(L.in_image, zi)
            x0, h0 = choose(ex)
            e0: z0 == f(x0) = L.conjD1(h0)
            x0s: x0 in s = L.conjD2(h0)
            cl: abs(f(x0) - y) < real_inverse(real(n) + 1) = by(auto, za, e0)
            one: any(x in s and abs(f(x) - y) < real_inverse(real(n) + 1) for x in real) = by(witness=x0)
        pairs: all(any(x in s and abs(f(x) - y) < real_inverse(real(n) + 1) for x in real) for n in nat) = auto
        xs: any(all(x(n) in s and abs(f(x(n)) - y) < real_inverse(real(n) + 1) for n in nat) for x in Fn[nat, real]) = by(L.skolem_thm, pairs)
        x, hx = choose(xs)
        for n in nat:
            p: x(n) in s and abs(f(x(n)) - y) < real_inverse(real(n) + 1) = by(auto, hx)
            p1: x(n) in s = L.conjD1(p)
            p2: abs(f(x(n)) - y) <= real_inverse(real(n) + 1) = by(arith, p)
        xin: all(x(n) in s for n in nat) = auto
        bnd: all(abs(f(x(n)) - y) <= real_inverse(real(n) + 1) for n in nat) = auto
        ev: eventually(lambda n: abs(f(x(n)) - y) <= real_inverse(real(n) + 1), sequentially) = by(L.always_eventually, bnd)
        sz: tendsto_real(lambda n: real_inverse(real(n) + 1), 0, sequentially) = L.reallim_inverse_suc
        z: tendsto_real(lambda n: f(x(n)) - y, 0, sequentially) = by(L.reallim_null_comparison, ev, sz)
        cy: tendsto_real(lambda n: y, y, sequentially) = L.reallim_const
        sm: tendsto_real(lambda n: (f(x(n)) - y) + y, 0 + y, sequentially) = L.reallim_add(z, cy)
        for n in nat:
            c1: (f(x(n)) - y) + y == f(x(n)) = by(arith)
        al: all((f(x(n)) - y) + y == f(x(n)) for n in nat) = auto
        fe: (lambda n: (f(x(n)) - y) + y) == (lambda n: f(x(n))) = by(L.extension, al)
        ze: 0 + y == y = by(arith)
        fy: tendsto_real(lambda n: f(x(n)), y, sequentially) = by(fe, ze, sm)
        sq: any(l in s and any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(r(k)), l, sequentially) for r in Fn[nat, nat]) for l in real) = by(L.real_compact_subsequence, hk, xin)
        l, hl = choose(sq)
        ls: l in s = L.conjD1(hl)
        h2: any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(r(k)), l, sequentially) for r in Fn[nat, nat]) = L.conjD2(hl)
        r, hr = choose(h2)
        rm: all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) = L.conjD1(hr)
        xl: tendsto_real(lambda k: x(r(k)), l, sequentially) = L.conjD2(hr)
        for k in nat:
            rk: x(r(k)) in s = by(auto, xin)
        rin: all(x(r(k)) in s for k in nat) = auto
        fx: tendsto_real(lambda k: f(x(r(k))), f(l), sequentially) = by(L.real_continuous_on_seqlim, hc, rin, ls, xl)
        fy2: tendsto_real(lambda k: f(x(r(k))), y, sequentially) = L.reallim_subsequence_mono(fy, rm, x=Fn[nat, real](lambda n: f(x(n))))
        nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
        eq: f(l) == y = L.reallim_unique(nt, fx, fy2)
        ri: y == f(l) and l in s = by(auto, eq, ls)
        ex2: any(y == f(x) and x in s for x in real) = by(witness=l)
        im: y in image(f, s) = by(L.in_image, ex2)
        no: false = by(taut, im, yni)
    cl2: real_closed(image(f, s)) = auto
    both: real_bounded(image(f, s)) and real_closed(image(f, s)) = L.conjI(bd, cl2)
    return by(L.real_compact_def, both)


@theorem(theory="realanalysis")
def real_dini(f: Fn[nat, real, real], g: Fn[real, real], s: Set[real]):
    given(hk=real_compact(s), hf=all(real_continuous_on(f(n), s) for n in nat), hg=real_continuous_on(g, s),
          conv=all(implies(x in s, tendsto_real(lambda n: f(n, x), g(x), sequentially)) for x in real),
          mono=all(implies(x in s, f(n, x) <= f(n + 1, x)) for n in nat for x in real))
    show(all(implies(0 < e, eventually(lambda n: all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real), sequentially)) for e in real))
    for x in real:
        if x in s:
            for n in nat:
                st: f(n, x) <= f(n + 1, x) = by(auto, mono)
                su: Suc(n) == n + 1 = by(arith)
                st2: f(n, x) <= f(Suc(n), x) = by(st, su)
            up: all(f(n, x) <= f(Suc(n), x) for n in nat) = auto
            for p in nat:
                for q in nat:
                    if p <= q:
                        k1: f(p, x) <= f(p + (q - p), x) = L.real_step_mono(up, s=Fn[nat, real](lambda n: f(n, x)), m=p, k=q - p)
                        pq: p + (q - p) == q = by(arith, p <= q)
                        k2: f(p, x) <= f(q, x) = by(k1, pq)
            ord: all(implies(p <= q, f(p, x) <= f(q, x)) for p in nat for q in nat) = auto
            tc: tendsto_real(lambda n: f(n, x), g(x), sequentially) = by(auto, conv)
            for p in nat:
                for q in nat:
                    if greater_eq(q, p):
                        k3: p <= q = auto
                        k4: f(p, x) <= f(q, x) = by(auto, ord, k3)
                evi: any(all(implies(greater_eq(q, N), f(p, x) <= f(q, x)) for q in nat) for N in nat) = by(witness=p)
                ev: eventually(lambda q: f(p, x) <= f(q, x), sequentially) = by(L.eventually_sequentially, evi)
                nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
                lb: f(p, x) <= g(x) = L.reallim_lbound(tc, nt, ev)
            le: all(f(p, x) <= g(x) for p in nat) = auto
            both: all(implies(p <= q, f(p, x) <= f(q, x)) for p in nat for q in nat) and all(f(p, x) <= g(x) for p in nat) = L.conjI(ord, le)
    facts: all(implies(x in s, all(implies(p <= q, f(p, x) <= f(q, x)) for p in nat for q in nat) and all(f(p, x) <= g(x) for p in nat)) for x in real) = auto
    for e in real:
        if 0 < e:
            if ~eventually(lambda n: all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real), sequentially):
                ne: ~eventually(lambda n: all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real), sequentially) = auto
                n1: ~any(all(implies(greater_eq(n, N), all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real)) for n in nat) for N in nat) = by(L.eventually_sequentially, ne)
                na: all(~all(implies(greater_eq(n, N), all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real)) for n in nat) for N in nat) = by(L.not_exists, n1)
                for N in nat:
                    nb: ~all(implies(greater_eq(n, N), all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real)) for n in nat) = by(auto, na)
                    w: any(~implies(greater_eq(n, N), all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real)) for n in nat) = by(L.not_all, nb)
                    m, hm = choose(w)
                    z: greater_eq(m, N) and ~all(implies(x in s, abs(f(m, x) - g(x)) < e) for x in real) = by(L.not_imp, hm)
                    zg: greater_eq(m, N) = L.conjD1(z)
                    zn: ~all(implies(x in s, abs(f(m, x) - g(x)) < e) for x in real) = L.conjD2(z)
                    w2: any(~implies(x in s, abs(f(m, x) - g(x)) < e) for x in real) = by(L.not_all, zn)
                    y, hy = choose(w2)
                    z2: y in s and ~(abs(f(m, y) - g(y)) < e) = by(L.not_imp, hy)
                    ys: y in s = L.conjD1(z2)
                    bad: ~(abs(f(m, y) - g(y)) < e) = L.conjD2(z2)
                    fy: all(implies(p <= q, f(p, y) <= f(q, y)) for p in nat for q in nat) and all(f(p, y) <= g(y) for p in nat) = by(auto, facts, ys)
                    o1: all(implies(p <= q, f(p, y) <= f(q, y)) for p in nat for q in nat) = L.conjD1(fy)
                    o2: all(f(p, y) <= g(y) for p in nat) = L.conjD2(fy)
                    Nm: N <= m = auto
                    a1: f(N, y) <= f(m, y) = by(auto, o1, Nm)
                    a2: f(m, y) <= g(y) = by(auto, o2)
                    gap: e <= g(y) - f(N, y) = by(arith, bad, a1, a2)
                    one: any(x in s and e <= g(x) - f(N, x) for x in real) = by(witness=y)
                pairs: all(any(x in s and e <= g(x) - f(N, x) for x in real) for N in nat) = auto
                xs: any(all(x(N) in s and e <= g(x(N)) - f(N, x(N)) for N in nat) for x in Fn[nat, real]) = by(L.skolem_thm, pairs)
                x, hx = choose(xs)
                for n in nat:
                    p: x(n) in s and e <= g(x(n)) - f(n, x(n)) = by(auto, hx)
                    p1: x(n) in s = L.conjD1(p)
                xin: all(x(n) in s for n in nat) = auto
                sq: any(l in s and any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(r(k)), l, sequentially) for r in Fn[nat, nat]) for l in real) = by(L.real_compact_subsequence, hk, xin)
                l, hl = choose(sq)
                ls: l in s = L.conjD1(hl)
                h2: any(all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) and tendsto_real(lambda k: x(r(k)), l, sequentially) for r in Fn[nat, nat]) = L.conjD2(hl)
                r, hr = choose(h2)
                rm: all(implies(p < q, r(p) < r(q)) for p in nat for q in nat) = L.conjD1(hr)
                xl: tendsto_real(lambda k: x(r(k)), l, sequentially) = L.conjD2(hr)
                for k in nat:
                    rk: x(r(k)) in s = by(auto, xin)
                rin: all(x(r(k)) in s for k in nat) = auto
                gx: tendsto_real(lambda k: g(x(r(k))), g(l), sequentially) = by(L.real_continuous_on_seqlim, hg, rin, ls, xl)
                for M in nat:
                    cm: real_continuous_on(f(M), s) = by(auto, hf)
                    fx: tendsto_real(lambda k: f(M, x(r(k))), f(M, l), sequentially) = by(L.real_continuous_on_seqlim, cm, rin, ls, xl)
                    df: tendsto_real(lambda k: g(x(r(k))) - f(M, x(r(k))), g(l) - f(M, l), sequentially) = L.reallim_sub(gx, fx)
                    for k in nat:
                        if greater_eq(k, M):
                            k1: M <= k = auto
                            g1: k <= r(k) = by(L.seq_strict_mono_ge, rm)
                            g2: M <= r(k) = by(arith, k1, g1)
                            xk: x(r(k)) in s = by(auto, rin)
                            fk: all(implies(p <= q, f(p, x(r(k))) <= f(q, x(r(k)))) for p in nat for q in nat) and all(f(p, x(r(k))) <= g(x(r(k))) for p in nat) = by(auto, facts, xk)
                            o3: all(implies(p <= q, f(p, x(r(k))) <= f(q, x(r(k)))) for p in nat for q in nat) = L.conjD1(fk)
                            a3: f(M, x(r(k))) <= f(r(k), x(r(k))) = by(auto, o3, g2)
                            a4: x(r(k)) in s and e <= g(x(r(k))) - f(r(k), x(r(k))) = by(auto, hx)
                            a5: e <= g(x(r(k))) - f(r(k), x(r(k))) = L.conjD2(a4)
                            a6: e <= g(x(r(k))) - f(M, x(r(k))) = by(arith, a3, a5)
                    evi2: any(all(implies(greater_eq(k, N), e <= g(x(r(k))) - f(M, x(r(k)))) for k in nat) for N in nat) = by(witness=M)
                    ev2: eventually(lambda k: e <= g(x(r(k))) - f(M, x(r(k))), sequentially) = by(L.eventually_sequentially, evi2)
                    nt2: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
                    lb2: e <= g(l) - f(M, l) = L.reallim_lbound(df, nt2, ev2)
                lbs: all(e <= g(l) - f(M, l) for M in nat) = auto
                cl: tendsto_real(lambda n: f(n, l), g(l), sequentially) = by(auto, conv, ls)
                u: all(implies(0 < d, any(all(implies(N <= n, abs(f(n, l) - g(l)) < d) for n in nat) for N in nat)) for d in real) = by(L.reallim_sequentially, cl)
                w3: any(all(implies(N <= n, abs(f(n, l) - g(l)) < e) for n in nat) for N in nat) = by(auto, u, 0 < e)
                N, hN = choose(w3)
                nr: N <= N = by(arith)
                a7: abs(f(N, l) - g(l)) < e = by(auto, hN, nr)
                a8: e <= g(l) - f(N, l) = by(auto, lbs)
                no: false = by(arith, a7, a8)
            res: eventually(lambda n: all(implies(x in s, abs(f(n, x) - g(x)) < e) for x in real), sequentially) = auto


NEW += [
    ("real_abel_lemma", {"name": "real_abel_tail", "ty": "thm", "vars": {"b": "nat ⇒ real", "B": "real", "r": "real", "p": "nat", "n": "nat"},
     "prop": "(∀j. abs (sum ({p..j}) b) ≤ B) ⟶ 0 ≤ r ⟶ r ≤ 1 ⟶ abs (sum ({p..n}) (λi. r ^ i * b i)) ≤ B"}),
]


@theorem(theory="realanalysis")
def real_abel_tail(b: Fn[nat, real], B: real, r: real, p: nat, n: nat):
    given(h=all(abs(sum(nat_interval(p, j), b)) <= B for j in nat), r0=0 <= r, r1=r <= 1)
    show(abs(sum(nat_interval(p, n), lambda i: power(r, i) * b(i))) <= B)
    hb: abs(sum(nat_interval(p, p), b)) <= B = by(auto, h)
    ap: 0 <= abs(sum(nat_interval(p, p), b)) = by(arith)
    Bp: 0 <= B = by(arith, hb, ap)
    if n < p:
        em: nat_interval(p, n) == Set[nat]() = by(L.natseg_empty, n < p)
        s0: sum(Set[nat](), lambda i: power(r, i) * b(i)) == 0 = L.sum_empty
        z1: sum(nat_interval(p, n), lambda i: power(r, i) * b(i)) == 0 = by(em, s0)
        z: abs(sum(nat_interval(p, n), lambda i: power(r, i) * b(i))) <= B = by(arith, z1, Bp)
    if ~(n < p):
        d: p + (n - p) == n = by(arith, ~(n < p))
        for i in nat:
            if p <= i:
                nn: 0 <= power(r, i) = L.real_pow_le
                ps: power(r, Suc(i)) == r * power(r, i) = auto
                m: r * power(r, i) <= 1 * power(r, i) = by(arith, r1, nn)
                q: power(r, Suc(i)) <= power(r, i) = by(arith, ps, m)
        mono: all(implies(p <= i, power(r, Suc(i)) <= power(r, i)) for i in nat) = auto
        ab: abs(sum(nat_interval(p, p + (n - p)), lambda i: power(r, i) * b(i)) - power(r, p + (n - p) + 1) * sum(nat_interval(p, p + (n - p)), b)) <= B * (power(r, p) - power(r, p + (n - p) + 1)) = L.abel_summation_bound(h, mono, d=n - p, g=Fn[nat, real](lambda i: power(r, i)))
        ab2: abs(sum(nat_interval(p, n), lambda i: power(r, i) * b(i)) - power(r, n + 1) * sum(nat_interval(p, n), b)) <= B * (power(r, p) - power(r, n + 1)) = by(d, ab)
        g1: 0 <= power(r, n + 1) = L.real_pow_le
        gp: power(r, p) <= 1 = by(L.real_pow_1_le, r0, r1)
        sn: abs(sum(nat_interval(p, n), b)) <= B = by(auto, h)
        am: abs(power(r, n + 1) * sum(nat_interval(p, n), b)) == abs(power(r, n + 1)) * abs(sum(nat_interval(p, n), b)) = L.real_abs_mul
        ag: abs(power(r, n + 1)) == power(r, n + 1) = by(arith, g1)
        t1: abs(sum(nat_interval(p, n), b)) * power(r, n + 1) <= B * power(r, n + 1) = by(arith, sn, g1)
        am2: abs(power(r, n + 1) * sum(nat_interval(p, n), b)) <= B * power(r, n + 1) = by(arith, am, ag, t1)
        t2: B * (power(r, p) - power(r, n + 1)) + B * power(r, n + 1) == B * power(r, p) = by(arith)
        t3: power(r, p) * B <= 1 * B = by(arith, gp, Bp)
        zz: abs(sum(nat_interval(p, n), lambda i: power(r, i) * b(i))) <= B = by(arith, ab2, am2, t2, t3)
    lt: n < p or ~(n < p) = by(taut)
    return by(taut, lt, z, zz)


@theorem(theory="realanalysis")
def real_abel_limit_theorem(s: Set[nat], a: Fn[nat, real]):
    given(hs=real_summable(s, a))
    show(all(implies(abs(r) < 1, real_summable(s, lambda i: a(i) * power(r, i))) for r in real) and tendsto_real(lambda r: real_infsum(s, lambda i: a(i) * power(r, i)), real_infsum(s, a), within(atreal(1), {z for z in real if z <= 1})))
    tz: tendsto_real(lambda n: a(n) if n in s else 0, 0, sequentially) = by(L.real_summable_imp_tozero, hs)
    bm: any(0 <= M and all(abs(a(n) if n in s else 0) <= M for n in nat) for M in real) = by(L.real_null_seq_bounded, tz)
    M, hM = choose(bm)
    Mb: all(abs(a(n) if n in s else 0) <= M for n in nat) = L.conjD2(hM)
    for r in real:
        if abs(r) < 1:
            r0: 0 <= abs(r) = by(arith)
            for n in nat:
                if n in s:
                    q: abs(a(n) if n in s else 0) <= M = by(auto, Mb)
                    iv: (a(n) if n in s else 0) == a(n) = L.if_P
                    q2: abs(a(n)) <= M = by(auto, q, iv)
                    one: power(real(1), n) == 1 = L.real_pow_one
                    e1: abs(a(n)) * power(real(1), n) == abs(a(n)) * 1 = by(one)
                    e2: abs(a(n)) * 1 == abs(a(n)) = L.real_mul_rid
                    q3: abs(a(n)) * power(real(1), n) <= M = by(arith, e1, e2, q2)
            bb: all(implies(n in s, abs(a(n)) * power(real(1), n) <= M) for n in nat) = auto
            lt1: abs(r) < 1 = auto
            sa: real_summable(s, lambda k: abs(a(k)) * power(abs(r), k)) = by(L.real_abel_lemma, r0, lt1, bb)
            for k in nat:
                m1: abs(a(k) * power(r, k)) == abs(a(k)) * abs(power(r, k)) = L.real_abs_mul
                m2: abs(power(r, k)) == power(abs(r), k) = L.real_abs_pow
                m3: abs(a(k) * power(r, k)) == abs(a(k)) * power(abs(r), k) = by(m1, m2)
            al: all(abs(a(k) * power(r, k)) == abs(a(k)) * power(abs(r), k) for k in nat) = auto
            fe: (lambda k: abs(a(k) * power(r, k))) == (lambda k: abs(a(k)) * power(abs(r), k)) = by(L.extension, al)
            sb: real_summable(s, lambda k: abs(a(k) * power(r, k))) = by(fe, sa)
            res: real_summable(s, lambda i: a(i) * power(r, i)) = by(L.real_series_absconv_imp_conv, sb)
    part1: all(implies(abs(r) < 1, real_summable(s, lambda i: a(i) * power(r, i))) for r in real) = auto
    for i in nat:
        o1: power(real(1), i) == 1 = L.real_pow_one
        o3: a(i) * power(real(1), i) == a(i) * 1 = by(o1)
        o4: a(i) * 1 == a(i) = L.real_mul_rid
        o2: a(i) * power(real(1), i) == a(i) = by(o3, o4)
    alo: all(a(i) * power(real(1), i) == a(i) for i in nat) = auto
    f1: (lambda i: a(i) * power(real(1), i)) == a = by(L.extension, alo)
    for r in real:
        if 0 <= r and r <= 1:
            if r < 1:
                ab: abs(r) < 1 = by(arith, 0 <= r and r <= 1, r < 1)
                u1: real_summable(s, lambda i: a(i) * power(r, i)) = by(auto, part1, ab)
            if ~(r < 1):
                eq: r == 1 = by(arith, 0 <= r and r <= 1, ~(r < 1))
                u2: real_summable(s, lambda i: a(i) * power(r, i)) = by(eq, f1, hs)
            u3: real_summable(s, lambda i: a(i) * power(r, i)) = by(taut, u1, u2)
    summ: all(implies(0 <= r and r <= 1, real_summable(s, lambda i: a(i) * power(r, i))) for r in real) = auto
    ex: any(real_sums(a, l, s) for l in real) = by(L.real_summable_def, hs)
    cau: all(implies(0 < e, any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), a)) < e) for n in nat) for m in nat) for N in nat)) for e in real) = by(L.real_series_cauchy, ex)
    for e in real:
        if 0 < e:
            e4p: 0 < e / 4 = by(arith, 0 < e)
            w: any(all(all(implies(greater_eq(m, N), abs(sum(s & nat_interval(m, n), a)) < e / 4) for n in nat) for m in nat) for N in nat) = by(auto, cau, e4p)
            N, hN = choose(w)
            for p in nat:
                if N <= p:
                    for j in nat:
                        gp: greater_eq(p, N) = auto
                        x1: abs(sum(s & nat_interval(p, j), a)) < e / 4 = by(auto, hN, gp)
                        x2: sum(s & nat_interval(p, j), a) == sum(nat_interval(p, j), lambda k: a(k) if k in s else 0) = by(L.sum_inter_restrict)
                        x3: abs(sum(nat_interval(p, j), lambda k: a(k) if k in s else 0)) <= e / 4 = by(arith, x1, x2)
                    bp: all(abs(sum(nat_interval(p, j), lambda k: a(k) if k in s else 0)) <= e / 4 for j in nat) = auto
                    for r in real:
                        if 0 <= r and r <= 1:
                            c0: 0 <= r = auto
                            c1: r <= 1 = auto
                            for n in nat:
                                t1: abs(sum(nat_interval(p, n), lambda i: power(r, i) * (a(i) if i in s else 0))) <= e / 4 = L.real_abel_tail(bp, c0, c1, b=Fn[nat, real](lambda k: a(k) if k in s else 0))
                                t2: sum(s & nat_interval(p, n), lambda i: a(i) * power(r, i)) == sum(nat_interval(p, n), lambda k: a(k) * power(r, k) if k in s else 0) = by(L.sum_inter_restrict)
                                for k in nat:
                                    if k in s:
                                        v1: (a(k) * power(r, k) if k in s else 0) == a(k) * power(r, k) = L.if_P
                                        v2: (a(k) if k in s else 0) == a(k) = L.if_P
                                        w0: power(r, k) * (a(k) if k in s else 0) == power(r, k) * a(k) = by(v2)
                                        w9: power(r, k) * a(k) == a(k) * power(r, k) = L.real_mult_comm
                                        w1: power(r, k) * (a(k) if k in s else 0) == a(k) * power(r, k) = by(w0, w9)
                                        q1: (a(k) * power(r, k) if k in s else 0) == power(r, k) * (a(k) if k in s else 0) = by(v1, w1)
                                    if ~(k in s):
                                        v3: (a(k) * power(r, k) if k in s else 0) == 0 = L.if_not_P
                                        v4: (a(k) if k in s else 0) == 0 = L.if_not_P
                                        w3: power(r, k) * (a(k) if k in s else 0) == power(r, k) * 0 = by(v4)
                                        w4: power(r, k) * 0 == 0 = by(arith)
                                        q2: (a(k) * power(r, k) if k in s else 0) == power(r, k) * (a(k) if k in s else 0) = by(v3, w3, w4)
                                    q: (a(k) * power(r, k) if k in s else 0) == power(r, k) * (a(k) if k in s else 0) = by(taut, q1, q2)
                                qa: all((a(k) * power(r, k) if k in s else 0) == power(r, k) * (a(k) if k in s else 0) for k in nat) = auto
                                qf: (lambda k: a(k) * power(r, k) if k in s else 0) == (lambda k: power(r, k) * (a(k) if k in s else 0)) = by(L.extension, qa)
                                t3: abs(sum(s & nat_interval(p, n), lambda i: a(i) * power(r, i))) <= e / 4 = by(t2, qf, t1)
                            tn: all(abs(sum(s & nat_interval(p, n), lambda i: a(i) * power(r, i))) <= e / 4 for n in nat) = auto
                    tr: all(implies(0 <= r and r <= 1, all(abs(sum(s & nat_interval(p, n), lambda i: a(i) * power(r, i))) <= e / 4 for n in nat)) for r in real) = auto
            tail: all(implies(N <= p, all(implies(0 <= r and r <= 1, all(abs(sum(s & nat_interval(p, n), lambda i: a(i) * power(r, i))) <= e / 4 for n in nat)) for r in real)) for p in nat) = auto
            for r in real:
                if 0 <= r and r <= 1:
                    sm: real_summable(s, lambda i: a(i) * power(r, i)) = by(auto, summ)
                    rs: real_sums(lambda i: a(i) * power(r, i), real_infsum(s, lambda i: a(i) * power(r, i)), s) = by(L.real_sums_infsum, sm)
                    td: tendsto_real(lambda n: sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)), real_infsum(s, lambda i: a(i) * power(r, i)), sequentially) = by(L.real_sums_def, rs)
                    cn: tendsto_real(lambda n: sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i)), sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i)), sequentially) = L.reallim_const
                    df: tendsto_real(lambda n: sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i)), real_infsum(s, lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i)), sequentially) = L.reallim_sub(td, cn)
                    ad: tendsto_real(lambda n: abs(sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))), abs(real_infsum(s, lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))), sequentially) = L.reallim_abs(df)
                    for n in nat:
                        if greater_eq(n, N):
                            le: N <= n = auto
                            sp: sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) == sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i)) + sum(s & nat_interval(N + 1, n), lambda i: a(i) * power(r, i)) = by(L.sum_inter_natseg_split, le)
                            n1: N <= N + 1 = by(arith)
                            c2: 0 <= r and r <= 1 = auto
                            tt: all(abs(sum(s & nat_interval(N + 1, n), lambda i: a(i) * power(r, i))) <= e / 4 for n in nat) = by(auto, tail, n1, c2)
                            t4: abs(sum(s & nat_interval(N + 1, n), lambda i: a(i) * power(r, i))) <= e / 4 = by(auto, tt)
                            d1: sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i)) == sum(s & nat_interval(N + 1, n), lambda i: a(i) * power(r, i)) = by(arith, sp)
                            res: abs(sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))) <= e / 4 = by(d1, t4)
                    evi: any(all(implies(greater_eq(n, M2), abs(sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))) <= e / 4) for n in nat) for M2 in nat) = by(witness=N)
                    ev: eventually(lambda n: abs(sum(s & nat_interval(0, n), lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))) <= e / 4, sequentially) = by(L.eventually_sequentially, evi)
                    nt: ~trivial_limit(sequentially) = L.trivial_limit_sequentially
                    ub: abs(real_infsum(s, lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))) <= e / 4 = L.reallim_ubound(ad, nt, ev)
            near: all(implies(0 <= r and r <= 1, abs(real_infsum(s, lambda i: a(i) * power(r, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(r, i))) <= e / 4) for r in real) = auto
            fn: finite(nat_interval(0, N)) = L.finite_natseg
            fd: finite(s) or finite(nat_interval(0, N)) = by(taut, fn)
            fin: finite(s & nat_interval(0, N)) = by(L.finite_inter, fd)
            ci: real_continuous(lambda x: x, within(atreal(1), {z for z in real if z <= 1})) = L.real_continuous_within_id
            ti: tendsto_real(lambda x: x, 1, within(atreal(1), {z for z in real if z <= 1})) = by(L.real_continuous_within_tendsto, ci)
            for i in nat:
                pw: tendsto_real(lambda x: power(x, i), power(real(1), i), within(atreal(1), {z for z in real if z <= 1})) = L.reallim_pow(ti)
                lm: tendsto_real(lambda x: a(i) * power(x, i), a(i) * power(real(1), i), within(atreal(1), {z for z in real if z <= 1})) = L.reallim_lmul(pw)
            all_t: all(implies(i in s & nat_interval(0, N), tendsto_real(lambda x: a(i) * power(x, i), a(i) * power(real(1), i), within(atreal(1), {z for z in real if z <= 1}))) for i in nat) = auto
            tp: tendsto_real(lambda x: sum(s & nat_interval(0, N), lambda i: a(i) * power(x, i)), sum(s & nat_interval(0, N), lambda i: a(i) * power(real(1), i)), within(atreal(1), {z for z in real if z <= 1})) = by(L.reallim_sum, fin, all_t)
            tq: all(implies(0 < d, any(0 < dd and all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < dd, abs(sum(s & nat_interval(0, N), lambda i: a(i) * power(x, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(real(1), i))) < d))) for x in real) for dd in real)) for d in real) = by(L.reallim_withinreal, tp)
            wd: any(0 < dd and all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < dd, abs(sum(s & nat_interval(0, N), lambda i: a(i) * power(x, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(real(1), i))) < e / 4))) for x in real) for dd in real) = by(auto, tq, e4p)
            dd, hd = choose(wd)
            ddp: 0 < dd = L.conjD1(hd)
            dball: all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < dd, abs(sum(s & nat_interval(0, N), lambda i: a(i) * power(x, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(real(1), i))) < e / 4))) for x in real) = L.conjD2(hd)
            z1: 0 < 1 = by(arith)
            mp: 0 < min(dd, 1) = by(linarith, ddp, z1)
            one: 0 <= 1 and 1 <= 1 = by(arith)
            n1x: abs(real_infsum(s, lambda i: a(i) * power(real(1), i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(real(1), i))) <= e / 4 = by(auto, near, one)
            eqs: real_infsum(s, lambda i: a(i) * power(real(1), i)) == real_infsum(s, a) = by(f1)
            for x in real:
                if x in {z for z in real if z <= 1}:
                    if 0 < abs(x - 1):
                        if abs(x - 1) < min(dd, 1):
                            m2: abs(x - 1) < dd and abs(x - 1) < 1 = by(L.real_lt_min, auto)
                            m21: abs(x - 1) < dd = L.conjD1(m2)
                            m22: abs(x - 1) < 1 = L.conjD2(m2)
                            mc: (x in {z for z in real if z <= 1}) == (x <= 1) = L.member_collect
                            xle: x <= 1 = by(auto, mc, x in {z for z in real if z <= 1})
                            xx: 0 <= x and x <= 1 = by(arith, m22, xle)
                            k1: abs(real_infsum(s, lambda i: a(i) * power(x, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(x, i))) <= e / 4 = by(auto, near, xx)
                            k2: abs(sum(s & nat_interval(0, N), lambda i: a(i) * power(x, i)) - sum(s & nat_interval(0, N), lambda i: a(i) * power(real(1), i))) < e / 4 = by(auto, dball, m21)
                            k3: abs(real_infsum(s, lambda i: a(i) * power(x, i)) - real_infsum(s, a)) < e = by(arith, k1, k2, n1x, eqs, 0 < e)
            al: all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < min(dd, 1), abs(real_infsum(s, lambda i: a(i) * power(x, i)) - real_infsum(s, a)) < e))) for x in real) = auto
            cj: 0 < min(dd, 1) and all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < min(dd, 1), abs(real_infsum(s, lambda i: a(i) * power(x, i)) - real_infsum(s, a)) < e))) for x in real) = L.conjI(mp, al)
            out: any(0 < d and all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < d, abs(real_infsum(s, lambda i: a(i) * power(x, i)) - real_infsum(s, a)) < e))) for x in real) for d in real) = by(witness=min(dd, 1))
    c: all(implies(0 < e, any(0 < d and all(implies(x in {z for z in real if z <= 1}, implies(0 < abs(x - 1), implies(abs(x - 1) < d, abs(real_infsum(s, lambda i: a(i) * power(x, i)) - real_infsum(s, a)) < e))) for x in real) for d in real)) for e in real) = auto
    part2: tendsto_real(lambda r: real_infsum(s, lambda i: a(i) * power(r, i)), real_infsum(s, a), within(atreal(1), {z for z in real if z <= 1})) = by(L.reallim_withinreal, c)
    return L.conjI(part1, part2)


@theorem(theory="realanalysis")
def real_series_mul_unique(x: Fn[nat, real], y: Fn[nat, real], a: real, b: real, c: real):
    given(hx=real_sums(x, a, from_(0)), hy=real_sums(y, b, from_(0)), hz=real_sums(lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)), c, from_(0)))
    show(a * b == c)
    sx: real_summable(from_(0), x) = by(L.real_sums_summable, hx)
    sy: real_summable(from_(0), y) = by(L.real_sums_summable, hy)
    sz: real_summable(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))) = by(L.real_sums_summable, hz)
    ix: real_infsum(from_(0), x) == a = by(L.real_infsum_unique, hx)
    iy: real_infsum(from_(0), y) == b = by(L.real_infsum_unique, hy)
    iz: real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))) == c = by(L.real_infsum_unique, hz)
    ax: all(implies(abs(r) < 1, real_summable(from_(0), lambda i: x(i) * power(r, i))) for r in real) and tendsto_real(lambda r: real_infsum(from_(0), lambda i: x(i) * power(r, i)), real_infsum(from_(0), x), within(atreal(1), {z for z in real if z <= 1})) = L.real_abel_limit_theorem(sx)
    ay: all(implies(abs(r) < 1, real_summable(from_(0), lambda i: y(i) * power(r, i))) for r in real) and tendsto_real(lambda r: real_infsum(from_(0), lambda i: y(i) * power(r, i)), real_infsum(from_(0), y), within(atreal(1), {z for z in real if z <= 1})) = L.real_abel_limit_theorem(sy)
    az: all(implies(abs(r) < 1, real_summable(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(r, i))) for r in real) and tendsto_real(lambda r: real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(r, i)), real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))), within(atreal(1), {z for z in real if z <= 1})) = L.real_abel_limit_theorem(sz)
    ax1: all(implies(abs(r) < 1, real_summable(from_(0), lambda i: x(i) * power(r, i))) for r in real) = L.conjD1(ax)
    ax2: tendsto_real(lambda r: real_infsum(from_(0), lambda i: x(i) * power(r, i)), real_infsum(from_(0), x), within(atreal(1), {z for z in real if z <= 1})) = L.conjD2(ax)
    ay1: all(implies(abs(r) < 1, real_summable(from_(0), lambda i: y(i) * power(r, i))) for r in real) = L.conjD1(ay)
    ay2: tendsto_real(lambda r: real_infsum(from_(0), lambda i: y(i) * power(r, i)), real_infsum(from_(0), y), within(atreal(1), {z for z in real if z <= 1})) = L.conjD2(ay)
    az1: all(implies(abs(r) < 1, real_summable(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(r, i))) for r in real) = L.conjD1(az)
    az2: tendsto_real(lambda r: real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(r, i)), real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))), within(atreal(1), {z for z in real if z <= 1})) = L.conjD2(az)
    pr: tendsto_real(lambda r: real_infsum(from_(0), lambda i: x(i) * power(r, i)) * real_infsum(from_(0), lambda i: y(i) * power(r, i)), real_infsum(from_(0), x) * real_infsum(from_(0), y), within(atreal(1), {z for z in real if z <= 1})) = L.reallim_mul(ax2, ay2)
    df: tendsto_real(lambda r: real_infsum(from_(0), lambda i: x(i) * power(r, i)) * real_infsum(from_(0), lambda i: y(i) * power(r, i)) - real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(r, i)), real_infsum(from_(0), x) * real_infsum(from_(0), y) - real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))), within(atreal(1), {z for z in real if z <= 1})) = L.reallim_sub(pr, az2)
    d0: all(implies(0 < e, any(0 < d and all(implies(t in {z for z in real if z <= 1}, implies(0 < abs(t - 1), implies(abs(t - 1) < d, abs((real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)) - real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(t, i))) - (real_infsum(from_(0), x) * real_infsum(from_(0), y) - real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))))) < e))) for t in real) for d in real)) for e in real) = by(L.reallim_withinreal, df)
    for e in real:
        if 0 < e:
            wd: any(0 < d and all(implies(t in {z for z in real if z <= 1}, implies(0 < abs(t - 1), implies(abs(t - 1) < d, abs((real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)) - real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(t, i))) - (real_infsum(from_(0), x) * real_infsum(from_(0), y) - real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))))) < e))) for t in real) for d in real) = by(auto, d0, 0 < e)
            d, hd = choose(wd)
            dp: 0 < d = L.conjD1(hd)
            ball: all(implies(t in {z for z in real if z <= 1}, implies(0 < abs(t - 1), implies(abs(t - 1) < d, abs((real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)) - real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(t, i))) - (real_infsum(from_(0), x) * real_infsum(from_(0), y) - real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))))) < e))) for t in real) = L.conjD2(hd)
            h1: 0 < 1 = by(arith)
            mp: 0 < min(d, 1) = by(linarith, dp, h1)
            ba: min(d, 1) <= d and min(d, 1) <= 1 = by(arith)
            m1: min(d, 1) <= d = L.conjD1(ba)
            m2: min(d, 1) <= 1 = L.conjD2(ba)
            tex: any(t == 1 - min(d, 1) / 2 for t in real) = by(witness=1 - min(d, 1) / 2)
            t, ht = choose(tex)
            t0: 0 < t = by(arith, ht, m2, mp)
            t1: t < 1 = by(arith, ht, mp)
            tl: t <= 1 = by(arith, t1)
            ta: 0 < abs(t - 1) = by(arith, t1)
            tb: abs(t - 1) < d = by(arith, ht, m1, mp, t1)
            mc: (t in {z for z in real if z <= 1}) == (t <= 1) = L.member_collect
            tu: t in {z for z in real if z <= 1} = by(auto, mc, tl)
            tabs: abs(t) < 1 = by(arith, t0, t1)
            zex: any(w == (1 + t) / 2 for w in real) = by(witness=(1 + t) / 2)
            w, hw = choose(zex)
            wabs: abs(w) < 1 = by(arith, hw, t0, t1)
            tw: abs(t) < abs(w) = by(arith, hw, t0, t1)
            xw: real_summable(from_(0), lambda i: x(i) * power(w, i)) = by(auto, ax1, wabs)
            yw: real_summable(from_(0), lambda i: y(i) * power(w, i)) = by(auto, ay1, wabs)
            cx: real_summable(from_(0), lambda i: x(i) * power(w, i)) and abs(t) < abs(w) = L.conjI(xw, tw)
            cy: real_summable(from_(0), lambda i: y(i) * power(w, i)) and abs(t) < abs(w) = L.conjI(yw, tw)
            xa: real_summable(from_(0), lambda i: abs(x(i) * power(t, i))) = by(L.real_power_series_conv_imp_absconv, xw, tw)
            xs: real_summable(from_(0), lambda i: x(i) * power(t, i)) = by(auto, ax1, tabs)
            ys: real_summable(from_(0), lambda i: y(i) * power(t, i)) = by(auto, ay1, tabs)
            zs: real_summable(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(t, i)) = by(auto, az1, tabs)
            xr: real_sums(lambda i: x(i) * power(t, i), real_infsum(from_(0), lambda i: x(i) * power(t, i)), from_(0)) = by(L.real_sums_infsum, xs)
            yr: real_sums(lambda i: y(i) * power(t, i), real_infsum(from_(0), lambda i: y(i) * power(t, i)), from_(0)) = by(L.real_sums_infsum, ys)
            or1: real_summable(from_(0), lambda i: abs(x(i) * power(t, i))) or real_summable(from_(0), lambda i: abs(y(i) * power(t, i))) = by(taut, xa)
            prodr: real_sums(lambda n: sum(nat_interval(0, n), lambda i: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i))), real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)), from_(0)) = L.real_series_mul(xr, yr, or1, x=Fn[nat, real](lambda i: x(i) * power(t, i)), y=Fn[nat, real](lambda i: y(i) * power(t, i)))
            for n in nat:
                for i in nat:
                    if 0 <= i:
                        if i <= n:
                            si: i + (n - i) == n = by(arith, i <= n)
                            pa: power(t, i + (n - i)) == power(t, i) * power(t, n - i) = L.real_pow_add
                            pb: power(t, n) == power(t, i) * power(t, n - i) = by(si, pa)
                            q1: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i)) == (x(i) * y(n - i)) * (power(t, i) * power(t, n - i)) = by(arith)
                            q2: (x(i) * y(n - i)) * (power(t, i) * power(t, n - i)) == (x(i) * y(n - i)) * power(t, n) = by(pb)
                            q3: (x(i) * y(n - i)) * power(t, n) == power(t, n) * (x(i) * y(n - i)) = L.real_mult_comm
                            q: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i)) == power(t, n) * (x(i) * y(n - i)) = by(q1, q2, q3)
                qs: all(implies(0 <= i, implies(i <= n, (x(i) * power(t, i)) * (y(n - i) * power(t, n - i)) == power(t, n) * (x(i) * y(n - i)))) for i in nat) = auto
                e1: sum(nat_interval(0, n), lambda i: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i))) == sum(nat_interval(0, n), lambda i: power(t, n) * (x(i) * y(n - i))) = by(L.sum_eq_natseg, qs)
                e2: sum(nat_interval(0, n), lambda i: power(t, n) * (x(i) * y(n - i))) == power(t, n) * sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) = L.sum_lmul
                e3: power(t, n) * sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) == sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) * power(t, n) = L.real_mult_comm
                e4: sum(nat_interval(0, n), lambda i: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i))) == sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) * power(t, n) = by(e1, e2, e3)
            al: all(sum(nat_interval(0, n), lambda i: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i))) == sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) * power(t, n) for n in nat) = auto
            fe: (lambda n: sum(nat_interval(0, n), lambda i: (x(i) * power(t, i)) * (y(n - i) * power(t, n - i)))) == (lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) * power(t, n)) = by(L.extension, al)
            zr: real_sums(lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i)) * power(t, n), real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)), from_(0)) = by(fe, prodr)
            zi: real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(t, i)) == real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)) = by(L.real_infsum_unique, zr)
            v: abs((real_infsum(from_(0), lambda i: x(i) * power(t, i)) * real_infsum(from_(0), lambda i: y(i) * power(t, i)) - real_infsum(from_(0), lambda i: sum(nat_interval(0, i), lambda j: x(j) * y(i - j)) * power(t, i))) - (real_infsum(from_(0), x) * real_infsum(from_(0), y) - real_infsum(from_(0), lambda n: sum(nat_interval(0, n), lambda i: x(i) * y(n - i))))) < e = by(auto, ball, tu, ta, tb)
            sm: abs(a * b - c) < e = by(arith, v, zi, ix, iy, iz)
    sml: all(implies(0 < e, abs(a * b - c) < e) for e in real) = auto
    if ~(a * b == c):
        pos: 0 < abs(a * b - c) = by(arith, ~(a * b == c))
        bad: abs(a * b - c) < abs(a * b - c) = by(auto, sml, pos)
        no: false = by(arith, bad)
    return by(auto)


@theorem(theory="realanalysis")
def real_continuous_attains_inf_conj(f: Fn[real, real], s: Set[real]):
    given(h=real_compact(s) and ~(s == Set[real]()) and real_continuous_on(f, s))
    show(any(x in s and all(implies(y in s, f(x) <= f(y)) for y in real) for x in real))
    hk: real_compact(s) = by(auto, h)
    hn: ~(s == Set[real]()) = by(auto, h)
    hc: real_continuous_on(f, s) = by(auto, h)
    ik: real_compact(image(f, s)) = by(L.real_compact_continuous_image, hc, hk)
    cp: real_bounded(image(f, s)) and real_closed(image(f, s)) = by(L.real_compact_def, ik)
    bd: real_bounded(image(f, s)) = L.conjD1(cp)
    cl: real_closed(image(f, s)) = L.conjD2(cp)
    bb: any(all(implies(y in image(f, s), abs(y) <= B) for y in real) for B in real) = by(L.real_bounded_def, bd)
    B, hB = choose(bb)
    for x in real:
        if x in s:
            ri: f(x) == f(x) and x in s = auto
            ex: any(f(x) == f(x2) and x2 in s for x2 in real) = by(witness=x)
            im: f(x) in image(f, s) = by(L.in_image, ex)
    imall: all(implies(x in s, f(x) in image(f, s)) for x in real) = auto
    if ~any(x in s for x in real):
        nx: ~any(x in s for x in real) = auto
        allnot: all(~(x in s) for x in real) = by(L.not_exists, nx)
        for x in real:
            ne0: ~(x in s) = by(auto, allnot)
            em0: ~(x in Set[real]()) = L.member_empty
            iff: (x in s) == (x in Set[real]()) = by(taut, ne0, em0)
        alx: all((x in s) == (x in Set[real]()) for x in real) = auto
        se: s == Set[real]() = by(L.set_equal_iff, alx)
        no: false = by(taut, se, hn)
    x0: any(x in s for x in real) = auto
    x1, h1 = choose(x0)
    for b in real:
        mc: (b in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) == all(implies(x in s, b <= f(x)) for x in real) = L.member_collect
    mem: all((b in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) == all(implies(x in s, b <= f(x)) for x in real) for b in real) = auto
    for x in real:
        if x in s:
            im2: f(x) in image(f, s) = by(auto, imall)
            ab: abs(f(x)) <= B = by(auto, hB, im2)
            low: -B <= f(x) = by(arith, ab)
    lowB: all(implies(x in s, -B <= f(x)) for x in real) = auto
    inB: -B in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)} = by(auto, mem, lowB)
    if {b for b in real if all(implies(x in s, b <= f(x)) for x in real)} == Set[real]():
        e0: {b for b in real if all(implies(x in s, b <= f(x)) for x in real)} == Set[real]() = auto
        bad: -B in Set[real]() = by(e0, inB)
        nb: ~(-B in Set[real]()) = L.member_empty
        no2: false = by(taut, bad, nb)
    ne: ~({b for b in real if all(implies(x in s, b <= f(x)) for x in real)} == Set[real]()) = auto
    for y in real:
        if y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}:
            my1: (y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) == all(implies(x in s, y <= f(x)) for x in real) = by(auto, mem)
            yl: all(implies(x in s, y <= f(x)) for x in real) = by(my1, y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)})
            up: y <= f(x1) = by(auto, yl, h1)
    upper: all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= f(x1)) for y in real) = auto
    ub: any(all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= c) for y in real) for c in real) = by(witness=f(x1))
    pre: ~({b for b in real if all(implies(x in s, b <= f(x)) for x in real)} == Set[real]()) and any(all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= c) for y in real) for c in real) = L.conjI(ne, ub)
    sp: all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= sup({b for b in real if all(implies(x in s, b <= f(x)) for x in real)})) for y in real) and all(implies(all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= c) for y in real), sup({b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) <= c) for c in real) = by(L.sup_conj, pre)
    mex: any(m == sup({b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) for m in real) = by(witness=sup({b for b in real if all(implies(x in s, b <= f(x)) for x in real)}))
    m, hm = choose(mex)
    sp1: all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= sup({b for b in real if all(implies(x in s, b <= f(x)) for x in real)})) for y in real) = L.conjD1(sp)
    sp2: all(implies(all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= c) for y in real), sup({b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) <= c) for c in real) = L.conjD2(sp)
    s1: all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= m) for y in real) = by(auto, sp1, hm)
    s2: all(implies(all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= c) for y in real), m <= c) for c in real) = by(auto, sp2, hm)
    for x in real:
        if x in s:
            for y in real:
                if y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}:
                    my2: (y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}) == all(implies(x in s, y <= f(x)) for x in real) = by(auto, mem)
                    yl2: all(implies(x in s, y <= f(x)) for x in real) = by(my2, y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)})
                    q: y <= f(x) = by(auto, yl2, x in s)
            u: all(implies(y in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)}, y <= f(x)) for y in real) = auto
            le: m <= f(x) = by(auto, s2, u)
    mlow: all(implies(x in s, m <= f(x)) for x in real) = auto
    if ~(m in image(f, s)):
        op: real_open(diff(Set[real].univ, image(f, s))) = by(L.real_closed_def, cl)
        o1: all(implies(y in diff(Set[real].univ, image(f, s)), any(0 < d and all(implies(abs(z - y) < d, z in diff(Set[real].univ, image(f, s))) for z in real) for d in real)) for y in real) = by(L.real_open_def, op)
        uni: m in Set[real].univ = L.member_univ
        md: m in diff(Set[real].univ, image(f, s)) = by(L.member_diff, uni, ~(m in image(f, s)))
        dd: any(0 < d and all(implies(abs(z - m) < d, z in diff(Set[real].univ, image(f, s))) for z in real) for d in real) = by(auto, o1, md)
        d, hd = choose(dd)
        dp: 0 < d = L.conjD1(hd)
        ball: all(implies(abs(z - m) < d, z in diff(Set[real].univ, image(f, s))) for z in real) = L.conjD2(hd)
        for x in real:
            if x in s:
                lx: m <= f(x) = by(auto, mlow)
                if f(x) < m + d / 2:
                    nr: abs(f(x) - m) < d = by(arith, lx, f(x) < m + d / 2, dp)
                    o2: f(x) in diff(Set[real].univ, image(f, s)) = by(auto, ball, nr)
                    od: f(x) in Set[real].univ and ~(f(x) in image(f, s)) = by(L.member_diff, o2)
                    nim: ~(f(x) in image(f, s)) = L.conjD2(od)
                    im3: f(x) in image(f, s) = by(auto, imall)
                    no3: false = by(taut, nim, im3)
                ge: m + d / 2 <= f(x) = auto
        big: all(implies(x in s, m + d / 2 <= f(x)) for x in real) = auto
        inm: m + d / 2 in {b for b in real if all(implies(x in s, b <= f(x)) for x in real)} = by(auto, mem, big)
        c9: m + d / 2 <= m = by(auto, s1, inm)
        no4: false = by(arith, c9, dp)
    mi: m in image(f, s) = auto
    ex2: any(m == f(x) and x in s for x in real) = by(L.in_image, mi)
    x2, h2 = choose(ex2)
    e2: m == f(x2) = L.conjD1(h2)
    x2s: x2 in s = L.conjD2(h2)
    fin: all(implies(y in s, f(x2) <= f(y)) for y in real) = by(e2, mlow)
    both: x2 in s and all(implies(y in s, f(x2) <= f(y)) for y in real) = L.conjI(x2s, fin)
    return by(witness=x2)
