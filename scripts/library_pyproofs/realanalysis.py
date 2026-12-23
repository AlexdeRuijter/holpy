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


# Limits and continuity: the quotient, power and absolute value rules, and the uniform comparison
# test. ``within`` limits at a point need to know that the limit point of the net is that point
# (or that the net is trivial), which is the first helper.

from holpy.kernel.type import RealType, TFun, TVar  # noqa: E402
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
