# ruff: noqa: F821, F841
"""Steps written as bindings (``k: P = reason``, ``k = L.lemma(h)``, ``return reason``)."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, choose, given, linarith, show, theorem  # noqa: F401


@theorem(theory="real")
def real_le_lt_b(x: real, y: real):
    show((x <= y) == ((x < y) | (x == y)))
    if x <= y:
        if x == y:
            fwd: (x < y) | (x == y) = L.disjI2
        else:
            lt = L.real_lt_le(L.conjI(x <= y, ~(x == y)))
            fwd: (x < y) | (x == y) = L.disjI1(lt)
    if (x < y) | (x == y):
        if x < y:
            le_lt = L.conjD1(L.real_lt_le(x < y))
        if x == y:
            le_eq: x == y <= y = by(x == y, L.real_le_refl)
        back = L.disjE(le_lt, le_eq)
    return L.iffI(fwd, back)


@theorem(theory="limits")
def has_limit_D2_b(f: Fn[nat, real], x: real, e: real):
    given(hl=has_limit(f, x), he=0 < e)
    show(any(abs(f(n) - x) < e for n in nat))
    ev: any(all(abs(f(n) - x) < e for n in nat if N <= n) for N in nat) = L.has_limit_D1(hl, he)
    N = choose(ev)
    refl = L.less_eq_refl(N)
    near: abs(f(N) - x) < e = auto
    return by(witness=N)


@theorem(theory="limits")
def has_limit_add_b(f: Fn[nat, real], g: Fn[nat, real], x: real, y: real):
    given(hf=has_limit(f, x), hg=has_limit(g, y))
    show(has_limit(lambda n: f(n) + g(n), x + y))
    for e in real:
        if 0 < e:
            half: 0 < e / 2 = linarith
            ef: any(all(abs(f(n) - x) < e / 2 for n in nat if N <= n)
                    for N in nat) = L.has_limit_D1(hf)
            eg: any(all(abs(g(n) - y) < e / 2 for n in nat if N <= n)
                    for N in nat) = L.has_limit_D1(hg)
            N1 = choose(ef)
            N2 = choose(eg)
            for n in nat:
                if N1 + N2 <= n:
                    a1 = L.le_add(N1, N2)
                    a2: N2 <= N2 + N1 == N1 + N2 = by(L.le_add, L.add_comm)
                    b1: N1 <= n = L.less_eq_trans
                    b2: N2 <= n = L.less_eq_trans
                    df: abs(f(n) - x) < e / 2 = auto
                    dg: abs(g(n) - y) < e / 2 = auto
                    _: abs(f(n) + g(n) - (x + y)) < e = linarith
            _: any(all(abs(f(n) + g(n) - (x + y)) < e for n in nat if N <= n)
                   for N in nat) = by(witness=N1 + N2)
    return L.has_limit_def


@theorem(theory="nat")
def add_zero_b(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            return L.nat_plus_def_1
        case Suc(m):
            ih = add_zero_b(m)
            step: (m + 1) + 0 == (m + 0) + 1 == m + 1 = by(auto, ih)
            return step
