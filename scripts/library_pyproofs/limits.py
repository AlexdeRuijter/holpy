"""Proofs of the ``limits`` theorems: ε/N arguments with ``N1 + N2`` past both thresholds."""

from __future__ import annotations

from holpy.pyproof import (Fn, L, auto, by, choose, given, linarith, nat, real, show,
                           theorem)
from holpy.pyproof.library import has_limit


@theorem(theory="limits")
def has_limit_D2(f: Fn[nat, real], x: real, e: real):
    lim, pos = given(has_limit(f, x), 0 < e)
    show(any(abs(f(n) - x) < e for n in nat))
    N, near = choose(L.has_limit_D1(lim, pos))
    return by(near(N), witness=N)


@theorem(theory="limits")
def has_limit_unique(f: Fn[nat, real], x: real, y: real):
    to_x, to_y = given(has_limit(f, x), has_limit(f, y))
    show(x == y)
    if x != y:  # then f(n) is within half the gap of both x and y, for a large n
        apart: x - y != 0 = L.real_sub_0
        half: 0 < abs(x - y) / 2 = linarith(L.real_abs_nz(apart))
        N1, near_x = choose(L.has_limit_D1(to_x, half))
        N2, near_y = choose(L.has_limit_D1(to_y, half))
        n = N1 + N2
        _: False = linarith(near_x(n), near_y(n))
    return auto


@theorem(theory="limits")
def has_limit_add(f: Fn[nat, real], g: Fn[nat, real], x: real, y: real):
    f_lim, g_lim = given(has_limit(f, x), has_limit(g, y))
    show(has_limit(lambda n: f(n) + g(n), x + y))
    for e in real:
        if 0 < e:
            half: 0 < e / 2 = linarith
            N1, f_near = choose(L.has_limit_D1(f_lim, half))
            N2, g_near = choose(L.has_limit_D1(g_lim, half))

            def near(n):
                return abs(f(n) + g(n) - (x + y)) < e

            for n in nat:
                if N1 + N2 <= n:
                    _: near(n) = linarith(f_near(n), g_near(n))
            _: any(all(near(n) for n in nat if N <= n) for N in nat) = by(witness=N1 + N2)
    return L.has_limit_def
