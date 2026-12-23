"""Proofs in which every name is bound by an assignment or an import: ``ruff check --select F``
passes on this file without any ``noqa`` (see ``pyproof_natural_test.py``)."""

from __future__ import annotations

from holpy.pyproof import (Fn, L, auto, by, choose, given, linarith, nat, real, show, theorem)
from holpy.pyproof.library import Suc, has_limit


@theorem(theory="limits")
def limit_unique_n(f: Fn[nat, real], x: real, y: real):
    to_x, to_y = given(has_limit(f, x), has_limit(f, y))
    show(x == y)
    if x != y:
        apart: x - y != 0 = L.real_sub_0
        gap = abs(x - y)
        half: 0 < gap / 2 = linarith(L.real_abs_nz(apart))
        N1, near_x = choose(L.has_limit_D1(to_x, half))
        N2, near_y = choose(L.has_limit_D1(to_y, half))
        n = N1 + N2
        _: False = linarith(near_x(n), near_y(n))
    return auto


@theorem(theory="limits")
def limit_near_n(f: Fn[nat, real], x: real, e: real):
    lim, pos = given(has_limit(f, x), 0 < e)

    def near(n):
        """f(n) is within e of x."""
        return abs(f(n) - x) < e

    show(any(near(n) for n in nat))
    N, after = choose(L.has_limit_D1(lim, pos))
    return by(after(N), witness=N)


@theorem(theory="nat")
def double_n(n: nat):
    twice = n + n
    show(2 * n == twice)
    match n:
        case 0:
            _: 2 * 0 == twice = auto
        case Suc(m):
            ih = double_n(m)
            _: 2 * (m + 1) == twice = auto(ih)
