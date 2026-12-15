# ruff: noqa: F821
"""A recursive definition by match, its equations cited, and an induction about it."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import by, definition, show, theorem

A = TypeVar("A")


@definition(theory="real")
def funpow(f: Fn[A, A], n: nat, x: A) -> A:
    match n:
        case 0:
            return x
        case Suc(m):
            return f(funpow(f, m, x))


@theorem(theory="real")
def funpow_zero(f: Fn[A, A], x: A):
    show(funpow(f, 0, x) == x)
    assert funpow(f, 0, x) == x, by(funpow_def_1)


@theorem(theory="real")
def funpow_add_one(f: Fn[A, A], n: nat, x: A):
    show(funpow(f, n + 1, x) == funpow(f, n, f(x)))
    match n:
        case 0:
            assert (funpow(f, 0 + 1, x) == f(funpow(f, 0, x)) == f(x)
                    == funpow(f, 0, f(x))), by(funpow_def_2, funpow_def_1, funpow_def_1)
        case Suc(m):
            ih = funpow_add_one(f, m, x)
            assert (funpow(f, m + 1 + 1, x) == f(funpow(f, m + 1, x))
                    == f(funpow(f, m, f(x))) == funpow(f, m + 1, f(x))), by(funpow_def_2, ih, funpow_def_2)
