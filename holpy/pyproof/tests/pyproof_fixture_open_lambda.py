"""A ``lambda`` whose variable is only passed to a polymorphic function."""
# ruff: noqa: F821, F841

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import Fn, chain, given, show, theorem

A = TypeVar("A")
B = TypeVar("B")


@theorem(theory="real")
def put(x: A, y: A, f: Fn[A, B]):
    h = given(x == y)
    show(f(x) == f(y))
    return chain((f(x) == f(y), h))


@theorem(theory="real")
def same_card(S: Set[nat], T: Set[nat]):
    h = given(S == T)
    show(card(S) == card(T))
    return put(h, f=lambda U: card(U))
