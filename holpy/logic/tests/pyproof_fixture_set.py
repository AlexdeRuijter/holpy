# ruff: noqa: F821
"""Facts of the library theory ``set`` re-proved in plain Python (compiled by the tests)."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import L, by, choose, given, show, theorem

T = TypeVar("T")
U = TypeVar("U")


@theorem(theory="set")
def my_subset_trans(A: Set[T], B: Set[T], C: Set[T]):
    given(A <= B, B <= C)
    show(A <= C)
    for x in A:
        assert x in B, by(L.subsetE)
        assert x in C, by(L.subsetE)
    assert A <= C, by(L.subsetI)


@theorem(theory="set")
def my_subset_antisym(A: Set[T], B: Set[T]):
    given(A <= B, B <= A)
    show(A == B)
    for x in A:
        assert x in B, by(L.subsetE)
    for y in B:
        assert y in A, by(L.subsetE)
    assert A == B, by(L.subset_antisym)


@theorem(theory="set")
def my_image_subset(f: Fn[T, U], s: Set[T], t: Set[T]):
    given(s <= t)
    show({f(x) for x in s} <= {f(x) for x in t})
    for y in {f(x) for x in s}:
        assert any((y == f(x)) & (x in s) for x in T), by(L.in_image, name="h")
        k = choose(h)
        assert y == f(k), by(L.conjD1)
        assert k in s, by(L.conjD2)
        assert k in t, by(L.subsetE)
        assert (y == f(k)) & (k in t), by(L.conjI)
        assert any((y == f(x)) & (x in t) for x in T), by(witness=k)
        assert y in {f(x) for x in t}, by(L.in_image)
    assert {f(x) for x in s} <= {f(x) for x in t}, by(L.subsetI)


@theorem(theory="set")
def my_subset_diff(s: Set[T], t: Set[T]):
    show(s - t <= s)
    for x in s - t:
        assert (x in s) & ~(x in t), by(L.member_diff)
        assert x in s, by(L.conjD1)
    assert s - t <= s, by(L.subsetI)
