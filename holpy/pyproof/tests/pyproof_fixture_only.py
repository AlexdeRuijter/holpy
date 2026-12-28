# ruff: noqa: F821
"""Theorems that cite each other, one of them wrong, for tests of ``check --only``."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, definition, given, show, theorem


@theorem(theory="nat")
def first(n: nat):
    show(n + 0 == n)
    return by(L.add_0_right)


@theorem(theory="nat")
def wrong(n: nat):
    show(n + 1 == n)
    return auto


@theorem(theory="nat")
def uses_wrong(n: nat):
    show(n + 1 + 0 == n)
    return by((first, wrong))


@definition(theory="nat")
def twice(n: nat) -> nat:
    return n + n


@theorem(theory="nat")
def twice_zero(n: nat):
    given(n == 0)
    show(twice(n) == n + n)
    return by(L.twice_def)


@theorem(theory="nat")
def last(n: nat):
    show(n + 0 + 0 == n)
    return by((first, first))
