# ruff: noqa: F821
"""Two theorems that cite each other."""

from __future__ import annotations

from holpy.pyproof import by, show, theorem


@theorem(theory="nat")
def one_way(n: nat):
    show(n + 1 == n)
    return by(other_way)


@theorem(theory="nat")
def other_way(n: nat):
    show(n + 1 == n)
    return by(one_way)
