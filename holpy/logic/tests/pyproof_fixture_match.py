# ruff: noqa: F821
"""Inductions by match and self-call, compiled as a module by the tests."""

from __future__ import annotations
from holpy.logic.pyproof import nat, theorem  # noqa: F401


@theorem(theory="nat")
def plus_zero(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            ih = plus_zero(m)
            assert m + 1 + 0 == m + 1, by(auto, ih)


@theorem(theory="nat")
def split_zero_or_suc(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            assert m + 1 + 0 == m + 1, by(auto)
