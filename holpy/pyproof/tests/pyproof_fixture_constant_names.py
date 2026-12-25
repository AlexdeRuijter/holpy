# ruff: noqa: F821
"""A definition with a parameter called ``zero``, which is also a constant."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, definition, show, theorem


@definition(theory="nat")
def neutral(zero: nat, n: nat) -> bool:
    return zero + n == n


@theorem(theory="nat")
def neutral_zero(n: nat):
    show(neutral(0, n))
    e: 0 + n == n = auto
    return by(L.neutral_def, e)
