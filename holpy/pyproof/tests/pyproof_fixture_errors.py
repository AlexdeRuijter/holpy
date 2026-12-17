# ruff: noqa: F821
"""A proof that fails, for the tests of how errors are reported."""

from __future__ import annotations

from holpy.pyproof import L, given, show, theorem


@theorem(theory="real")
def wrong_half(x: real, y: real):
    given(h=(x < y) & (y < x))
    show(x < y)
    b: x < y = L.conjD2(h)
    return b
