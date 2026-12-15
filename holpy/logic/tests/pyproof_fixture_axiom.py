# ruff: noqa: F821
"""An axiom (no proof intended) and theorems that use it."""

from __future__ import annotations

from holpy.logic.pyproof import axiom, by, given, show, theorem  # noqa: F401


@theorem(theory="realset")
def half_pos(x: real):
    given(0 < x)
    show(0 < x / 2)
    assert 0 < x / 2, by(axiom)


@theorem(theory="realset")
def uses_half(x: real):
    given(0 < x)
    show(0 < x / 2)
    assert 0 < x / 2, by(half_pos)


@theorem(theory="realset")
def uses_uses_half(x: real):
    given(0 < x)
    show(0 < x / 2)
    assert 0 < x / 2, by(uses_half)
