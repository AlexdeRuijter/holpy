# ruff: noqa: F821
"""Theorems with and without library assumptions, for the assumption report."""

from __future__ import annotations

from holpy.logic.pyproof import by, given, show, theorem


@theorem(theory="real")
def lin_step(x: real, y: real):
    given(x <= y)
    show(x <= y + 1)
    assert x <= y + 1, by(linarith)


@theorem(theory="real")
def twice(n: nat):
    show(n + n == 2 * n)
    assert n + n == 2 * n, by(auto)
