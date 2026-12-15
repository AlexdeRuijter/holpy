# ruff: noqa: F821
"""One theorem proved with the z3 oracle, for the by(z3) tests."""

from __future__ import annotations

from holpy.pyproof import by, given, show, theorem


@theorem(theory="real")
def square_mono(x: real, y: real):
    given(h1=x <= y, h2=0 <= x)
    show(x * x <= y * y)
    assert x * x <= y * y, by(z3, h1, h2)
