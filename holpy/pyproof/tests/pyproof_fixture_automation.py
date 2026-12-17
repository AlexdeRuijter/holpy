# ruff: noqa: F821
"""Small real theorems for the automation report (holpy.pyproof.basis)."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="real")
def le_from_lt(x: real, y: real):
    given(h=x < y)
    show(x <= y)
    assert x <= y, by(linarith)


@theorem(theory="real")
def le_from_lt_named(x: real, y: real):
    given(h=x < y)
    show(x <= y)
    assert x <= y, by(L.real_lt_imp_le, h)
