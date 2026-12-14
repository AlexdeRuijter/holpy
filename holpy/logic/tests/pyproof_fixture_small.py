# ruff: noqa: F821
"""One proved theorem over nat, for tests that tamper with the exported proof."""

from __future__ import annotations

from holpy.logic.pyproof import L, by, show, theorem


@theorem(theory="nat")
def plus_zero(n: nat):
    show(n + 0 == n)
    assert n + 0 == n, by(L.add_0_right)
