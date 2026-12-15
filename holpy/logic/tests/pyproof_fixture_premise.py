# ruff: noqa: F821
"""A premise of an induction that the search proves by linear arithmetic."""

from __future__ import annotations

from holpy.logic.pyproof import by, induct, show, theorem  # noqa: F401


@theorem(theory="real")
def plus_zero(n: nat):
    show(n + 0 == n)
    assert 0 + 0 == 0, by(auto)
    assert n + 0 == n, by(induct(n))
