# ruff: noqa: F821
"""A module of one definition and three theorems over ``nat`` (compiled by the tests)."""

from __future__ import annotations

from holpy.logic.pyproof import L, by, definition, show, theorem


@definition(theory="nat")
def double(n: nat) -> nat:
    """Twice a number."""
    return n + n


@theorem(theory="nat")
def double_zero():
    show(double(0) == 0)
    assert double(0) == 0 + 0 == 0, by(L.double_def, L.add_0_right)


@theorem(theory="nat")
def double_is_twice(n: nat):
    show(double(n) == 2 * n)
    assert double(n) == n + n == 2 * n, by(L.double_def, L.mult_2)


@theorem(theory="nat")
def double_double(n: nat):
    """Cites the second theorem and the definition."""
    show(double(double(n)) == (n + n) + (n + n))
    assert double(double(n)) == double(n) + double(n) == 2 * n + 2 * n == (n + n) + (n + n), \
        by(L.double_def, double_is_twice, L.mult_2)
