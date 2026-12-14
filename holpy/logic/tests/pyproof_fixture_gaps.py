# ruff: noqa: F821
"""A module with gaps of every kind and theorems that rest on them (compiled by the tests)."""

from __future__ import annotations

from holpy.logic.pyproof import L, by, definition, show, sorry, theorem


@definition(theory="nat")
def triple(n: nat) -> nat:
    return n + n + n


@theorem(theory="nat")
def early_cites_late(n: nat):
    """Cites a theorem defined further down: it is compiled first, on demand."""
    show(n * 1 + 0 == n)
    assert n * 1 + 0 == n * 1 == n, by(late_proved, L.mult_1_right)


@theorem(theory="nat")
def late_proved(n: nat):
    show(n + 0 == n)
    assert n + 0 == n, by(L.add_0_right)


@theorem(theory="nat")
def target_only(n: nat):
    show(triple(n) == 3 * n)
    ...


@theorem(theory="nat")
def with_sorry(n: nat):
    show(n * 1 == n)
    assert n * 1 == n, by(sorry)


@theorem(theory="nat")
def rests_only(n: nat):
    """No gap of its own, but it cites an unproved theorem."""
    show(triple(n) == 3 * n)
    assert triple(n) == 3 * n, by(target_only)
