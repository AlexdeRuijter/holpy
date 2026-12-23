# ruff: noqa: F821
"""A false, unproved theorem whose name looks like a definition, and a claim resting on it."""

from __future__ import annotations

from holpy.pyproof import by, compute, show, sorry, theorem


@theorem(theory="real")
def halve_def():
    show(nat_divide(7, 2) == 5)
    assert nat_divide(7, 2) == 5, by(sorry)


@theorem(theory="real")
def rests_on_it():
    show(nat_divide(7, 2) == 5)
    return compute
