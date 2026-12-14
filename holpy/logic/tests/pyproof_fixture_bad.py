# ruff: noqa: F821
"""Items that must be refused with a clear message."""

from __future__ import annotations

from holpy.logic.pyproof import definition, show, theorem


@definition(theory="nat")
def loop(n: nat) -> nat:
    return loop(n) + 1


@definition(theory="nat")
def no_result(n: nat):
    return n


@definition(theory="nat")
def two_statements(n: nat) -> nat:
    m = n
    return m


@theorem(theory="nat")
def mult_comm(m: nat, n: nat):
    """Same name as a library theorem."""
    show(m * n == n * m)
    ...


@theorem(theory="nat")
def fine(n: nat):
    show(n + 0 == n)
    ...
