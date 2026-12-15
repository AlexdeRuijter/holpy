# ruff: noqa: F821, F841
"""Recursive definitions that must be refused."""

from __future__ import annotations

from holpy.logic.pyproof import definition


@definition(theory="real")
def not_structural(n: nat) -> nat:
    match n:
        case 0:
            return 0
        case Suc(m):
            return not_structural(m + 1)


@definition(theory="real")
def whole_call(n: nat) -> nat:
    match n:
        case 0:
            return 0
        case Suc(m):
            return whole_call(n)


@definition(theory="real")
def missing_case(n: nat) -> nat:
    match n:
        case 0:
            return 0


@definition(theory="real")
def as_value(n: nat) -> nat:
    match n:
        case 0:
            return 0
        case Suc(m):
            return as_value


@definition(theory="real")
def uses_subject(n: nat) -> nat:
    match n:
        case 0:
            return 0
        case Suc(m):
            return n


@definition(theory="real")
def outside_match(n: nat) -> nat:
    return outside_match(n)


@definition(theory="real")
def fine_after(n: nat) -> nat:
    match n:
        case 0:
            return 1
        case Suc(m):
            return 2 * fine_after(m)
