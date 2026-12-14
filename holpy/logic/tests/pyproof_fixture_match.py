# ruff: noqa: F821
"""Inductions by match and self-call, compiled as a module by the tests."""

from __future__ import annotations
from holpy.logic.pyproof import nat, theorem  # noqa: F401


@theorem(theory="real")
def plus_zero(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            ih = plus_zero(m)
            assert m + 1 + 0 == m + 1, by(auto, ih)


@theorem(theory="real")
def split_zero_or_suc(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            assert m + 1 + 0 == m + 1, by(auto)


@theorem(theory="real")
def plus_zero_strong(n: nat):
    show(n + 0 == n)
    decreasing(n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            ih = plus_zero_strong(m)
            assert m + 1 + 0 == m + 1, by(auto, ih)


@theorem(theory="real")
def carries_the_assumption(n: nat, k: nat):
    given(h=k <= n)
    show(k <= n + 1)
    match n:
        case 0:
            assert k <= 0 + 1, by(linarith, h)
        case Suc(m):
            assert k <= m + 1 + 1, by(linarith, h)


@theorem(theory="real")
def by_induct_rule(n: nat):
    show(n + 0 == n)
    assert 0 + 0 == 0, by(auto)
    for m in nat:
        if m + 0 == m:
            assert m + 1 + 0 == m + 1, by(auto)
    assert n + 0 == n, by(induct(n))
