# ruff: noqa: F821, F841
"""Hypotheses in the signature (``*, h: P``), the conclusion as ``-> P``, and facts passed
for hypotheses by keyword."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, given, linarith, show, theorem  # noqa: F401


@theorem(theory="real")
def lt_imp_le(x: real, y: real, *, h: x < y = auto) -> x <= y:
    return L.real_lt_imp_le(h)


@theorem(theory="real")
def old_style(x: real, y: real):
    given(h=x < y)
    show(x <= y)
    return L.real_lt_imp_le(h)


@theorem(theory="real")
def call_loose(a: real, b: real, *, ab: a < b) -> a <= b:
    return lt_imp_le(a, b)


@theorem(theory="real")
def call_explicit(a: real, b: real, *, ab: a < b) -> a <= b:
    return lt_imp_le(a, b, h=ab)


@theorem(theory="real")
def call_old_style_explicit(a: real, b: real, *, ab: a < b) -> a <= b:
    le = old_style(a, b, h=ab)
    return le


@theorem(theory="real")
def call_wrong_fact(a: real, b: real, *, ab: a < b, ba: b < a) -> a <= b:
    return lt_imp_le(a, b, h=ba)


@theorem(theory="real")
def call_missing(a: real, b: real) -> a <= b:
    le = lt_imp_le(a, b)
    return le


@theorem(theory="real")
def call_missing_in_return(a: real, b: real) -> a <= b:
    return lt_imp_le(a, b)


@theorem(theory="real")
def le_add_right(m: nat, n: nat, k: nat, *, h: m <= n) -> m <= n + k:
    match k:
        case 0:
            return by(linarith, h)
        case Suc(j):
            ih = le_add_right(m, n, j, h=h)
            return by(linarith, ih)
