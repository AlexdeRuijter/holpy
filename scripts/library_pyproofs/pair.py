# ruff: noqa: F722, F821, F841
"""Proofs of ``pair`` theorems."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, auto, by, show, theorem

a = TypeVar("a")
b = TypeVar("b")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="pair")
def pair_eta(p: "('a, 'b) prod"):
    show(Pair(pair_fst(p), pair_snd(p)) == p)
    match p:
        case Pair(x, y):
            f: pair_fst(Pair(x, y)) == x = L.pair_fst_def_1
            s: pair_snd(Pair(x, y)) == y = L.pair_snd_def_1
            return by((f, s))


@theorem(theory="pair")
def pair_eq(a1: a, b1: b, c: a, d: b):
    show((Pair(a1, b1) == Pair(c, d)) == ((a1 == c) & (b1 == d)))
    if Pair(a1, b1) == Pair(c, d):
        both: (a1 == c) & (b1 == d) = L.prod_Pair_inject
    if (a1 == c) & (b1 == d):
        e1: a1 == c = auto
        e2: b1 == d = auto
        e: Pair(a1, b1) == Pair(c, d) = by((e1, e2))
    return auto

