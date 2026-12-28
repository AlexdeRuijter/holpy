# ruff: noqa: F821, F841
"""Proofs of ``sat`` theorems: the rules that proof replay matches by their form."""

from __future__ import annotations

from holpy.pyproof import auto, by, implies, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="sat")
def encode_conj(l: bool, r1: bool, r2: bool):
    show((l == (r1 & r2)) == ((~l | r1) & ((~l | r2) & (~r1 | (~r2 | l)))))
    return auto


@theorem(theory="sat")
def encode_disj(l: bool, r1: bool, r2: bool):
    show((l == (r1 | r2)) == ((~l | (r1 | r2)) & ((~r1 | l) & (~r2 | l))))
    return auto


@theorem(theory="sat")
def encode_imp(l: bool, r1: bool, r2: bool):
    show((l == implies(r1, r2)) == ((~l | (~r1 | r2)) & ((r1 | l) & (~r2 | l))))
    return auto


@theorem(theory="sat")
def encode_eq(l: bool, r1: bool, r2: bool):
    show((l == (r1 == r2)) == ((~l | (~r1 | r2)) & ((~l | (r1 | ~r2)) & ((l | (~r1 | ~r2)) & (l | (r1 | r2))))))
    return by(blast)


@theorem(theory="sat")
def encode_not(l: bool, r: bool):
    show((l == ~r) == ((l | r) & (~l | ~r)))
    return auto
