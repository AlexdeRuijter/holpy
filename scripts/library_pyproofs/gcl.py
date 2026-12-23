# ruff: noqa: F821, F841
"""Proofs of ``gcl`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, given, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="gcl")
def scalar_of_nat_id(s: scalarValue):
    given(scalar_is_nat(s))
    show(NatV(scalar_of_nat(s)) == s)
    match s:
        case NatV(n):
            chain: NatV(scalar_of_nat(NatV(n))) == NatV(n) = by(L.scalar_of_nat_def_1)
        case BoolV(b):
            absurd: False == scalar_is_nat(BoolV(b)) = by(L.scalar_is_nat_def_2)
            return auto


@theorem(theory="gcl")
def scalar_of_bool_id(s: scalarValue):
    given(scalar_is_bool(s))
    show(BoolV(scalar_of_bool(s)) == s)
    match s:
        case NatV(n):
            absurd: False == scalar_is_bool(NatV(n)) = by(L.scalar_is_bool_def_1)
            return auto
        case BoolV(b):
            chain: BoolV(scalar_of_bool(BoolV(b))) == BoolV(b) = by(L.scalar_of_bool_def_2)
