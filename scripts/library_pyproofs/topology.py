# ruff: noqa: F722, F821, F841
"""Proofs of ``topology`` theorems."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, given, show, theorem

a = TypeVar("a")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="topology")
def open_union(S: "'a topology", U: Set[a], V: Set[a]):
    given(hS=is_topology(S), hU=open_in(S, U), hV=open_in(S, V))
    show(open_in(S, U | V))
    laws = L.is_topology_def(hS)
    union: all(implies(open_in(S, A), implies(open_in(S, B), open_in(S, A | B))) for A in type(U) for B in type(U)) = L.conjD1
    return union
