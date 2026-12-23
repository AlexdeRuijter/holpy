# ruff: noqa: F722, F821, F841
"""Proofs of ``card`` theorems.

``countable`` is an axiomatic constant (``def.ax`` in ``set``), so only a fact that follows
from the unproved statements about it can be proved here."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, show, theorem

a = TypeVar("a")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="card")
def countable_empty():
    show(countable(Set[a]()))
    fin: finite(Set[a]()) = L.finite_empty
    return L.finite_imp_countable
