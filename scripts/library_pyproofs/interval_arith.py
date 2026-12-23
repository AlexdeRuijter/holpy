# ruff: noqa: F821
"""Proofs of ``interval_arith`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem  # noqa: F401

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []
