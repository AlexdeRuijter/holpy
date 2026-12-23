# ruff: noqa: F821
"""Proofs of ``trig_exp_log`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="trig_exp_log")
def exp_ge1(x: real):
    given(hx=0 <= x)
    show(1 <= exp(x))
    b: 1 + x <= exp(x) = L.real_exp_le_x
    return by(linarith, hx, b)
