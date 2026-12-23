# ruff: noqa: F821
"""Concrete values defined in a module and evaluated with ``by(compute)``."""

from __future__ import annotations

from holpy.pyproof import by, compute, definition, show, theorem


@definition
def weight(i: nat, j: nat) -> real:
    return real(i) / 2 if i < j else -(real(j) / 3)


@definition
def row_max(i: nat) -> real:
    return max(max(weight(i, 0), weight(i, 1)), weight(i, 2))


@theorem(theory="sums")
def weights_bounded():
    show(all(weight(i, j) <= 1 for i in range(3) for j in range(3)))
    return compute


@theorem(theory="sums")
def row_one():
    show(row_max(1) == real(1) / 2)
    assert row_max(1) == real(1) / 2, by(compute)
