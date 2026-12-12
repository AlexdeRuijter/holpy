# ruff: noqa: F821
"""Structures that must be rejected, with informative errors (compiled by the tests)."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import Structure, by, show, theorem  # noqa: F401

T = TypeVar("T")


class NoDunder(Structure[T]):
    def add(x: T, y: T) -> T: ...

    def add_comm(x: T, y: T):
        show(add(x, y) == add(y, x))
        ...

    @theorem
    def uses_plus(x: T, y: T):
        show(x + y == y + x)
        assert x + y == y + x, by(add_comm)
