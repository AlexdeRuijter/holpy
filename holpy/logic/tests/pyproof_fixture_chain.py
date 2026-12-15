# ruff: noqa: F821
"""Deep chains and a diamond of structures, with `and`/`or`/`not` (compiled by the tests)."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import Structure, by, given, show, theorem  # noqa: F401

T = TypeVar("T")


class Preorder(Structure[T]):
    def le(x: T, y: T) -> bool: ...

    def refl(x: T):
        show(le(x, x))
        ...


class PartialOrder(Preorder[T]):
    def antisym(x: T, y: T):
        given(le(x, y), le(y, x))
        show(x == y)
        ...


class TotalOrder(PartialOrder[T]):
    def total(x: T, y: T):
        show(le(x, y) or le(y, x))
        ...


class WellOrder(TotalOrder[T]):
    def nonneg(x: T):
        show(not (le(x, x) and not le(x, x)))
        ...

    @theorem
    def at_depth_four(x: T):
        show(le(x, x))
        assert le(x, x), by(refl)

    @theorem
    def uses_each_level(x: T, y: T):
        given(h1=le(x, y), h2=le(y, x))
        show(y == x)
        assert x == y, by(antisym, h1, h2)


class Semilattice(PartialOrder[T]):
    def top(x: T):
        show(le(x, x))
        ...


class Lattice(TotalOrder[T], Semilattice[T]):
    """Preorder and PartialOrder are reached by two paths."""
    @theorem
    def diamond(x: T):
        show(le(x, x))
        assert le(x, x), by(refl)
