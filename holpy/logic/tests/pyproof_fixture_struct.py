# ruff: noqa: F821
"""A structure with an axiom, a definition and generic theorems (compiled by the tests)."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import L, Structure, by, show, theorem  # noqa: F401

T = TypeVar("T")


class IdemSemiring(Structure[T]):
    def add(x: T, y: T) -> T: ...
    def mul(x: T, y: T) -> T: ...
    zero: T

    __add__ = add

    def add_idem(x: T):
        show(add(x, x) == x)
        ...

    def add_comm(x: T, y: T):
        show(add(x, y) == add(y, x))
        ...

    def le(x: T, y: T) -> bool:
        return add(x, y) == y

    @theorem
    def add_idem_twice(x: T):
        show(add(add(x, x), x) == x)
        assert add(add(x, x), x) == add(x, x) == x, by(add_idem, add_idem)

    @theorem
    def le_refl(x: T):
        show(le(x, x))
        assert add(x, x) == x, by(add_idem)
        assert le(x, x), by(le_def)

    @theorem
    def plus_idem(x: T):
        show(x + x == x)
        assert x + x == x, by(add_idem)


class Dioid(IdemSemiring[T]):
    def mul_comm(x: T, y: T):
        show(mul(x, y) == mul(y, x))
        ...

    @theorem
    def inherited_axiom(x: T):
        show(add(x, x) == x)
        assert add(x, x) == x, by(add_idem)

    @theorem
    def inherited_theorem_and_own_axiom(x: T, y: T):
        show(add(add(x, x), x) == x)
        assert add(add(x, x), x) == x, by(add_idem_twice)

    @theorem
    def own_axiom(x: T, y: T):
        show(mul(x, y) == mul(y, x))
        assert mul(x, y) == mul(y, x), by(mul_comm)


class Lattice(IdemSemiring[T]):
    """A second child, to check that two children of one parent do not clash."""
    def top_axiom(x: T):
        show(add(x, zero) == x)
        ...


class Tricky(Dioid[T], Lattice[T]):
    """A diamond: IdemSemiring is shared."""
    @theorem
    def from_both(x: T):
        show(add(x, x) == x)
        assert add(x, x) == x, by(add_idem)
