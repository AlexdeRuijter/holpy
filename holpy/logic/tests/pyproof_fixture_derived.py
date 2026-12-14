# ruff: noqa: F821
"""A derived instance: the order of an idempotent semiring (compiled by the tests)."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import Structure, by, given, show, theorem  # noqa: F401

T = TypeVar("T")


class IdemSemiring(Structure[T]):
    def add(x: T, y: T) -> T: ...
    def mul(x: T, y: T) -> T: ...
    zero: T

    def add_idem(x: T):
        show(add(x, x) == x)
        ...

    def add_comm(x: T, y: T):
        show(add(x, y) == add(y, x))
        ...

    def add_assoc(x: T, y: T, z: T):
        show(add(add(x, y), z) == add(x, add(y, z)))
        ...

    def le(x: T, y: T) -> bool:
        return add(x, y) == y


class PartialOrder(Structure[T]):
    def le(x: T, y: T) -> bool: ...

    def refl(x: T):
        show(le(x, x))
        ...

    def antisym(x: T, y: T):
        given(le(x, y), le(y, x))
        show(x == y)
        ...

    def trans(x: T, y: T, z: T):
        given(le(x, y), le(y, z))
        show(le(x, z))
        ...

    @theorem
    def le_refl_again(x: T):
        show(le(x, x))
        assert le(x, x), by(refl)


class IdemSemiringOrder(PartialOrder[T], of=IdemSemiring[T]):
    le = of.le

    def refl(x: T):
        show(le(x, x))
        assert add(x, x) == x, by(add_idem)
        assert le(x, x), by(le_def)

    def antisym(x: T, y: T):
        given(le(x, y), le(y, x))
        show(x == y)
        assert add(x, y) == y, by(le_def, name="h1")
        assert add(y, x) == x, by(le_def, name="h2")
        assert x == add(y, x) == add(x, y) == y, by(h2, add_comm, h1)

    def trans(x: T, y: T, z: T):
        given(le(x, y), le(y, z))
        show(le(x, z))
        assert add(x, y) == y, by(le_def, name="h1")
        assert add(y, z) == z, by(le_def, name="h2")
        assert add(x, z) == add(x, add(y, z)) == add(add(x, y), z) == add(y, z) == z, \
            by(h2, add_assoc, h1, h2)
        assert le(x, z), by(le_def)


class BoolOrAnd(IdemSemiring[bool]):
    add = disj
    mul = conj
    zero = false

    def add_idem(x: bool):
        show(x | x == x)
        assert x | x == x, by(L.disj_same_atom)

    def add_comm(x: bool, y: bool):
        show(x | y == y | x)
        assert x | y == y | x, by(L.disj_comm)

    def add_assoc(x: bool, y: bool, z: bool):
        show((x | y) | z == x | (y | z))
        assert (x | y) | z == x | (y | z), by(L.disj_assoc_eq)


class BoolOrder(IdemSemiringOrder, of=BoolOrAnd):
    pass
