# ruff: noqa: F821
"""Concrete instances of structures (compiled by the tests)."""

from __future__ import annotations

from typing import TypeVar

from holpy.logic.pyproof import Structure, by, show, theorem  # noqa: F401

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

    @theorem
    def twice(x: T):
        show(add(add(x, x), x) == x)
        assert add(add(x, x), x) == add(x, x) == x, by(add_idem, add_idem)


class BoolOrAnd(IdemSemiring[bool]):
    add = disj
    mul = conj
    zero = false

    def add_idem(x: bool):
        show(disj(x, x) == x)
        assert disj(x, x) == x, by(L.disj_same_atom)

    def add_comm(x: bool, y: bool):
        show(disj(x, y) == disj(y, x))
        assert disj(x, y) == disj(y, x), by(L.disj_comm)


class Dioid(IdemSemiring[T]):
    def mul_comm(x: T, y: T):
        show(mul(x, y) == mul(y, x))
        ...


class BoolDioid(Dioid[bool]):
    add = disj
    mul = conj
    zero = false

    def add_idem(x: bool):
        show(x | x == x)
        assert x | x == x, by(L.disj_same_atom)

    def add_comm(x: bool, y: bool):
        show(x | y == y | x)
        assert x | y == y | x, by(L.disj_comm)

    def mul_comm(x: bool, y: bool):
        show(x & y == y & x)
        assert x & y == y & x, by(L.conj_comm)


class ReusingDioid(Dioid[bool], BoolOrAnd):
    """Takes the operations and the proofs of add_idem/add_comm from BoolOrAnd."""

    def mul_comm(x: bool, y: bool):
        show(x & y == y & x)
        assert x & y == y & x, by(L.conj_comm)

    @theorem
    def mul_comm_again(x: bool, y: bool):
        show(x & y == y & x)
        assert x & y == y & x, by(mul_comm)


@theorem
def uses_specialised(x: bool):
    show((x | x) | x == x)
    assert (x | x) | x == x, by(BoolOrAnd.twice)


@theorem
def uses_underscore_spelling(x: bool):
    show((x | x) | x == x)
    assert (x | x) | x == x, by(ReusingDioid_twice)
