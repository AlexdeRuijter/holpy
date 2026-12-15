# ruff: noqa: F821
"""The order structures: Preorder, PartialOrder, TotalOrder (plain-Python proofs).

Import them into a module (`from holpy.logic.pyproof.orders import *`); `compile_module`
compiles the structures with the module that uses them.
"""

from __future__ import annotations
from typing import TypeVar
from holpy.logic.pyproof import L, Structure, by, given, show, theorem  # noqa: F401
T = TypeVar("T")

class Preorder(Structure[T]):
    def le(x: T, y: T) -> bool: ...
    __le__ = le
    def refl(x: T):
        show(x <= x)
        ...
    def trans(x: T, y: T, z: T):
        given(x <= y, y <= z)
        show(x <= z)
        ...
    @theorem
    def trans3(a: T, b: T, c: T, d: T):
        given(h1=a <= b, h2=b <= c, h3=c <= d)
        show(a <= d)
        assert a <= c, by(trans, h1, h2)
        assert a <= d, by(trans, h3)

class PartialOrder(Preorder[T]):
    def antisym(x: T, y: T):
        given(x <= y, y <= x)
        show(x == y)
        ...
    def lt(x: T, y: T) -> bool:
        return x <= y and x != y
    @theorem
    def sandwich(x: T, y: T):
        given(h1=x <= y, h2=y <= x)
        show(y == x)
        assert x == y, by(antisym, h1, h2)

class TotalOrder(PartialOrder[T]):
    def total(x: T, y: T):
        show(x <= y or y <= x)
        ...
    @theorem
    def uses_pre(a: T, b: T, c: T, d: T):
        given(h1=a <= b, h2=b <= c, h3=c <= d)
        show(a <= d)
        assert a <= d, by(trans3, h1, h2, h3)


__all__ = ["Preorder", "PartialOrder", "TotalOrder"]
