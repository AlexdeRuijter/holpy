# ruff: noqa: F821, F405
"""A total order on nat: an instance of the order library (compiled by the tests)."""

from __future__ import annotations
from holpy.logic.pyproof.orders import *  # noqa: F403
from holpy.logic.pyproof import nat, theorem  # noqa: F401

class NatLe(TotalOrder[nat]):
    le = less_eq
    def refl(x: nat):
        show(x <= x)
        assert x <= x, by(L.less_eq_refl)
    def trans(x: nat, y: nat, z: nat):
        given(h1=x <= y, h2=y <= z)
        show(x <= z)
        assert x <= z, by(L.less_eq_trans, h1, h2)
    def antisym(x: nat, y: nat):
        given(h1=x <= y, h2=y <= x)
        show(x == y)
        assert x == y, by(L.le_antisym, h1, h2)
    def total(x: nat, y: nat):
        show(x <= y or y <= x)
        assert x <= y or y <= x, by(L.le_cases)

@theorem(theory="nat")
def use_at_instance(a: nat, b: nat, c: nat, d: nat):
    given(h1=a <= b, h2=b <= c, h3=c <= d)
    show(a <= d)
    assert a <= d, by(NatLe.trans3, h1, h2, h3)
