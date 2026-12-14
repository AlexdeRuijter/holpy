# ruff: noqa: F821
"""Functions as values: lambda, application, pointwise equality, operator sorts."""

from __future__ import annotations
from holpy.logic.pyproof import Fn, Sort, theorem  # noqa: F401


class Operator(Sort):
    """A map from a type to itself; the type is a parameter of the sort."""
    holpy_type = "'X => 'X"
    params = ("X",)
    type_params = ("X",)


class Monotone(Operator):
    def invariant(self: Monotone[X]):
        return all(all(self(a) <= self(b) for b in X if a <= b) for a in X)


@theorem(theory="real")
def monotone_apply(f: Monotone[real], x: real, y: real):
    given(x <= y)
    show(f(x) <= f(y))
    assert f(x) <= f(y), by(inv(f))


@theorem(theory="real")
def monotone_comp_apply(f: Monotone[real], g: Monotone[real], x: real, y: real):
    given(x <= y)
    show(f(g(x)) <= f(g(y)))
    assert g(x) <= g(y), by(inv(g))
    assert f(g(x)) <= f(g(y)), by(inv(f))


@theorem(theory="real")
def monotone_comp(f: Monotone[real], g: Monotone[real]):
    show(all(all(f(g(a)) <= f(g(b)) for b in real if a <= b) for a in real))
    for a in real:
        for b in real:
            if a <= b:
                assert g(a) <= g(b), by(inv(g))
                assert f(g(a)) <= f(g(b)), by(inv(f))


@theorem(theory="real")
def beta_step(f: Fn[real, real], g: Fn[real, real], x: real):
    show((lambda y: f(g(y)))(x) == f(g(x)))
    assert (lambda y: f(g(y)))(x) == f(g(x)), by(auto)


@theorem(theory="real")
def pointwise_comp(f: Operator[real], g: Operator[real], h: Operator[real]):
    given(hdef=all(h(x) == f(g(x)) for x in real))
    show(h == (lambda y: f(g(y))))
    for x in real:
        assert h(x) == f(g(x)) == (lambda y: f(g(y)))(x), by(hdef, auto)


@theorem(theory="real")
def pointwise_inline(f: Operator[real], g: Operator[real], h: Operator[real]):
    given(all(h(x) == f(g(x)) for x in real))
    show(h == (lambda y: f(g(y))))
    for x in real:
        assert h(x) == f(g(x)), by(all(h(x) == f(g(x)) for x in real))
        assert f(g(x)) == (lambda y: f(g(y)))(x), by(auto)
        assert h(x) == (lambda y: f(g(y)))(x), by(auto)
