# ruff: noqa: F821
"""Fixture: a theorem used at chosen arguments as a named fact, `pm = other(u, v, j)`."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="nat")
def add_left_mono(a: nat, b: nat, c: nat):
    given(h=a <= b)
    show(c + a <= c + b)
    assert c + a <= c + b, by(L.le_add_lcancel, h)


@theorem(theory="nat")
def uses_module_theorem(u: nat, v: nat, j: nat):
    given(k=u <= v)
    show(j + u <= j + v)
    pm = add_left_mono(u, v, j)  # the premise u <= v is discharged by k
    assert j + u <= j + v, by(pm)


@theorem(theory="nat")
def uses_library_theorem(u: nat, v: nat):
    show(u + v == v + u)
    pm = L.add_comm(u, v)
    assert u + v == v + u, by(pm)


@theorem(theory="nat")
def keyword_arguments(u: nat, v: nat, j: nat):
    given(k=u <= v)
    show(j + u <= j + v)
    pm = add_left_mono(c=j, a=u, b=v)
    assert j + u <= j + v, by(pm)
