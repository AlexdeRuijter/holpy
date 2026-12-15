# ruff: noqa: F821
"""Limit, sup and inf as relations: the uniqueness theorems, the registrations, the notation."""

from __future__ import annotations

from holpy.logic.pyproof import (L, by, given, register_inf, register_sup, show, theorem)


@theorem(theory="realset")
def has_sup_unique(s: Set[real], a: real, b: real):
    given(ha=has_sup(s, a), hb=has_sup(s, b))
    show(a == b)
    assert all((all(x <= c for x in s) == (a <= c)) for c in real), by(L.has_sup_def, ha)
    assert all((all(x <= c for x in s) == (b <= c)) for c in real), by(L.has_sup_def, hb)
    for x in s:
        assert x <= b, by(L.has_sup_ubound, hb)
    for x in s:
        assert x <= a, by(L.has_sup_ubound, ha)
    assert all(x <= b for x in s), by(auto, name="ub_b")
    assert all(x <= a for x in s), by(auto, name="ub_a")
    assert a <= b, by(auto)
    assert b <= a, by(auto)
    assert a == b, by(linarith)


@theorem(theory="realset")
def has_inf_unique(s: Set[real], a: real, b: real):
    given(ha=has_inf(s, a), hb=has_inf(s, b))
    show(a == b)
    assert all((all(c <= x for x in s) == (c <= a)) for c in real), by(L.has_inf_def, ha)
    assert all((all(c <= x for x in s) == (c <= b)) for c in real), by(L.has_inf_def, hb)
    for x in s:
        assert b <= x, by(L.has_inf_lbound, hb)
    for x in s:
        assert a <= x, by(L.has_inf_lbound, ha)
    assert all(b <= x for x in s), by(auto, name="lb_b")
    assert all(a <= x for x in s), by(auto, name="lb_a")
    assert b <= a, by(auto)
    assert a <= b, by(auto)
    assert a == b, by(linarith)


register_sup("real", "has_sup", "has_sup_unique")
register_inf("real", "has_inf", "has_inf_unique")


@theorem(theory="realset")
def sup_of_image_is_sup(S: Set[real], f: Fn[real, real], s: real):
    given(sup(f(x) for x in S) == s)
    show(has_sup({f(x) for x in S}, s))
    assert has_sup({f(x) for x in S}, s), by(auto)


@theorem(theory="realset")
def inf_notation(S: Set[real], s: real):
    given(inf(x for x in S) == s)
    show(has_inf(S, s))
    assert has_inf(S, s), by(auto)
