# ruff: noqa: F821
"""Proofs of realseries theorems about real segments and convexity.

The endpoint lemmas unfold `closed_real_segment` through its defining equation, because
the `if` form of `closed_real_segment_interval` cannot be written in pyproof. The witness
is a difference `a - a` (resp. `a - a + 1`) so that the literal is a `real`.
"""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="realseries")
def ends_in_real_segment1(a: real, b: real):
    show(a in closed_real_segment(a, b))
    assert a == (1 - (a - a)) * a + (a - a) * b, by(ring)
    assert 0 <= a - a, by(linarith)
    assert a - a <= 1, by(linarith)
    assert a == (1 - (a - a)) * a + (a - a) * b and 0 <= a - a and a - a <= 1, by(auto)
    assert any(a == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real), by(witness=a - a)
    assert a in closed_real_segment(a, b), by(L.closed_real_segment_def, L.member_collect)


@theorem(theory="realseries")
def ends_in_real_segment2(a: real, b: real):
    show(b in closed_real_segment(a, b))
    assert b == (1 - (a - a + 1)) * a + (a - a + 1) * b, by(ring)
    assert 0 <= a - a + 1, by(linarith)
    assert a - a + 1 <= 1, by(linarith)
    assert b == (1 - (a - a + 1)) * a + (a - a + 1) * b and 0 <= a - a + 1 and a - a + 1 <= 1, by(auto)
    assert any(b == (1 - u) * a + u * b and 0 <= u and u <= 1 for u in real), by(witness=a - a + 1)
    assert b in closed_real_segment(a, b), by(L.closed_real_segment_def, L.member_collect)


@theorem(theory="realseries")
def real_convex_lmul(c: real, f: Fn[real, real], s: Set[real]):
    given(hc=0 <= c, hf=real_convex_on(f, s))
    show(real_convex_on(lambda x: c * f(x), s))
    # The unfolded definitions, with the nested hypotheses curried as in the stored form.
    fdef: real_convex_on(f, s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real) = L.real_convex_on_def
    gdef: real_convex_on(lambda x: c * f(x), s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, c * f(u * x + v * y) <= u * (c * f(x)) + v * (c * f(y))))))) for v in real) for u in real) for y in real) for x in real) = L.real_convex_on_def
    hall: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        assert f(u * x + v * y) <= u * f(x) + v * f(y), by(hall)
                                        assert c * f(u * x + v * y) <= c * (u * f(x) + v * f(y)), by(L.real_le_lmul)
                                        assert c * (u * f(x) + v * f(y)) == u * (c * f(x)) + v * (c * f(y)), by(ring)
                                        assert c * f(u * x + v * y) <= u * (c * f(x)) + v * (c * f(y)), by(auto)
    assert all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, c * f(u * x + v * y) <= u * (c * f(x)) + v * (c * f(y))))))) for v in real) for u in real) for y in real) for x in real), by(auto)
    assert real_convex_on(lambda x: c * f(x), s), by(auto)
