# ruff: noqa: F821, F841  (F841: a step that only states a fact is a local name in pyproof)
"""Proofs of ``realintegral`` theorems.

``real_fundamental_theorem_of_calculus_interior`` follows from
``real_fundamental_theorem_of_calculus``: a derivative at every point of the closed interval
is in particular a derivative within it, so the within-form hypothesis of the latter holds."""

from __future__ import annotations

from holpy.pyproof import Fn, L, by, given, show, theorem


@theorem(theory="realintegral")
def real_fundamental_theorem_of_calculus_interior(a: real, b: real, f: Fn[real, real], f1: Fn[real, real]):
    given(hab=a <= b, hc=real_continuous_on(f, real_closed_interval(a, b)),
          hd=all(has_real_derivative(f, f1(x), atreal(x)) for x in real_closed_interval(a, b)))
    show(has_real_integral(f1, f(b) - f(a), real_closed_interval(a, b)))
    for x in real_closed_interval(a, b):
        hx: has_real_derivative(f, f1(x), atreal(x)) = hd
        dw: has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b))) = \
            by(L.has_real_derivative_atreal_within, hx)
    assert has_real_integral(f1, f(b) - f(a), real_closed_interval(a, b)), \
        by(L.real_fundamental_theorem_of_calculus, hab)
