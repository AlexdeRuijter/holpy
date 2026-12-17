# ruff: noqa: F821
"""Proofs of the ``realderivative`` theorems: derivative rules (sum, chain rule, transform)."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem


@theorem(theory="realderivative")
def real_derivative_add(f: Fn[real, real], g: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), hg=real_differentiable(g, atreal(x)))
    show(real_derivative(lambda x1: f(x1) + g(x1), x) == real_derivative(f, x) + real_derivative(g, x))
    assert any(has_real_derivative(f, f1, atreal(x)) for f1 in real), by(L.real_differentiable_def, hf, name="hf1")
    f1 = choose(hf1)
    assert any(has_real_derivative(g, g1, atreal(x)) for g1 in real), by(L.real_differentiable_def, hg, name="hg1")
    g1 = choose(hg1)
    assert has_real_derivative(lambda x1: f(x1) + g(x1), f1 + g1, atreal(x)), by(L.has_real_derivative_add)
    assert real_derivative(lambda x1: f(x1) + g(x1), x) == f1 + g1, by(L.has_real_derivative_derivative)
    assert real_derivative(f, x) == f1, by(L.has_real_derivative_derivative)
    assert real_derivative(g, x) == g1, by(L.has_real_derivative_derivative)
    assert real_derivative(lambda x1: f(x1) + g(x1), x) == real_derivative(f, x) + real_derivative(g, x), by(auto)
