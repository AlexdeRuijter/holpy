# ruff: noqa: F821
"""Proofs of the ``transcendentals`` theorems about the derivatives of exp, sin and cos."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="transcendentals")
def real_differentiable_on_exp(s: Set[real]):
    show(real_differentiable_on(exp, s))
    for x in real:
        if x in s:
            assert has_real_derivative(exp, exp(x), atreal(x)), by(L.has_real_derivative_exp)
            assert any(has_real_derivative(exp, f1, atreal(x)) for f1 in real), by(witness=exp(x))
            assert real_differentiable(exp, atreal(x)), by(L.real_differentiable_def)
            assert real_differentiable(exp, within(atreal(x), s)), by(L.real_differentiable_atreal_within)
            assert any(has_real_derivative(exp, f1, within(atreal(x), s)) for f1 in real), by(L.real_differentiable_def)
    assert all(implies(x in s, any(has_real_derivative(exp, f1, within(atreal(x), s)) for f1 in real)) for x in real), by(auto)
    assert real_differentiable_on(exp, s), by(L.real_differentiable_on_def)


@theorem(theory="transcendentals")
def real_differentiable_on_sin(s: Set[real]):
    show(real_differentiable_on(sin, s))
    for x in real:
        if x in s:
            assert has_real_derivative(sin, cos(x), atreal(x)), by(L.has_real_derivative_sin)
            assert any(has_real_derivative(sin, f1, atreal(x)) for f1 in real), by(witness=cos(x))
            assert real_differentiable(sin, atreal(x)), by(L.real_differentiable_def)
            assert real_differentiable(sin, within(atreal(x), s)), by(L.real_differentiable_atreal_within)
            assert any(has_real_derivative(sin, f1, within(atreal(x), s)) for f1 in real), by(L.real_differentiable_def)
    assert all(implies(x in s, any(has_real_derivative(sin, f1, within(atreal(x), s)) for f1 in real)) for x in real), by(auto)
    assert real_differentiable_on(sin, s), by(L.real_differentiable_on_def)


@theorem(theory="transcendentals")
def real_differentiable_on_cos(s: Set[real]):
    show(real_differentiable_on(cos, s))
    for x in real:
        if x in s:
            assert has_real_derivative(cos, -(sin(x)), atreal(x)), by(L.has_real_derivative_cos)
            assert any(has_real_derivative(cos, f1, atreal(x)) for f1 in real), by(witness=-(sin(x)))
            assert real_differentiable(cos, atreal(x)), by(L.real_differentiable_def)
            assert real_differentiable(cos, within(atreal(x), s)), by(L.real_differentiable_atreal_within)
            assert any(has_real_derivative(cos, f1, within(atreal(x), s)) for f1 in real), by(L.real_differentiable_def)
    assert all(implies(x in s, any(has_real_derivative(cos, f1, within(atreal(x), s)) for f1 in real)) for x in real), by(auto)
    assert real_differentiable_on(cos, s), by(L.real_differentiable_on_def)


@theorem(theory="transcendentals")
def real_derivative_sin_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_derivative(lambda x1: sin(f(x1)), x) == cos(f(x)) * real_derivative(f, x))
    assert any(has_real_derivative(f, f1, atreal(x)) for f1 in real), by(L.real_differentiable_def, hf, name="hf1")
    f1 = choose(hf1)
    assert has_real_derivative(sin, cos(f(x)), atreal(f(x))), by(L.has_real_derivative_sin)
    assert has_real_derivative(lambda x1: sin(f(x1)), cos(f(x)) * f1, atreal(x)), by(L.real_diff_chain_atreal)
    assert real_derivative(lambda x1: sin(f(x1)), x) == cos(f(x)) * f1, by(L.has_real_derivative_derivative)
    assert real_derivative(f, x) == f1, by(L.has_real_derivative_derivative)
    assert real_derivative(lambda x1: sin(f(x1)), x) == cos(f(x)) * real_derivative(f, x), by(auto)


@theorem(theory="transcendentals")
def real_derivative_cos_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_derivative(lambda x1: cos(f(x1)), x) == -(sin(f(x))) * real_derivative(f, x))
    assert any(has_real_derivative(f, f1, atreal(x)) for f1 in real), by(L.real_differentiable_def, hf, name="hf1")
    f1 = choose(hf1)
    assert has_real_derivative(cos, -(sin(f(x))), atreal(f(x))), by(L.has_real_derivative_cos)
    assert has_real_derivative(lambda x1: cos(f(x1)), -(sin(f(x))) * f1, atreal(x)), by(L.real_diff_chain_atreal)
    assert real_derivative(lambda x1: cos(f(x1)), x) == -(sin(f(x))) * f1, by(L.has_real_derivative_derivative)
    assert real_derivative(f, x) == f1, by(L.has_real_derivative_derivative)
    assert real_derivative(lambda x1: cos(f(x1)), x) == -(sin(f(x))) * real_derivative(f, x), by(auto)
