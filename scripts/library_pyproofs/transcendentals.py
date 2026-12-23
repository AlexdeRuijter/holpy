# ruff: noqa: F821
"""Proofs of the ``transcendentals`` helpers that connect ``infsum`` to ``real_sums``."""

from __future__ import annotations

from holpy.pyproof import L, by, given, show, theorem


@theorem(theory="transcendentals")
def real_sums_eventually(f: Fn[nat, real], l: real, s: Set[nat]):
    show(real_sums(f, l, s) == all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - l) < e, sequentially)) for e in real))
    assert real_sums(f, l, s) == all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - l) < e, sequentially)) for e in real), by(L.real_sums_def, L.tendsto_real_def)


@theorem(theory="transcendentals")
def infsum_unique(f: Fn[nat, real], l: real, s: Set[nat]):
    given(h=real_sums(f, l, s))
    show(infsum(s, f) == l)
    hl: all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - l) < e, sequentially)) for e in real) = by(L.real_sums_eventually, h)
    for x in real:
        if all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - x) < e, sequentially)) for e in real):
            hx: real_sums(f, x, s) = by(L.real_sums_eventually)
            assert x == l, by(L.real_series_unique, hx, h)
    hu: all(implies(all(implies(0 < e, eventually(lambda n: abs(sum(s & nat_interval(0, n), f) - x) < e, sequentially)) for e in real), x == l) for x in real) = by(auto)
    assert infsum(s, f) == l, by(L.infsum_def, L.the_equality, hl, hu)



@theorem(theory="transcendentals")
def real_exp_nz(x: real):
    show(~(exp(x) == 0))
    assert exp(x + -x) == exp(x) * exp(-x), by(L.real_exp_add)
    assert exp(x + -x) == exp(0), by(L.real_add_rinv)
    assert exp(0) == 1, by(L.real_exp_0)
    assert exp(x) * exp(-x) == 1, by(auto)
    assert real(0) < real(1), by(L.real_lt_01)
    assert ~(real(0) == real(1)), by(L.real_lt_neq)
    if exp(x) == 0:
        assert real(0) * exp(-x) == real(1), by(auto)
        assert real(0) * exp(-x) == real(0), by(L.real_mul_lzero)
        assert real(0) == real(1), by(auto)
        assert False, by(L.negE)
    assert ~(exp(x) == 0), by(L.negI)
