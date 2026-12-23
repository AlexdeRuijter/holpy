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
def log_le_zero(x: real):
    given(hx=0 < x)
    show((log(x) <= 0) == (x <= 1))
    assert 0 < 1, by(linarith)
    assert log(1) == 0, by(L.log_1)
    if x <= 1:
        assert log(x) <= log(1), by(L.log_mono_le_imp, hx)
        assert log(x) <= 0, by(auto)
    if log(x) <= 0:
        assert log(x) <= log(1), by(auto)
        assert x <= 1, by(L.log_mono_le_rev, hx)
    assert (log(x) <= 0) == (x <= 1), by(L.iffI)


@theorem(theory="transcendentals")
def log_lt_zero(x: real):
    given(hx=0 < x)
    show((log(x) < 0) == (x < 1))
    assert 0 < 1, by(linarith)
    assert log(1) == 0, by(L.log_1)
    if x < 1:
        assert log(x) < log(1), by(L.log_mono_lt_imp, hx)
        assert log(x) < 0, by(auto)
    if log(x) < 0:
        assert log(x) < log(1), by(auto)
        assert x < 1, by(L.log_mono_lt_rev, hx)
    assert (log(x) < 0) == (x < 1), by(L.iffI)


@theorem(theory="transcendentals")
def reallim_log_over_n():
    show(tendsto_real(lambda n: log(of_nat(n)) / of_nat(n), 0, sequentially))
    for e in real:
        if 0 < e:
            assert 0 < e * e, by(L.real_lt_mul)
            assert 0 <= 4 / (e * e), by(L.real_ge_divide)
            assert any(4 / (e * e) + 1 < real(N) for N in nat), by(L.real_arch_lt, name="hN")
            N0 = choose(hN)
            for n in nat:
                if N0 <= n:
                    assert real(N0) <= real(n), by(L.real_of_nat_le)
                    assert 4 / (e * e) + 1 < real(n), by(linarith)
                    assert 1 <= real(n), by(linarith)
                    assert 0 < real(n), by(linarith)
                    assert 4 / (e * e) < real(n), by(linarith)
                    assert 4 < real(n) * (e * e), by(L.real_lt_ldiv_eq)
                    assert 0 <= log(real(n)), by(L.log_pos)
                    assert exp(log(real(n))) == real(n), by(L.exp_log)
                    assert 2 * (log(real(n)) / 2) == log(real(n)), by(ring)
                    hz: any(2 * z == log(real(n)) for z in real) = by(witness=log(real(n)) / 2)
                    z = choose(hz)
                    assert 0 <= z, by(linarith)
                    assert 0 < exp(z + z), by(L.real_exp_pos_lt)
                    assert log(exp(z + z)) == z + z, by(L.log_exp)
                    assert log(exp(z + z)) == log(real(n)), by(linarith, name="hlogeq")
                    assert (log(exp(z + z)) == log(real(n))) == (exp(z + z) == real(n)), by(L.log_inj, name="hlogiff")
                    assert exp(z + z) == real(n), by(L.eq_implies1, hlogiff, hlogeq)
                    assert exp(z + z) == exp(z) * exp(z), by(L.real_exp_add)
                    assert 1 + z <= exp(z), by(L.real_exp_le_x)
                    assert (1 + z) * (1 + z) <= exp(z) * exp(z), by(L.real_le_mul2)
                    assert (1 + z) * (1 + z) == 1 + 2 * z + z * z, by(ring)
                    assert z * z <= real(n), by(linarith)
                    if e * real(n) <= log(real(n)):
                        assert 0 <= e * real(n), by(L.real_le_mul)
                        assert e * real(n) <= 2 * z, by(linarith)
                        assert 0 <= 2 * z, by(linarith)
                        assert (e * real(n)) * (e * real(n)) <= (2 * z) * (2 * z), by(L.real_le_mul2)
                        assert (2 * z) * (2 * z) == 4 * (z * z), by(ring)
                        assert 0 < real(n) * (real(n) * (e * e) - 4), by(L.real_lt_mul)
                        assert log(real(n)) < e * real(n), by(linarith)
                    else:
                        assert log(real(n)) < e * real(n), by(L.real_not_leq)
                    assert log(real(n)) / real(n) < e, by(L.real_lt_ldiv_eq)
                    assert log(real(n)) / real(n) >= 0, by(L.real_ge_divide)
                    assert abs(log(real(n)) / real(n) - 0) < e, by(auto)
            assert any(all(abs(log(of_nat(n)) / of_nat(n) - 0) < e for n in nat if N <= n) for N in nat), by(witness=N0)
    assert tendsto_real(lambda n: log(of_nat(n)) / of_nat(n), 0, sequentially), by(L.reallim_sequentially)
