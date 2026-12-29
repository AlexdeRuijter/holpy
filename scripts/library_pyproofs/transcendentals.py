# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``transcendentals`` theorems: the helpers that connect ``infsum`` to ``real_sums``,
and facts about exp, sin, cos, pi, log and the inverse trigonometric functions."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem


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


@theorem(theory="transcendentals")
def sin_at_zero():
    show(sin(0) == 0)
    zs: real_sums(lambda i: IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(real(0), i) / of_nat(fact(i)), sin(0), from_(0)) = L.sin_type_sums
    s1: IF(even(nat(0)), 0, power(real(-1), nat_divide(nat(0) - 1, 2))) == 0 = L.sin_coeff_0
    return by(L.exp_type_at_zero, zs, s1)


@theorem(theory="transcendentals")
def cos_at_zero_one():
    show(cos(0) == 1)
    zc: real_sums(
        lambda i: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(real(0), i) / of_nat(fact(i)), cos(0), from_(0)
    ) = L.cos_type_sums
    c1: IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == 1 = L.cos_coeff_0
    return by(L.exp_type_at_zero, zc, c1)


@theorem(theory="transcendentals")
def sin_cont_on(s: Set[real]):
    show(real_continuous_on(sin, s))
    assert real_continuous_on(sin, s) == all(implies(x in s, real_continuous(sin, within(atreal(x), s))) for x in real), by(L.real_continuous_on_eq_continuous_within)
    for x in real:
        if x in s:
            dx: has_real_derivative(sin, cos(x), atreal(x)) = L.has_real_derivative_sin
            cx: real_continuous(sin, atreal(x)) = L.has_real_derivative_imp_continuous_atreal
            assert real_continuous(sin, within(atreal(x), s)), by(L.real_continuous_atreal_withinreal)
    assert all(implies(x in s, real_continuous(sin, within(atreal(x), s))) for x in real), by(auto)
    assert real_continuous_on(sin, s), by(L.real_continuous_on_eq_continuous_within)


@theorem(theory="transcendentals")
def cos_cont_on(s: Set[real]):
    show(real_continuous_on(cos, s))
    assert real_continuous_on(cos, s) == all(implies(x in s, real_continuous(cos, within(atreal(x), s))) for x in real), by(L.real_continuous_on_eq_continuous_within)
    for x in real:
        if x in s:
            dx: has_real_derivative(cos, -(sin(x)), atreal(x)) = L.has_real_derivative_cos
            cx: real_continuous(cos, atreal(x)) = L.has_real_derivative_imp_continuous_atreal
            assert real_continuous(cos, within(atreal(x), s)), by(L.real_continuous_atreal_withinreal)
    assert all(implies(x in s, real_continuous(cos, within(atreal(x), s))) for x in real), by(auto)
    assert real_continuous_on(cos, s), by(L.real_continuous_on_eq_continuous_within)


@theorem(theory="transcendentals")
def cos_haszero():
    show(any(0 < x and cos(x) == 0 for x in real))
    nt: any(0 < x and ~(cos(x) == 1) for x in real) = L.cos_nontrivial
    x1 = choose(nt)
    x1pos: 0 < x1 = L.conjD1
    x1ne: ~(cos(x1) == 1) = L.conjD2
    x1ub: cos(x1) <= 1 = L.cos_ubound
    x1lt: cos(x1) < 1 = by(L.real_lt_le, x1ub, x1ne)
    ng: any(cos(power(2, n) * x1) < 0 for n in nat) = by(L.cos_goesnegative_lemma)
    n = choose(ng)
    hn: cos(power(2, n) * x1) < 0
    wabs: 0 <= abs(power(2, n) * x1) = L.real_abs_pos
    wcos: cos(abs(power(2, n) * x1)) == cos(power(2, n) * x1) = L.cos_abs
    wneg: cos(abs(power(2, n) * x1)) < 0 = by(linarith, wcos, hn)
    wle: cos(abs(power(2, n) * x1)) <= 0 = by(linarith, wneg)
    cos0: cos(0) == 1 = L.cos_at_zero_one
    c00: 0 <= cos(0) = by(linarith, cos0)
    wcont: real_continuous_on(cos, real_closed_interval(0, abs(power(2, n) * x1))) = L.cos_cont_on
    ivt: any(x in real_closed_interval(0, abs(power(2, n) * x1)) and cos(x) == 0 for x in real) = by(L.real_ivt_decreasing)
    xz = choose(ivt)
    xin: xz in real_closed_interval(0, abs(power(2, n) * x1)) = L.conjD1
    xeq: cos(xz) == 0 = L.conjD2
    xr: xz in {p for p in real if 0 <= p and p <= abs(power(2, n) * x1)} = by(L.real_closed_interval_def, xin)
    xc: 0 <= xz and xz <= abs(power(2, n) * x1) = by(L.member_collect, xr)
    xle: 0 <= xz = L.conjD1
    if xz == 0:
        h0z: xz == 0
        xz0: cos(0) == cos(xz) == 0 = by(h0z, xeq)
        xpos: 0 < xz = by(linarith, xz0, cos0)
    else:
        hnz: ~(xz == 0)
        hnz2: ~(0 == xz) = by(L.eq_sym_eq, hnz)
        xpos: 0 < xz = by(L.real_lt_le, xle, hnz2)
    xfin: 0 < xz and cos(xz) == 0 = by(L.conjI, xpos, xeq)
    assert any(0 < x and cos(x) == 0 for x in real), by(witness=xz)


@theorem(theory="transcendentals")
def sin_haszero_minimal():
    show(any(0 < p and sin(p) == 0 and all(implies(0 < x, implies(x < p, ~(sin(x) == 0))) for x in real) for p in real))
    x0ex: any(0 < x and sin(x) == 0 for x in real) = L.sin_haszero
    x0 = choose(x0ex)
    x0pos: 0 < x0 = L.conjD1
    x0z: sin(x0) == 0 = L.conjD2
    x0c: 0 < x0 and sin(x0) == 0 = by(L.conjI, x0pos, x0z)
    x0S: x0 in {x for x in real if 0 < x and sin(x) == 0} = by(L.member_collect, x0c)
    nsx: any(0 < x1 and all(implies(0 < y, implies(y <= x1, 0 < sin(y))) for y in real) for x1 in real) = L.sin_nearzero
    x1 = choose(nsx)
    x1pos: 0 < x1 = L.conjD1
    near1: all(implies(0 < y, implies(y <= x1, 0 < sin(y))) for y in real) = L.conjD2
    if {x for x in real if 0 < x and sin(x) == 0} == set():
        hE: {x for x in real if 0 < x and sin(x) == 0} == set()
        hsub: {x for x in real if 0 < x and sin(x) == 0} <= set() = by(L.subset_refl, hE)
        x0E = L.subsetE(hsub, x0S)
        hf: false = by(L.member_empty_simp, x0E)
    neS: ~({x for x in real if 0 < x and sin(x) == 0} == set()) = by(L.negI, hf)
    for x in real:
        if x in {x for x in real if 0 < x and sin(x) == 0}:
            xS2: x in {x for x in real if 0 < x and sin(x) == 0}
            xcs: 0 < x and sin(x) == 0 = by(L.member_collect, xS2)
            xpp: 0 < x = L.conjD1
            xnn: 0 <= x = by(linarith, xpp)
    lbS: all(implies(x in {x for x in real if 0 < x and sin(x) == 0}, 0 <= x) for x in real) = by(auto)
    lbw: any(all(implies(x in {x for x in real if 0 < x and sin(x) == 0}, b <= x) for x in real) for b in real) = by(witness=0)
    nelb: ~({x for x in real if 0 < x and sin(x) == 0} == set()) and any(all(implies(x in {x for x in real if 0 < x and sin(x) == 0}, b <= x) for x in real) for b in real) = by(L.conjI, neS, lbw)
    ex: any(has_inf({x for x in real if 0 < x and sin(x) == 0}, l) for l in real) = by(L.inf_exists, nelb)
    p = choose(ex)
    hp: has_inf({x for x in real if 0 < x and sin(x) == 0}, p)
    if x1 <= p:
        lowp: x1 <= p
    else:
        hnl: ~(x1 <= p)
        hlt: p < x1 = by(L.real_not_leq, hnl)
        apz: any(z in {x for x in real if 0 < x and sin(x) == 0} and z < x1 for z in real) = by(L.has_inf_approach, hp, hlt)
        z = choose(apz)
        zin: z in {x for x in real if 0 < x and sin(x) == 0} = L.conjD1
        zlt: z < x1 = L.conjD2
        zc3: 0 < z and sin(z) == 0 = by(L.member_collect, zin)
        zp: 0 < z = L.conjD1
        zz: sin(z) == 0 = L.conjD2
        zle: z <= x1 = by(linarith, zlt)
        zpos: 0 < sin(z) = by(near1)
        lowp: x1 <= p = by(linarith, zpos, zz)
    pos: 0 < p = by(linarith, x1pos, lowp)
    dsp: has_real_derivative(sin, cos(p), atreal(p)) = L.has_real_derivative_sin
    cpc: real_continuous(sin, atreal(p)) = L.has_real_derivative_imp_continuous_atreal
    cep: all(implies(0 < e, any(0 < d and all(implies(abs(x2 - p) < d, abs(sin(x2) - sin(p)) < e) for x2 in real) for d in real)) for e in real) = by(L.real_continuous_atreal1, cpc)
    if abs(sin(p)) == 0:
        hab: abs(sin(p)) == 0
        hsp: sin(p) == 0 = by(L.real_abs_zero, hab)
    else:
        hnab: ~(abs(sin(p)) == 0)
        apos0: 0 <= abs(sin(p)) = L.real_abs_pos
        hnab2: ~(0 == abs(sin(p))) = by(L.eq_sym_eq, hnab)
        apc: 0 <= abs(sin(p)) and ~(0 == abs(sin(p))) = by(L.conjI, apos0, hnab2)
        apos: 0 < abs(sin(p)) = by(L.real_lt_le, apc)
        dd: any(0 < d and all(implies(abs(x2 - p) < d, abs(sin(x2) - sin(p)) < abs(sin(p))) for x2 in real) for d in real) = by(cep, apos)
        d2 = choose(dd)
        d2pos: 0 < d2 = L.conjD1
        d2all: all(implies(abs(x2 - p) < d2, abs(sin(x2) - sin(p)) < abs(sin(p))) for x2 in real) = L.conjD2
        plt: p < p + d2 = by(linarith, d2pos)
        apz2: any(z2 in {x for x in real if 0 < x and sin(x) == 0} and z2 < p + d2 for z2 in real) = by(L.has_inf_approach, hp, plt)
        z2 = choose(apz2)
        z2in: z2 in {x for x in real if 0 < x and sin(x) == 0} = L.conjD1
        z2lt: z2 < p + d2 = L.conjD2
        z2c3: 0 < z2 and sin(z2) == 0 = by(L.member_collect, z2in)
        z2sin: sin(z2) == 0 = L.conjD2
        z2ge: p <= z2 = by(L.has_inf_lbound, hp, z2in)
        zab_lo: -d2 < z2 - p = by(linarith, z2ge, d2pos)
        zab_hi: z2 - p < d2 = by(linarith, z2lt)
        zab: -d2 < z2 - p and z2 - p < d2 = by(L.conjI, zab_lo, zab_hi)
        zabs: abs(z2 - p) < d2 = by(L.real_abs_lt, zab)
        zall: abs(sin(z2) - sin(p)) < abs(sin(p)) = by(d2all)
        zs2: abs(sin(z2) - sin(p)) == abs(0 - sin(p)) == abs(sin(p)) = by(z2sin, (L.real_zero_minus, L.real_abs_neg))
        hsp: sin(p) == 0 = by(linarith, zall, zs2)
    for x in real:
        if 0 < x:
            xpx: 0 < x
            if x < p:
                xlt: x < p
                if sin(x) == 0:
                    xsx: sin(x) == 0
                    xcc: 0 < x and sin(x) == 0 = by(L.conjI, xpx, xsx)
                    xS: x in {x for x in real if 0 < x and sin(x) == 0} = by(L.member_collect, xcc)
                    xge: p <= x = by(L.has_inf_lbound, hp, xS)
                    xlt2: x < x = by(linarith, xge, xlt)
                    xcj: x <= x and ~(x == x) = by(L.real_lt_le, xlt2)
                    xne: ~(x == x) = L.conjD2
                    rx: x == x = L.eq_refl
                    hfalse: false = by(L.negE, xne, rx)
                nzx: ~(sin(x) == 0) = by(L.negI, hfalse)
    hall: all(implies(0 < x, implies(x < p, ~(sin(x) == 0))) for x in real) = by(auto)
    sz: sin(p) == 0 and all(implies(0 < x, implies(x < p, ~(sin(x) == 0))) for x in real) = by(L.conjI, hsp, hall)
    pfin: 0 < p and (sin(p) == 0 and all(implies(0 < x, implies(x < p, ~(sin(x) == 0))) for x in real)) = by(L.conjI, pos, sz)
    assert any(0 < p and (sin(p) == 0 and all(implies(0 < x, implies(x < p, ~(sin(x) == 0))) for x in real)) for p in real), by(witness=p)


@theorem(theory="transcendentals")
def sin_pos_pi(x: real):
    given(h1=0 < x, h2=x < pi)
    show(0 < sin(x))
    pw: 0 < pi and (sin(pi) == 0 and all(implies(0 < z, implies(z < pi, ~(sin(z) == 0))) for z in real)) = L.pi_works
    pipos: 0 < pi = L.conjD1
    pw2: sin(pi) == 0 and all(implies(0 < z, implies(z < pi, ~(sin(z) == 0))) for z in real) = L.conjD2
    mpi: all(implies(0 < z, implies(z < pi, ~(sin(z) == 0))) for z in real) = L.conjD2
    ns: any(0 < x1 and all(implies(0 < y, implies(y <= x1, 0 < sin(y))) for y in real) for x1 in real) = L.sin_nearzero
    x1 = choose(ns)
    x1pos: 0 < x1 = L.conjD1
    near1: all(implies(0 < y, implies(y <= x1, 0 < sin(y))) for y in real) = L.conjD2
    mpos: 0 < min(x1, x) = by(linarith, x1pos, h1)
    mle1: min(x1, x) <= x1 = by(linarith)
    mle2: min(x1, x) <= x = by(linarith)
    mnear: 0 < sin(min(x1, x)) = by(near1)
    mnear2: 0 <= sin(min(x1, x)) = by(linarith, mnear)
    tot: sin(x) <= 0 or 0 <= sin(x) = L.real_le_total
    if sin(x) <= 0:
        sx: sin(x) <= 0
        sinc: real_continuous_on(sin, real_closed_interval(min(x1, x), x)) = L.sin_cont_on
        ivt: any(c in real_closed_interval(min(x1, x), x) and sin(c) == 0 for c in real) = by(L.real_ivt_decreasing)
        cc = choose(ivt)
        cin: cc in real_closed_interval(min(x1, x), x) = L.conjD1
        csin: sin(cc) == 0 = L.conjD2
        cr: cc in {p for p in real if min(x1, x) <= p and p <= x} = by(L.real_closed_interval_def, cin)
        ccb: min(x1, x) <= cc and cc <= x = by(L.member_collect, cr)
        ccl: min(x1, x) <= cc = L.conjD1
        ccu: cc <= x = L.conjD2
        cpos: 0 < cc = by(linarith, ccl, mpos)
        ccpi: cc < pi = by(linarith, ccu, h2)
        nzc: ~(sin(cc) == 0) = by(mpi)
        hbad: false = by(L.negE, nzc, csin)
        return by(L.falseE, hbad)
    elif 0 <= sin(x):
        hz: 0 <= sin(x)
        nzx: ~(sin(x) == 0) = by(mpi)
        hnz2: ~(0 == sin(x)) = by(L.eq_sym_eq, nzx)
        hc2: 0 <= sin(x) and ~(0 == sin(x)) = by(L.conjI, hz, hnz2)
        return by(L.real_lt_le, hc2)


@theorem(theory="transcendentals")
def cos_pos_pi2(x: real):
    given(h1=0 < x, h2=x < pi / 2)
    show(0 < cos(x))
    pipos: 0 < pi = L.pi_pos
    sc: cos(pi / 2 - (pi / 2 - x)) == sin(pi / 2 - x) = L.sin_cos
    e1: pi / 2 - (pi / 2 - x) == x = by(ring)
    cx: cos(x) == cos(pi / 2 - (pi / 2 - x)) == sin(pi / 2 - x) = by(e1, sc)
    hA: 0 < pi / 2 - x = by(linarith, h2, pipos)
    hB: pi / 2 - x < pi = by(linarith, h1, pipos)
    sp: 0 < sin(pi / 2 - x) = L.sin_pos_pi
    assert 0 < cos(x), by(linarith, cx, sp)


@theorem(theory="transcendentals")
def sin_total_pos(y: real):
    given(h1=0 <= y, h2=y <= 1)
    show(any(0 <= x and (x <= pi / 2 and sin(x) == y) for x in real))
    pipos: 0 < pi = L.pi_pos
    hpi2: 0 <= pi / 2 = by(linarith, pipos)
    s0: sin(0) == 0 = L.sin_at_zero
    sp2: sin(pi / 2) == 1 = L.real_sin_pi2
    sc: real_continuous_on(sin, real_closed_interval(0, pi / 2)) = L.sin_cont_on
    sa: sin(0) <= y = by(linarith, s0, h1)
    sb: y <= sin(pi / 2) = by(linarith, sp2, h2)
    ivt: any(x in real_closed_interval(0, pi / 2) and sin(x) == y for x in real) = by(L.real_ivt_increasing)
    xv = choose(ivt)
    xf: xv in real_closed_interval(0, pi / 2) and sin(xv) == y
    xin: xv in real_closed_interval(0, pi / 2) = L.conjD1
    xsin: sin(xv) == y = L.conjD2
    xr: xv in {p for p in real if 0 <= p and p <= pi / 2} = by(L.real_closed_interval_def, xin)
    xc: 0 <= xv and xv <= pi / 2 = by(L.member_collect, xr)
    xcu: xv <= pi / 2 = L.conjD2 
    xcl: 0 <= xv = L.conjD1
    xfin2: xv <= pi / 2 and sin(xv) == y = by(L.conjI, xcu, xsin)
    xfin: 0 <= xv and (xv <= pi / 2 and sin(xv) == y) = by(L.conjI, xcl, xfin2)
    assert any(0 <= x and (x <= pi / 2 and sin(x) == y) for x in real), by(witness=xv)


@theorem(theory="transcendentals")
def cos_asn(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(cos(asn(x)) == sqrt(1 - power(x, 2)))
    assert -(pi / 2) <= asn(x) and asn(x) <= pi / 2, by(L.asn_bounds, h1, h2)
    assert -(pi / 2) <= asn(x), by(auto, name="lo")
    assert asn(x) <= pi / 2, by(auto, name="hi")
    assert 0 <= cos(asn(x)), by(L.cos_pos_pi_le, lo, hi)
    assert sin(asn(x)) == x, by(L.sin_asn, h1, h2)
    assert power(cos(asn(x)), 2) == 1 - power(sin(asn(x)), 2), by(L.sin_circle3)
    assert power(sin(asn(x)), 2) == power(x, 2), by(auto, name="hsq")
    assert power(cos(asn(x)), 2) == 1 - power(x, 2), by(auto)
    assert sqrt(1 - power(x, 2)) == cos(asn(x)), by(L.sqrt_unique)


@theorem(theory="transcendentals")
def cos_acs(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show(cos(acs(y)) == y)
    assert -(pi / 2) <= asn(y) and asn(y) <= pi / 2, by(L.asn_bounds, h1, h2)
    assert -(pi / 2) <= asn(y), by(auto, name="lo")
    assert asn(y) <= pi / 2, by(auto, name="hi")
    assert sin(asn(y)) == y, by(L.sin_asn, h1, h2)
    assert cos(pi / 2 - asn(y)) == sin(asn(y)), by(L.sin_cos)
    assert cos(pi / 2 - asn(y)) == y, by(auto)
    assert 0 <= pi / 2 - asn(y), by(auto, name="w0")
    assert pi / 2 - asn(y) <= pi, by(auto, name="w1")
    for x in real:
        if 0 <= x and x <= pi and cos(x) == y:
            assert 0 <= x, by(auto)
            assert x <= pi, by(auto)
            assert cos(x) == cos(pi / 2 - asn(y)), by(auto)
            assert x == pi / 2 - asn(y), by(L.cos_inj_pi, w0, w1)
    assert acs(y) == pi / 2 - asn(y), by(L.acs_def, L.the_equality)
    assert cos(acs(y)) == y, by(auto)


@theorem(theory="transcendentals")
def acs_bounds(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show(0 <= acs(y) and acs(y) <= pi)
    assert -(pi / 2) <= asn(y) and asn(y) <= pi / 2, by(L.asn_bounds, h1, h2)
    assert -(pi / 2) <= asn(y), by(auto, name="lo")
    assert asn(y) <= pi / 2, by(auto, name="hi")
    assert sin(asn(y)) == y, by(L.sin_asn, h1, h2)
    assert cos(pi / 2 - asn(y)) == sin(asn(y)), by(L.sin_cos)
    assert cos(pi / 2 - asn(y)) == y, by(auto)
    assert 0 <= pi / 2 - asn(y), by(auto, name="w0")
    assert pi / 2 - asn(y) <= pi, by(auto, name="w1")
    for x in real:
        if 0 <= x and x <= pi and cos(x) == y:
            assert 0 <= x, by(auto)
            assert x <= pi, by(auto)
            assert cos(x) == cos(pi / 2 - asn(y)), by(auto)
            assert x == pi / 2 - asn(y), by(L.cos_inj_pi, w0, w1)
    assert acs(y) == pi / 2 - asn(y), by(L.acs_def, L.the_equality)
    assert 0 <= acs(y) and acs(y) <= pi, by(auto)


@theorem(theory="transcendentals")
def acs_mono_lt_eq(x: real, y: real):
    given(hx1=abs(x) <= 1, hy1=abs(y) <= 1)
    show((acs(x) < acs(y)) == (y < x))
    assert -1 <= x, by(auto)
    assert x <= 1, by(auto)
    assert -1 <= y, by(auto)
    assert y <= 1, by(auto)
    assert 0 <= acs(x) and acs(x) <= pi, by(L.acs_bounds)
    assert 0 <= acs(x), by(auto)
    assert acs(x) <= pi, by(auto)
    assert 0 <= acs(y) and acs(y) <= pi, by(L.acs_bounds)
    assert 0 <= acs(y), by(auto)
    assert acs(y) <= pi, by(auto)
    assert cos(acs(x)) == x, by(L.cos_acs)
    assert cos(acs(y)) == y, by(L.cos_acs)
    assert (cos(acs(y)) < cos(acs(x))) == (acs(x) < acs(y)), by(L.cos_mono_lt_eq)
    assert (acs(x) < acs(y)) == (y < x), by(auto)


@theorem(theory="transcendentals")
def acs_mono_le_eq(x: real, y: real):
    given(hx1=abs(x) <= 1, hy1=abs(y) <= 1)
    show((acs(x) <= acs(y)) == (y <= x))
    assert -1 <= x, by(auto)
    assert x <= 1, by(auto)
    assert -1 <= y, by(auto)
    assert y <= 1, by(auto)
    assert 0 <= acs(x) and acs(x) <= pi, by(L.acs_bounds)
    assert 0 <= acs(x), by(auto)
    assert acs(x) <= pi, by(auto)
    assert 0 <= acs(y) and acs(y) <= pi, by(L.acs_bounds)
    assert 0 <= acs(y), by(auto)
    assert acs(y) <= pi, by(auto)
    assert cos(acs(x)) == x, by(L.cos_acs)
    assert cos(acs(y)) == y, by(L.cos_acs)
    assert (cos(acs(y)) <= cos(acs(x))) == (acs(x) <= acs(y)), by(L.cos_mono_le_eq)
    assert (acs(x) <= acs(y)) == (y <= x), by(auto)


@theorem(theory="transcendentals")
def sin_atn(x: real):
    show(sin(atn(x)) == x / sqrt(1 + power(x, 2)))
    assert abs(atn(x)) < pi / 2, by(L.atn_bound)
    assert sin(atn(x)) == tan(atn(x)) / sqrt(1 + power(tan(atn(x)), 2)), by(L.sin_tan, name="sin_tan_fact")
    assert tan(atn(x)) == x, by(L.atn_tan, name="tan_atn_eq")
    assert sin(atn(x)) == tan(atn(x)) / sqrt(1 + power(tan(atn(x)), 2)) == x / sqrt(1 + power(x, 2)), by(sin_tan_fact, tan_atn_eq)


@theorem(theory="transcendentals")
def has_real_derivative_tan(x: real):
    given(hc=~(cos(x) == 0))
    show(has_real_derivative(tan, power(sec(x), 2), atreal(x)))
    for x1 in real:
        assert sin(x1) / cos(x1) == tan(x1), by(L.tan_def)
    assert 0 < abs(x) + 1, by(auto)
    assert all(implies(abs(x1 - x) < abs(x) + 1, sin(x1) / cos(x1) == tan(x1)) for x1 in real), by(auto)
    assert has_real_derivative(sin, cos(x), atreal(x)), by(L.has_real_derivative_sin)
    assert has_real_derivative(cos, -(sin(x)), atreal(x)), by(L.has_real_derivative_cos)
    hD: has_real_derivative(lambda x2: sin(x2) / cos(x2), (cos(x) * cos(x) - sin(x) * -(sin(x))) / power(cos(x), 2), atreal(x)) = by(L.has_real_derivative_div_atreal, hc)
    assert power(sin(x), 2) + power(cos(x), 2) == 1, by(L.sin_circle)
    hnum: cos(x) * cos(x) - sin(x) * -(sin(x)) == 1 = by(auto)
    hD2: has_real_derivative(lambda x2: sin(x2) / cos(x2), 1 / power(cos(x), 2), atreal(x)) = by(hnum, hD)
    hs1: sec(x) * cos(x) == 1 / cos(x) * cos(x) = by(L.sec_def)
    hs2: 1 / cos(x) * cos(x) == 1 = by(L.real_div_rmul, hc)
    hsc: sec(x) * cos(x) == 1 / cos(x) * cos(x) == 1 = by(hs1, hs2)
    prod: power(sec(x), 2) * power(cos(x), 2) == 1 = by(auto, hsc)
    hpos: 0 < power(cos(x), 2) = by(auto, hc)
    hsq: power(sec(x), 2) == 1 / power(cos(x), 2) = by(L.real_eq_rdiv_eq, hpos, prod)
    hD3: has_real_derivative(lambda x2: sin(x2) / cos(x2), power(sec(x), 2), atreal(x)) = by(hsq, hD2)
    assert has_real_derivative(tan, power(sec(x), 2), atreal(x)), by(L.has_real_derivative_transform_atreal, hD3)


# exp, sin and cos from their series


@theorem(theory="transcendentals")
def real_of_nat_Suc(n: nat):
    show(real(Suc(n)) == real(n) + 1)
    a: Suc(n) == n + 1 = auto
    b: real(n) + real(nat(1)) == real(n + 1) = L.real_of_nat_add
    c: 1 == real(nat(1)) = L.real_one_def
    assert real(Suc(n)) == real(n + 1) == real(n) + 1, by(a, auto)


@theorem(theory="transcendentals")
def real_of_nat_fact_pos(n: nat):
    show(0 < real(fact(n)))
    a: 0 < fact(n) = L.fact_lt
    b: real(nat(0)) < real(fact(n)) = L.real_of_nat_lt
    c: 0 == real(nat(0)) = L.real_zero_def
    assert 0 < real(fact(n)), by(linarith, b, c)


@theorem(theory="transcendentals")
def real_of_nat_fact_Suc(n: nat):
    show(real(fact(Suc(n))) == real(Suc(n)) * real(fact(n)))
    a: fact(Suc(n)) == Suc(n) * fact(n) = L.fact_def_2
    assert real(fact(Suc(n))) == real(Suc(n) * fact(n)) == real(Suc(n)) * real(fact(n)), by(a, L.real_of_nat_mul)


@theorem(theory="transcendentals")
def abs_ratio_half(a: real, b: real, t: real):
    given(hb=0 < b, h=2 * abs(a) <= b)
    show(abs(a / b * t) <= 1 / 2 * abs(t))
    e1: abs(a) <= b / 2 = by(linarith, h)
    e2: abs(a) <= 1 / 2 * b = auto
    e3: abs(a) / b <= 1 / 2 = L.real_le_ldiv_eq
    t0: 0 <= abs(t) = L.real_abs_pos
    t1: abs(t) * (abs(a) / b) <= abs(t) * (1 / 2) = L.real_le_lmul
    ab: abs(b) == b = auto
    t2: abs(a / b * t) == abs(a / b) * abs(t) == abs(a) / abs(b) * abs(t) == abs(a) / b * abs(t) == abs(t) * (abs(a) / b) = by(L.real_abs_mul, L.real_abs_div, ab, ring)
    t3: abs(t) * (1 / 2) == 1 / 2 * abs(t) = ring
    assert abs(a / b * t) <= 1 / 2 * abs(t), by(linarith, t1, t2, t3)


@theorem(theory="transcendentals")
def exp_sums(x: real):
    show(real_sums(lambda n: x ^ n / of_nat(fact(n)), exp(x), from_(0)))
    hN: any(2 * abs(x) <= real(N) for N in nat) = L.real_arch_simple
    N = choose(hN)
    h2N: 2 * abs(x) <= real(N)
    ax: 0 <= abs(x) = L.real_abs_pos
    for i in nat:
        if i >= N:
            hi: N <= i = auto
            r1: real(N) <= real(i) = L.real_of_nat_le
            r2: real(Suc(i)) == real(i) + 1 = L.real_of_nat_Suc
            s0: 0 < real(Suc(i)) = by(linarith, ax, h2N, r1, r2)
            s1: 2 * abs(x) <= real(Suc(i)) = by(linarith, h2N, r1, r2)
            f2: real(fact(Suc(i))) == real(Suc(i)) * real(fact(i)) = L.real_of_nat_fact_Suc
            p: power(x, Suc(i)) == x * power(x, i) = auto
            e1: power(x, Suc(i)) / real(fact(Suc(i))) == x * power(x, i) / (real(Suc(i)) * real(fact(i))) == (x / real(Suc(i))) * (power(x, i) / real(fact(i))) = by((p, f2), L.real_frac_mul)
            assert abs(power(x, Suc(i)) / real(fact(Suc(i)))) <= 1 / 2 * abs(power(x, i) / real(fact(i))), by(e1, L.abs_ratio_half)
    hf: 1 / 2 < real(1) = by(linarith)
    r: any(real_sums(lambda n: x ^ n / of_nat(fact(n)), l, from_(0)) for l in real) = L.real_series_ratio
    l = choose(r)
    hl: real_sums(lambda n: x ^ n / of_nat(fact(n)), l, from_(0))
    e: exp(x) == infsum(from_(0), lambda n: x ^ n / of_nat(fact(n))) == l = by(L.exp_def, L.infsum_unique)
    assert real_sums(lambda n: x ^ n / of_nat(fact(n)), exp(x), from_(0)), by(e, hl)


@theorem(theory="transcendentals")
def exp_type_term_bound(c: real, r: real, x: real, n: nat):
    given(hc=abs(c) <= 1, hx=abs(x) <= r)
    show(abs(c * x ^ n / of_nat(fact(n))) <= r ^ n / of_nat(fact(n)))
    f: 0 < real(fact(n)) = L.real_of_nat_fact_pos
    f0: 0 <= real(fact(n)) = by(linarith, f)
    ax: 0 <= abs(x) = L.real_abs_pos
    p: abs(power(x, n)) == power(abs(x), n) = L.real_abs_pow
    p1: power(abs(x), n) <= power(r, n) = L.real_pow_le2
    p0: 0 <= abs(power(x, n)) = L.real_abs_pos
    c0: 0 <= abs(c) = L.real_abs_pos
    pr: abs(power(x, n)) <= abs(power(x, n)) = auto
    q: abs(c) * abs(power(x, n)) <= 1 * abs(power(x, n)) = by(L.real_le_mul2)
    q0: abs(c * power(x, n)) == abs(c) * abs(power(x, n)) = L.real_abs_mul
    q1: abs(c * power(x, n)) <= power(r, n) = by(linarith, q, p, p1, q0)
    a: abs(real(fact(n))) == real(fact(n)) = by(L.real_abs_pos_eq, f0)
    d: abs(c * power(x, n) / real(fact(n))) == abs(c * power(x, n)) / abs(real(fact(n))) == abs(c * power(x, n)) / real(fact(n)) = by(L.real_abs_div, a)
    n0: ~(real(fact(n)) == 0) = by(arith, f)
    y: power(r, n) / real(fact(n)) * real(fact(n)) == power(r, n) = L.real_div_rmul
    y1: abs(c * power(x, n)) <= power(r, n) / real(fact(n)) * real(fact(n)) = by(linarith, q1, y)
    z: abs(c * power(x, n)) / real(fact(n)) <= power(r, n) / real(fact(n)) = L.real_le_ldiv_eq
    return by(d, z)


@theorem(theory="transcendentals")
def exp_type_summable(c: Fn[nat, real], x: real):
    given(hc=all(abs(c(n)) <= 1 for n in nat))
    show(any(real_sums(lambda n: c(n) * x ^ n / of_nat(fact(n)), l, from_(0)) for l in real))
    e: real_sums(lambda n: abs(x) ^ n / of_nat(fact(n)), exp(abs(x)), from_(0)) = L.exp_sums
    w: any(real_sums(lambda n: abs(x) ^ n / of_nat(fact(n)), l, from_(0)) for l in real) = by(witness=exp(abs(x)))
    for i in nat:
        if i >= 0:
            if i in from_(0):
                b: abs(c(i) * power(x, i) / real(fact(i))) <= power(abs(x), i) / real(fact(i)) = L.exp_type_term_bound
    v: any(all(implies(i >= N, implies(i in from_(0), abs(c(i) * x ^ i / of_nat(fact(i))) <= abs(x) ^ i / of_nat(fact(i)))) for i in nat) for N in nat) = by(witness=0)
    return L.real_series_comparison


@theorem(theory="transcendentals")
def real_frac_mul(a: real, b: real, c: real, d: real):
    show(a * b / (c * d) == a / c * (b / d))
    assert a * b / (c * d) == a * b * real_inverse(c * d) == a * b * (real_inverse(c) * real_inverse(d)) == (a * real_inverse(c)) * (b * real_inverse(d)) == a / c * (b * real_inverse(d)) == a / c * (b / d), by(L.real_divide_def, L.real_inv_mul, ring, L.real_divide_def, L.real_divide_def)


@theorem(theory="transcendentals")
def sum_from_0_Suc(f: Fn[nat, real], n: nat):
    show(sum(nat_interval(0, Suc(n)), f) == sum(nat_interval(0, n), f) + f(Suc(n)))
    h: 0 <= Suc(n) = auto
    e: sum(nat_interval(0, Suc(n)), f) == IF(0 <= Suc(n), sum(nat_interval(0, n), f) + f(Suc(n)), sum(nat_interval(0, n), f)) = L.sum_Suc_natseg
    e1: IF(0 <= Suc(n), sum(nat_interval(0, n), f) + f(Suc(n)), sum(nat_interval(0, n), f)) == sum(nat_interval(0, n), f) + f(Suc(n)) = by(L.if_P, h)
    assert sum(nat_interval(0, Suc(n)), f) == sum(nat_interval(0, n), f) + f(Suc(n)), by(auto)


@theorem(theory="transcendentals")
def real_mul_div_cancel_left(a: real, b: real, c: real, p: real):
    given(ha=0 < a, hb=0 < b)
    show(c * (a * p) / (a * b) == c * p / b)
    n0: ~(a == 0) = by(arith, ha)
    n1: ~(b == 0) = by(arith, hb)
    q: a / a == 1 = L.real_div_refl
    r: c * (a * p) == a * (c * p) = ring
    assert c * (a * p) / (a * b) == a * (c * p) / (a * b) == a / a * (c * p / b) == 1 * (c * p / b) == c * p / b, by(r, L.real_divide_mult, q, L.real_mul_lid)


@theorem(theory="transcendentals")
def exp_type_term_derivative(c: real, n: nat, x: real, s: Set[real]):
    show(has_real_derivative(lambda t: c * power(t, n) / of_nat(fact(n)), c * (of_nat(n) * power(x, n - 1)) / of_nat(fact(n)), within(atreal(x), s)))
    a: has_real_derivative(lambda t: t, 1, within(atreal(x), s)) = L.has_real_derivative_id
    b: has_real_derivative(lambda t: power(t, n), of_nat(n) * power(x, n - 1) * 1, within(atreal(x), s)) = by(L.has_real_derivative_pow_within, a)
    m: real(n) * power(x, n - 1) * 1 == real(n) * power(x, n - 1) = L.real_mul_rid
    b1: has_real_derivative(lambda t: power(t, n), of_nat(n) * power(x, n - 1), within(atreal(x), s)) = by(m, b)
    d: has_real_derivative(lambda t: c * power(t, n), c * (of_nat(n) * power(x, n - 1)), within(atreal(x), s)) = by(L.has_real_derivative_lmul_within, b1)
    return by(L.has_real_derivative_cdiv_within, d)


@theorem(theory="transcendentals")
def exp_type_term_shift(c: real, i: nat, x: real):
    show(c * (of_nat(Suc(i)) * power(x, Suc(i) - 1)) / of_nat(fact(Suc(i))) == c * power(x, i) / of_nat(fact(i)))
    a: real(fact(Suc(i))) == real(Suc(i)) * real(fact(i)) = L.real_of_nat_fact_Suc
    p: Suc(i) - 1 == i = auto
    s1: real(Suc(i)) == real(i) + 1 = L.real_of_nat_Suc
    s2: 0 <= real(i) = L.real_pos
    s0: 0 < real(Suc(i)) = by(linarith, s1, s2)
    f0: 0 < real(fact(i)) = L.real_of_nat_fact_pos
    assert c * (real(Suc(i)) * power(x, Suc(i) - 1)) / real(fact(Suc(i))) == c * (real(Suc(i)) * power(x, i)) / (real(Suc(i)) * real(fact(i))) == c * power(x, i) / real(fact(i)), by((p, a), L.real_mul_div_cancel_left)


@theorem(theory="transcendentals")
def zero_term(a: real, b: real, d: real):
    show(a * (0 * b) / d == 0)
    r: a * (0 * b) == 0 = ring
    assert a * (0 * b) / d == 0 / d == 0 * real_inverse(d) == 0, by(r, L.real_divide_def, L.real_mul_lzero)


@theorem(theory="transcendentals")
def exp_type_partial_shift(c: Fn[nat, real], x: real, n: nat):
    show(sum(nat_interval(0, Suc(n)), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, n), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))))
    match n:
        case 0:
            z: real(nat(0)) == 0 = L.real_zero_def
            t: c(nat(0)) * (real(nat(0)) * power(x, nat(0) - 1)) / real(fact(nat(0))) == c(nat(0)) * (0 * power(x, nat(0) - 1)) / real(fact(nat(0))) == 0 = by(z, L.zero_term)
            t1: c(Suc(0)) * (of_nat(Suc(0)) * power(x, Suc(0) - 1)) / of_nat(fact(Suc(0))) == c(Suc(0)) * power(x, nat(0)) / of_nat(fact(nat(0))) = L.exp_type_term_shift
            u: sum(nat_interval(0, Suc(0)), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, 0), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) + c(Suc(0)) * (of_nat(Suc(0)) * power(x, Suc(0) - 1)) / of_nat(fact(Suc(0))) = L.sum_from_0_Suc
            u0: sum(nat_interval(0, 0), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == c(nat(0)) * (real(nat(0)) * power(x, nat(0) - 1)) / real(fact(nat(0))) = L.sum_sing_natseg
            u1: sum(nat_interval(0, 0), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))) == c(Suc(0)) * power(x, nat(0)) / of_nat(fact(nat(0))) = L.sum_sing_natseg
            assert sum(nat_interval(0, Suc(0)), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, 0), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))), by(linarith, t, t1, u, u0, u1)
        case Suc(k):
            ih = exp_type_partial_shift(c, x, k)
            t1: c(Suc(Suc(k))) * (of_nat(Suc(Suc(k))) * power(x, Suc(Suc(k)) - 1)) / of_nat(fact(Suc(Suc(k)))) == c(Suc(Suc(k))) * power(x, Suc(k)) / of_nat(fact(Suc(k))) = L.exp_type_term_shift
            u: sum(nat_interval(0, Suc(Suc(k))), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, Suc(k)), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) + c(Suc(Suc(k))) * (of_nat(Suc(Suc(k))) * power(x, Suc(Suc(k)) - 1)) / of_nat(fact(Suc(Suc(k)))) = L.sum_from_0_Suc
            u1: sum(nat_interval(0, Suc(k)), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))) == sum(nat_interval(0, k), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))) + c(Suc(Suc(k))) * power(x, Suc(k)) / of_nat(fact(Suc(k))) = L.sum_from_0_Suc
            assert sum(nat_interval(0, Suc(Suc(k))), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, Suc(k)), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))), by(linarith, ih, t1, u, u1)


@theorem(theory="transcendentals")
def exp_type_tail_bound(c: Fn[nat, real], l: real, n: nat, r: real, x: real):
    given(hc=all(abs(c(n)) <= 1 for n in nat), hx=abs(x) <= r, hl=real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), l, from_(0)))
    show(abs(l - sum(nat_interval(0, n), lambda i: c(i) * power(x, i) / of_nat(fact(i)))) <= exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))))
    e: real_sums(lambda i: power(r, i) / of_nat(fact(i)), exp(r), from_(0)) = L.exp_sums
    p: 0 < Suc(n) = auto
    s: Suc(n) - 1 == n = auto
    a0: real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), l - sum(nat_interval(0, Suc(n) - 1), lambda i: c(i) * power(x, i) / of_nat(fact(i))), from_(Suc(n))) = by(L.real_sums_offset, hl, p)
    a: real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), l - sum(nat_interval(0, n), lambda i: c(i) * power(x, i) / of_nat(fact(i))), from_(Suc(n))) = by(s, a0)
    b0: real_sums(lambda i: power(r, i) / of_nat(fact(i)), exp(r) - sum(nat_interval(0, Suc(n) - 1), lambda i: power(r, i) / of_nat(fact(i))), from_(Suc(n))) = by(L.real_sums_offset, e, p)
    b: real_sums(lambda i: power(r, i) / of_nat(fact(i)), exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))), from_(Suc(n))) = by(s, b0)
    for i in nat:
        if i in from_(Suc(n)):
            ci: abs(c(i)) <= 1 = by(hc)
            assert abs(c(i) * power(x, i) / of_nat(fact(i))) <= power(r, i) / of_nat(fact(i)), by(L.exp_type_term_bound, ci, hx)
    return by(L.real_series_bound, a, b)


@theorem(theory="transcendentals")
def exp_partial_sums(e: real, r: real):
    given(he=0 < e)
    show(any(all(implies(N <= n, exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) < e) for n in nat) for N in nat))
    s: real_sums(lambda i: power(r, i) / of_nat(fact(i)), exp(r), from_(0)) = L.exp_sums
    t: tendsto_real(lambda n: sum(from_(0) & nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))), exp(r), sequentially) = by(L.real_sums_def, s)
    u: all(implies(0 < e, any(all(implies(N <= n, abs(sum(from_(0) & nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) - exp(r)) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, t)
    v: any(all(implies(N <= n, abs(sum(from_(0) & nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) - exp(r)) < e) for n in nat) for N in nat) = by(u, he)
    N = choose(v)
    w: all(implies(N <= n, abs(sum(from_(0) & nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) - exp(r)) < e) for n in nat)
    for n in nat:
        if N <= n:
            q: from_(0) & nat_interval(0, n) == nat_interval(0, n) = L.from_inter_natseg
            a: abs(sum(from_(0) & nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) - exp(r)) < e = by(w)
            a1: abs(sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) - exp(r)) < e = by(q, a)
            assert exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) < e, by(linarith, a1)
    assert any(all(implies(N <= n, exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) < e) for n in nat) for N in nat), by(witness=N)


@theorem(theory="transcendentals")
def exp_type_derivative_uniform(G: Fn[real, real], c: Fn[nat, real], e: real, r: real):
    given(he=0 < e, hc=all(abs(c(n)) <= 1 for n in nat), hG=all(real_sums(lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i)), G(x), from_(0)) for x in real))
    show(any(all(all(implies(n >= N and x in real_open_interval(-r, r), abs(sum(from_(0) & nat_interval(0, n), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) - G(x)) <= e) for x in real) for n in nat) for N in nat))
    v: any(all(implies(N <= n, exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) < e) for n in nat) for N in nat) = by(L.exp_partial_sums, he)
    N = choose(v)
    w: all(implies(N <= n, exp(r) - sum(nat_interval(0, n), lambda i: power(r, i) / of_nat(fact(i))) < e) for n in nat)
    for n in nat:
        hcs: abs(c(Suc(n))) <= 1 = by(hc)
    hcS: all(abs(c(Suc(n))) <= 1 for n in nat) = auto
    for n in nat:
        for x in real:
            if n >= Suc(N) and x in real_open_interval(-r, r):
                h: n >= Suc(N) and x in real_open_interval(-r, r)
                h1: n >= Suc(N) = by(L.conjD1, h)
                h2: x in real_open_interval(-r, r) = by(L.conjD2, h)
                h3: -r < x and x < r = by(L.in_real_open_interval, h2)
                h4: abs(x) <= r = by(linarith, h3)
                k1: N <= n - 1 = by(linarith, h1)
                k2: Suc(n - 1) == n = by(linarith, h1)
                g: real_sums(lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i)), G(x), from_(0)) = by(hG)
                t: abs(G(x) - sum(nat_interval(0, n - 1), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i)))) <= exp(r) - sum(nat_interval(0, n - 1), lambda i: power(r, i) / of_nat(fact(i))) = by(L.exp_type_tail_bound, hcS, h4, g)
                t1: exp(r) - sum(nat_interval(0, n - 1), lambda i: power(r, i) / of_nat(fact(i))) < e = by(w, k1)
                s: sum(nat_interval(0, Suc(n - 1)), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, n - 1), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))) = L.exp_type_partial_shift
                q: from_(0) & nat_interval(0, n) == nat_interval(0, n) = L.from_inter_natseg
                s1: sum(from_(0) & nat_interval(0, n), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, n), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, Suc(n - 1)), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) == sum(nat_interval(0, n - 1), lambda i: c(Suc(i)) * power(x, i) / of_nat(fact(i))) = by(q, k2, s)
                assert abs(sum(from_(0) & nat_interval(0, n), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) - G(x)) <= e, by(linarith, t, t1, s1)
    assert any(all(all(implies(n >= N and x in real_open_interval(-r, r), abs(sum(from_(0) & nat_interval(0, n), lambda i: c(i) * (of_nat(i) * power(x, i - 1)) / of_nat(fact(i))) - G(x)) <= e) for x in real) for n in nat) for N in nat), by(witness=Suc(N))


@theorem(theory="transcendentals")
def exp_type_has_real_derivative(F: Fn[real, real], G: Fn[real, real], c: Fn[nat, real], x: real):
    given(hc=all(abs(c(n)) <= 1 for n in nat), hF=all(real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), F(t), from_(0)) for t in real), hG=all(real_sums(lambda i: c(Suc(i)) * power(t, i) / of_nat(fact(i)), G(t), from_(0)) for t in real))
    show(has_real_derivative(F, G(x), atreal(x)))
    a1: -(abs(x) + 1) < x = by(linarith)
    a2: x < abs(x) + 1 = by(linarith)
    a3: -(abs(x) + 1) < x and x < abs(x) + 1 = by(L.conjI, a1, a2)
    xs: x in real_open_interval(-(abs(x) + 1), abs(x) + 1) = by(L.in_real_open_interval, a3)
    i1: is_realinterval(real_open_interval(-(abs(x) + 1), abs(x) + 1)) = L.is_realinterval_open_interval
    o1: real_open(real_open_interval(-(abs(x) + 1), abs(x) + 1)) = L.real_open_real_interval
    for n in nat:
        for t in real:
            if t in real_open_interval(-(abs(x) + 1), abs(x) + 1):
                assert has_real_derivative(lambda t: c(n) * power(t, n) / of_nat(fact(n)), c(n) * (of_nat(n) * power(t, n - 1)) / of_nat(fact(n)), within(atreal(t), real_open_interval(-(abs(x) + 1), abs(x) + 1))), by(L.exp_type_term_derivative)
    for e in real:
        if 0 < e:
            assert any(all(all(implies(n >= N and t in real_open_interval(-(abs(x) + 1), abs(x) + 1), abs(sum(from_(0) & nat_interval(0, n), lambda i: c(i) * (of_nat(i) * power(t, i - 1)) / of_nat(fact(i))) - G(t)) <= e) for t in real) for n in nat) for N in nat), by(L.exp_type_derivative_uniform)
    fx: real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), F(x), from_(0)) = by(hF)
    p: x in real_open_interval(-(abs(x) + 1), abs(x) + 1) and real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), F(x), from_(0)) = by(L.conjI, xs, fx)
    p1: any(x in real_open_interval(-(abs(x) + 1), abs(x) + 1) and real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), l, from_(0)) for l in real) = by(witness=F(x))
    p2: any(any(t in real_open_interval(-(abs(x) + 1), abs(x) + 1) and real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), l, from_(0)) for l in real) for t in real) = by(witness=x)
    ex: any(all(implies(t in real_open_interval(-(abs(x) + 1), abs(x) + 1), real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), g(t), from_(0)) and has_real_derivative(g, G(t), within(atreal(t), real_open_interval(-(abs(x) + 1), abs(x) + 1)))) for t in real) for g in type(F)) = by(L.has_real_derivative_series)
    g = choose(ex)
    gg: all(implies(t in real_open_interval(-(abs(x) + 1), abs(x) + 1), real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), g(t), from_(0)) and has_real_derivative(g, G(t), within(atreal(t), real_open_interval(-(abs(x) + 1), abs(x) + 1)))) for t in real)
    gx: real_sums(lambda i: c(i) * power(x, i) / of_nat(fact(i)), g(x), from_(0)) and has_real_derivative(g, G(x), within(atreal(x), real_open_interval(-(abs(x) + 1), abs(x) + 1))) = by(gg, xs)
    d1: has_real_derivative(g, G(x), within(atreal(x), real_open_interval(-(abs(x) + 1), abs(x) + 1))) = by(L.conjD2, gx)
    d2: has_real_derivative(g, G(x), atreal(x)) = by(L.has_real_derivative_within_real_open, xs, o1, d1)
    for t in real:
        if abs(t - x) < 1:
            b1: -(abs(x) + 1) < t = by(linarith)
            b2: t < abs(x) + 1 = by(linarith)
            b3: -(abs(x) + 1) < t and t < abs(x) + 1 = by(L.conjI, b1, b2)
            ts: t in real_open_interval(-(abs(x) + 1), abs(x) + 1) = by(L.in_real_open_interval, b3)
            gt: real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), g(t), from_(0)) and has_real_derivative(g, G(t), within(atreal(t), real_open_interval(-(abs(x) + 1), abs(x) + 1))) = by(gg, ts)
            gt1: real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), g(t), from_(0)) = by(L.conjD1, gt)
            ft: real_sums(lambda i: c(i) * power(t, i) / of_nat(fact(i)), F(t), from_(0)) = by(hF)
            assert g(t) == F(t), by(L.real_series_unique, gt1, ft)
    o: 0 < real(1) = L.real_lt_01
    return by(L.has_real_derivative_transform_atreal, o, d2)


@theorem(theory="transcendentals")
def exp_type_at_zero(a: real, c: Fn[nat, real], l: real):
    given(h=real_sums(lambda i: c(i) * power(real(0), i) / of_nat(fact(i)), l, from_(0)), h0=c(0) == a)
    show(l == a)
    p: 0 < Suc(0) = auto
    s: Suc(0) - 1 == 0 = auto
    a0: real_sums(lambda i: c(i) * power(real(0), i) / of_nat(fact(i)), l - sum(nat_interval(0, Suc(0) - 1), lambda i: c(i) * power(real(0), i) / of_nat(fact(i))), from_(Suc(0))) = by(L.real_sums_offset, h, p)
    t0: sum(nat_interval(0, 0), lambda i: c(i) * power(real(0), i) / of_nat(fact(i))) == c(0) * power(real(0), nat(0)) / of_nat(fact(nat(0))) = L.sum_sing_natseg
    f0: fact(nat(0)) == nat(1) = L.fact_def_1
    f1: real(nat(1)) == 1 = L.real_one_def
    t1: c(0) * power(real(0), nat(0)) / of_nat(fact(nat(0))) == c(0) * power(real(0), nat(0)) / 1 == c(0) * power(real(0), nat(0)) == c(0) = by((f0, f1), L.real_div_1, auto)
    z: real_sums(lambda i: real(0), 0, from_(Suc(0))) = L.real_series_0
    a1: real_sums(lambda i: c(i) * power(real(0), i) / of_nat(fact(i)), l - sum(nat_interval(0, 0), lambda i: c(i) * power(real(0), i) / of_nat(fact(i))), from_(Suc(0))) = by(s, a0)
    t2: sum(nat_interval(0, 0), lambda i: c(i) * power(real(0), i) / of_nat(fact(i))) == c(0) = by(auto)
    a2: real_sums(lambda i: c(i) * power(real(0), i) / of_nat(fact(i)), l - c(0), from_(Suc(0))) = by(t2, a1)
    for i in nat:
        if i in from_(Suc(0)):
            i1: Suc(0) <= i = by(L.in_from)
            i2: Suc(i - 1) == i = by(linarith, i1)
            i3: power(real(0), i) == power(real(0), Suc(i - 1)) == 0 * power(real(0), i - 1) == 0 = by(i2, auto, L.real_mul_lzero)
            u: 0 * 1 == real(0) = L.real_mul_lzero
            i4: c(i) * power(real(0), i) == c(i) * 0 == c(i) * (0 * 1) = by(i3, u)
            i5: c(i) * power(real(0), i) / of_nat(fact(i)) == c(i) * (0 * 1) / of_nat(fact(i)) == 0 = by(i4, L.zero_term)
            assert abs(c(i) * power(real(0), i) / of_nat(fact(i))) <= 0, by(linarith, i5)
    b: abs(l - c(0)) <= 0 = by(L.real_series_bound, a2, z)
    return by(linarith, b, h0)


@theorem(theory="transcendentals")
def real_derivative_zero_eq(f: Fn[real, real], a: real, b: real):
    given(h=all(has_real_derivative(f, 0, atreal(x)) for x in real))
    show(f(a) == f(b))
    i: is_realinterval(real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1)) = L.is_realinterval_open_interval
    for x in real:
        if x in real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1):
            d: has_real_derivative(f, 0, atreal(x)) = by(h)
            assert has_real_derivative(f, 0, within(atreal(x), real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1))), by(L.has_real_derivative_atreal_within, d)
    c: any(all(implies(x in real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1), f(x) == c) for x in real) for c in real) = by(L.has_real_derivative_zero_constant)
    c0 = choose(c)
    hc: all(implies(x in real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1), f(x) == c0) for x in real)
    pa: 0 <= abs(a) = L.real_abs_pos
    pb: 0 <= abs(b) = L.real_abs_pos
    a1: -(abs(a) + abs(b) + 1) < a = by(linarith, pb)
    a2: a < abs(a) + abs(b) + 1 = by(linarith, pb)
    a3: -(abs(a) + abs(b) + 1) < a and a < abs(a) + abs(b) + 1 = by(L.conjI, a1, a2)
    b1: -(abs(a) + abs(b) + 1) < b = by(linarith, pa)
    b2: b < abs(a) + abs(b) + 1 = by(linarith, pa)
    b3: -(abs(a) + abs(b) + 1) < b and b < abs(a) + abs(b) + 1 = by(L.conjI, b1, b2)
    ua: a in real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1) = by(L.in_real_open_interval, a3)
    ub: b in real_open_interval(-(abs(a) + abs(b) + 1), abs(a) + abs(b) + 1) = by(L.in_real_open_interval, b3)
    fa: f(a) == c0 = by(hc, ua)
    fb: f(b) == c0 = by(hc, ub)
    return by(linarith, fa, fb)


@theorem(theory="transcendentals")
def real_derivative_zero_const(f: Fn[real, real]):
    given(h=all(has_real_derivative(f, 0, atreal(x)) for x in real))
    show(any(all(f(x) == c for x in real) for c in real))
    for x in real:
        assert f(x) == f(0), by(L.real_derivative_zero_eq, h)
    assert any(all(f(x) == c for x in real) for c in real), by(witness=f(0))


@theorem(theory="transcendentals")
def real_sums_ext(f: Fn[nat, real], g: Fn[nat, real], l: real, s: Set[nat]):
    given(h=all(f(n) == g(n) for n in nat), hf=real_sums(f, l, s))
    show(real_sums(g, l, s))
    e: f == g = L.extension
    return by(e, hf)


@theorem(theory="transcendentals")
def exp_sums_unit(x: real):
    show(real_sums(lambda i: 1 * power(x, i) / of_nat(fact(i)), exp(x), from_(0)))
    e: real_sums(lambda i: power(x, i) / of_nat(fact(i)), exp(x), from_(0)) = L.exp_sums
    for i in nat:
        m: 1 * power(x, i) == power(x, i) = L.real_mul_lid
        m1: 1 * power(x, i) / of_nat(fact(i)) == power(x, i) / of_nat(fact(i)) == power(x, i) / of_nat(fact(i)) = by(m, L.eq_refl)
        assert power(x, i) / of_nat(fact(i)) == 1 * power(x, i) / of_nat(fact(i)), by(auto)
    return by(L.real_sums_ext, e)


@theorem(theory="transcendentals")
def real_deriv_cancel(a: real, b: real):
    show(a * (b * -1) + a * (1 + 0) * b == 0)
    return ring


@theorem(theory="transcendentals")
def real_mul_swap3(a: real, b: real, c: real):
    show(a * (b * c) == b * (a * c))
    return ring


@theorem(theory="transcendentals")
def if_mul_div(P: bool, a: real, b: real, d: real):
    show(IF(P, a * b / d, 0) == IF(P, a, 0) * b / d)
    if P:
        a1: IF(P, a * b / d, 0) == a * b / d = L.if_P
        a2: IF(P, a, 0) == a = L.if_P
        assert IF(P, a * b / d, 0) == a * b / d == IF(P, a, 0) * b / d, by(a1, a2)
    else:
        b1: IF(P, a * b / d, 0) == 0 = L.if_not_P
        b2: IF(P, a, 0) == 0 = L.if_not_P
        z0: 0 * b == 0 = L.real_mul_lzero
        z: IF(P, a, 0) * b / d == 0 * b / d == 0 / d == 0 * real_inverse(d) == 0 = by(b2, z0, L.real_divide_def, L.real_mul_lzero)
        assert IF(P, a * b / d, 0) == IF(P, a, 0) * b / d, by(linarith, b1, z)


@theorem(theory="transcendentals")
def abs_neg_one_power(n: nat):
    show(abs(power(real(-1), n)) == 1)
    e: abs(power(real(-1), n)) == power(abs(real(-1)), n) = L.real_abs_pow
    f: abs(real(-1)) == 1 = by(linarith)
    assert abs(power(real(-1), n)) == power(abs(real(-1)), n) == power(real(1), n) == 1, by(e, f, L.real_pow_one)


@theorem(theory="transcendentals")
def cos_coeff_bound(n: nat):
    show(abs(IF(even(n), power(real(-1), nat_divide(n, 2)), 0)) <= 1)
    a: abs(power(real(-1), nat_divide(n, 2))) == 1 = L.abs_neg_one_power
    if even(n):
        c1: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) == power(real(-1), nat_divide(n, 2)) = L.if_P
        assert abs(IF(even(n), power(real(-1), nat_divide(n, 2)), 0)) <= 1, by(linarith, a, c1)
    else:
        c2: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) == 0 = L.if_not_P
        assert abs(IF(even(n), power(real(-1), nat_divide(n, 2)), 0)) <= 1, by(linarith, c2)


@theorem(theory="transcendentals")
def cos_coeff_Suc(n: nat):
    show(IF(even(Suc(n)), power(real(-1), nat_divide(Suc(n), 2)), 0) == -IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))))
    if even(n):
        en: even(Suc(n)) == (~even(n)) = L.even_def_2
        o: ~even(Suc(n)) = auto
        c1: IF(even(Suc(n)), power(real(-1), nat_divide(Suc(n), 2)), 0) == 0 = L.if_not_P
        c2: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) == 0 = L.if_P
        assert IF(even(Suc(n)), power(real(-1), nat_divide(Suc(n), 2)), 0) == -IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))), by(linarith, c1, c2)
    else:
        en: even(Suc(n)) == (~even(n)) = L.even_def_2
        o: even(Suc(n)) = auto
        o1: odd(n) = L.not_even
        ex: any(n == Suc(2 * m) for m in nat) = by(L.odd_exists, o1)
        m = choose(ex)
        n1: n == Suc(2 * m)
        t: nat(0) < 2 = by(linarith)
        t1: 2 * m == m * 2 + 0 = by(linarith)
        t2: 2 * Suc(m) == Suc(m) * 2 + 0 = by(linarith)
        d0: nat_divide(2 * m, 2) == m = by(L.div_uniq, t1, t)
        d1: nat_divide(2 * Suc(m), 2) == Suc(m) = by(L.div_uniq, t2, t)
        n2: n - 1 == 2 * m = by(linarith, n1)
        n3: Suc(n) == 2 * Suc(m) = by(linarith, n1)
        p: power(real(-1), Suc(m)) == -1 * power(real(-1), m) = auto
        q: power(real(-1), nat_divide(Suc(n), 2)) == power(real(-1), nat_divide(2 * Suc(m), 2)) == power(real(-1), Suc(m)) == -1 * power(real(-1), m) = by(n3, d1, p)
        r: power(real(-1), nat_divide(n - 1, 2)) == power(real(-1), nat_divide(2 * m, 2)) == power(real(-1), m) = by(n2, d0)
        c3: IF(even(Suc(n)), power(real(-1), nat_divide(Suc(n), 2)), 0) == power(real(-1), nat_divide(Suc(n), 2)) = L.if_P
        c4: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) == power(real(-1), nat_divide(n - 1, 2)) = L.if_not_P
        assert IF(even(Suc(n)), power(real(-1), nat_divide(Suc(n), 2)), 0) == -IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))), by(linarith, c3, c4, q, r)


@theorem(theory="transcendentals")
def if_zero_mul_div(P: bool, a: real, b: real, d: real):
    show(IF(P, 0, a * b / d) == IF(P, 0, a) * b / d)
    if P:
        b1: IF(P, 0, a * b / d) == 0 = L.if_P
        b2: IF(P, 0, a) == 0 = L.if_P
        z0: 0 * b == 0 = L.real_mul_lzero
        z: IF(P, 0, a) * b / d == 0 * b / d == 0 / d == 0 * real_inverse(d) == 0 = by(b2, z0, L.real_divide_def, L.real_mul_lzero)
        assert IF(P, 0, a * b / d) == IF(P, 0, a) * b / d, by(linarith, b1, z)
    else:
        a1: IF(P, 0, a * b / d) == a * b / d = L.if_not_P
        a2: IF(P, 0, a) == a = L.if_not_P
        assert IF(P, 0, a * b / d) == a * b / d == IF(P, 0, a) * b / d, by(a1, a2)


@theorem(theory="transcendentals")
def sin_coeff_bound(n: nat):
    show(abs(IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)))) <= 1)
    a: abs(power(real(-1), nat_divide(n - 1, 2))) == 1 = L.abs_neg_one_power
    if even(n):
        c1: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) == 0 = L.if_P
        assert abs(IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)))) <= 1, by(linarith, c1)
    else:
        c2: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) == power(real(-1), nat_divide(n - 1, 2)) = L.if_not_P
        assert abs(IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)))) <= 1, by(linarith, a, c2)


@theorem(theory="transcendentals")
def sin_coeff_Suc(n: nat):
    show(IF(even(Suc(n)), 0, power(real(-1), nat_divide(Suc(n) - 1, 2))) == IF(even(n), power(real(-1), nat_divide(n, 2)), 0))
    en: even(Suc(n)) == (~even(n)) = L.even_def_2
    s: Suc(n) - 1 == n = by(linarith)
    p: power(real(-1), nat_divide(Suc(n) - 1, 2)) == power(real(-1), nat_divide(n, 2)) == power(real(-1), nat_divide(n, 2)) = by(s, L.eq_refl)
    if even(n):
        o: ~even(Suc(n)) = auto
        c1: IF(even(Suc(n)), 0, power(real(-1), nat_divide(Suc(n) - 1, 2))) == power(real(-1), nat_divide(Suc(n) - 1, 2)) = L.if_not_P
        c2: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) == power(real(-1), nat_divide(n, 2)) = L.if_P
        assert IF(even(Suc(n)), 0, power(real(-1), nat_divide(Suc(n) - 1, 2))) == IF(even(n), power(real(-1), nat_divide(n, 2)), 0), by(linarith, c1, c2, p)
    else:
        o: even(Suc(n)) = auto
        c3: IF(even(Suc(n)), 0, power(real(-1), nat_divide(Suc(n) - 1, 2))) == 0 = L.if_P
        c4: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) == 0 = L.if_not_P
        assert IF(even(Suc(n)), 0, power(real(-1), nat_divide(Suc(n) - 1, 2))) == IF(even(n), power(real(-1), nat_divide(n, 2)), 0), by(linarith, c3, c4)


@theorem(theory="transcendentals")
def neg_mul_div(a: real, b: real, d: real):
    show(-(a * b / d) == -a * b / d)
    assert -(a * b / d) == -(a * b * real_inverse(d)) == -a * b * real_inverse(d) == -a * b / d, by(L.real_divide_def, ring, L.real_divide_def)


@theorem(theory="transcendentals")
def sin_coeff_0():
    show(IF(even(nat(0)), 0, power(real(-1), nat_divide(nat(0) - 1, 2))) == 0)
    tt: true = L.trueI
    e: even(nat(0)) = by(L.even_def_1, tt)
    return by(L.if_P, e)


@theorem(theory="transcendentals")
def cos_coeff_0():
    show(IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == 1)
    tt: true = L.trueI
    e: even(nat(0)) = by(L.even_def_1, tt)
    d: nat_divide(nat(0), 2) == 0 = L.div_0
    p: power(real(-1), nat(0)) == 1 = auto
    i: IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == power(real(-1), nat_divide(nat(0), 2)) = by(L.if_P, e)
    assert IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == power(real(-1), nat_divide(nat(0), 2)) == power(real(-1), nat(0)) == 1, by(i, d, p)


@theorem(theory="transcendentals")
def real_mul_one_add_zero(a: real):
    show(a * (1 + 0) == a)
    return ring


@theorem(theory="transcendentals")
def real_mul_div_swap(a: real, b: real, d: real):
    show(a * b / d == a / d * b)
    assert a * b / d == a * b * real_inverse(d) == a * real_inverse(d) * b == a / d * b, by(L.real_divide_def, ring, L.real_divide_def)


@theorem(theory="transcendentals")
def real_exp_0():
    show(exp(0) == 1)
    e: real_sums(lambda i: 1 * power(real(0), i) / of_nat(fact(i)), exp(0), from_(0)) = L.exp_sums_unit
    o: real(1) == 1 = L.eq_refl
    return by(L.exp_type_at_zero, e, o)


@theorem(theory="transcendentals")
def has_real_derivative_exp(x: real):
    show(has_real_derivative(exp, exp(x), atreal(x)))
    o: abs(real(1)) <= 1 = by(linarith)
    for n in nat:
        assert abs(real(1)) <= 1, by(o)
    for t in real:
        assert real_sums(lambda i: 1 * power(t, i) / of_nat(fact(i)), exp(t), from_(0)), by(L.exp_sums_unit)
    return by(L.exp_type_has_real_derivative)


@theorem(theory="transcendentals")
def real_exp_add(x: real, y: real):
    show(exp(x + y) == exp(x) * exp(y))
    s0: real_sums(lambda i: 1 * power(real(0), i) / of_nat(fact(i)), exp(0), from_(0)) = L.exp_sums_unit
    o: real(1) == 1 = L.eq_refl
    e0: exp(0) == 1 = by(L.exp_type_at_zero, s0, o)
    n0: -real(0) == 0 = by(linarith)
    for u in real:
        for t in real:
            i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
            k: has_real_derivative(lambda t: u, 0, atreal(t)) = L.has_real_derivative_const
            a: has_real_derivative(lambda t: t + u, 1 + 0, atreal(t)) = by(L.has_real_derivative_add, i, k)
            m0: has_real_derivative(lambda t: -t, -1, atreal(t)) = by(L.has_real_derivative_neg, i)
            m: has_real_derivative(uminus, -1, atreal(t)) = by(m0)
            e1: has_real_derivative(exp, exp(t + u), atreal(t + u)) = L.has_real_derivative_exp
            e2: has_real_derivative(exp, exp(-t), atreal(-t)) = L.has_real_derivative_exp
            c1: has_real_derivative(lambda t: exp(t + u), exp(t + u) * (1 + 0), atreal(t)) = by(L.real_diff_chain_atreal, a, e1)
            c2: has_real_derivative(lambda t: exp(-t), exp(-t) * -1, atreal(t)) = by(L.real_diff_chain_atreal, m, e2)
            p: has_real_derivative(lambda t: exp(t + u) * exp(-t), exp(t + u) * (exp(-t) * -1) + exp(t + u) * (1 + 0) * exp(-t), atreal(t)) = by(L.has_real_derivative_mul_atreal, c1, c2)
            z: exp(t + u) * (exp(-t) * -1) + exp(t + u) * (1 + 0) * exp(-t) == 0 = L.real_deriv_cancel
            assert has_real_derivative(lambda t: exp(t + u) * exp(-t), 0, atreal(t)), by(z, p)
        ex: any(all(exp(t + u) * exp(-t) == c for t in real) for c in real) = L.real_derivative_zero_const
        c0 = choose(ex)
        hc: all(exp(t + u) * exp(-t) == c0 for t in real)
        q1: exp(x + u) * exp(-x) == c0 = by(hc)
        q2: exp(0 + u) * exp(-0) == c0 = by(hc)
        q: exp(x + u) * exp(-x) == exp(0 + u) * exp(-0) = by(linarith, q1, q2)
        r: 0 + u == u = by(linarith)
        assert exp(x + u) * exp(-x) == exp(0 + u) * exp(-0) == exp(u) * exp(-0) == exp(u) * exp(0) == exp(u) * 1 == exp(u), by(q, r, n0, e0, L.real_mul_rid)
    h: all(exp(x + u) * exp(-x) == exp(u) for u in real) = auto
    h1: exp(x + y) * exp(-x) == exp(y) = by(h)
    h2: exp(x + 0) * exp(-x) == exp(0) = by(h)
    x0: x + 0 == x = by(linarith)
    h3: exp(x) * exp(-x) == exp(x + 0) * exp(-x) == exp(0) == 1 = by(x0, h2, e0)
    assert exp(x + y) == exp(x + y) * 1 == exp(x + y) * (exp(x) * exp(-x)) == exp(x) * (exp(x + y) * exp(-x)) == exp(x) * exp(y), by(L.real_mul_rid, h3, L.real_mul_swap3, h1)


@theorem(theory="transcendentals")
def cos_type_sums(x: real):
    show(real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)), cos(x), from_(0)))
    for n in nat:
        assert abs(IF(even(n), power(real(-1), nat_divide(n, 2)), 0)) <= 1, by(L.cos_coeff_bound)
    r: any(real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)), l, from_(0)) for l in real) = L.exp_type_summable
    l = choose(r)
    hl: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)), l, from_(0))
    for n in nat:
        m: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0) == IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)) = L.if_mul_div
        assert IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)) == IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), by(auto)
    hd: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), l, from_(0)) = by(L.real_sums_ext, hl)
    e: cos(x) == infsum(from_(0), lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0)) == l = by(L.cos_def, L.infsum_unique)
    return by(e, hl)


@theorem(theory="transcendentals")
def cos_sums(x: real):
    show(real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), cos(x), from_(0)))
    h: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)), cos(x), from_(0)) = L.cos_type_sums
    for n in nat:
        m: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0) == IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)) = L.if_mul_div
        assert IF(even(n), power(real(-1), nat_divide(n, 2)), 0) * power(x, n) / of_nat(fact(n)) == IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), by(auto)
    return by(L.real_sums_ext, h)


@theorem(theory="transcendentals")
def sin_type_sums(x: real):
    show(real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)), sin(x), from_(0)))
    for n in nat:
        assert abs(IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)))) <= 1, by(L.sin_coeff_bound)
    r: any(real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)), l, from_(0)) for l in real) = L.exp_type_summable
    l = choose(r)
    hl: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)), l, from_(0))
    for n in nat:
        m: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)) = L.if_zero_mul_div
        assert IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)) == IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), by(auto)
    hd: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), l, from_(0)) = by(L.real_sums_ext, hl)
    e: sin(x) == infsum(from_(0), lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)))) == l = by(L.sin_def, L.infsum_unique)
    return by(e, hl)


@theorem(theory="transcendentals")
def sin_sums(x: real):
    show(real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), sin(x), from_(0)))
    h: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)), sin(x), from_(0)) = L.sin_type_sums
    for n in nat:
        m: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)) = L.if_zero_mul_div
        assert IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2))) * power(x, n) / of_nat(fact(n)) == IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), by(auto)
    return by(L.real_sums_ext, h)


@theorem(theory="transcendentals")
def has_real_derivative_sin(x: real):
    show(has_real_derivative(sin, cos(x), atreal(x)))
    for n in nat:
        assert abs(IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)))) <= 1, by(L.sin_coeff_bound)
    for t in real:
        assert real_sums(lambda i: IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(t, i) / of_nat(fact(i)), sin(t), from_(0)), by(L.sin_type_sums)
    for t in real:
        h: real_sums(lambda i: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(t, i) / of_nat(fact(i)), cos(t), from_(0)) = L.cos_type_sums
        for i in nat:
            s: IF(even(Suc(i)), 0, power(real(-1), nat_divide(Suc(i) - 1, 2))) == IF(even(i), power(real(-1), nat_divide(i, 2)), 0) = L.sin_coeff_Suc
            s1: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) == IF(even(Suc(i)), 0, power(real(-1), nat_divide(Suc(i) - 1, 2))) = by(linarith, s)
            assert IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(t, i) / of_nat(fact(i)) == IF(even(Suc(i)), 0, power(real(-1), nat_divide(Suc(i) - 1, 2))) * power(t, i) / of_nat(fact(i)) == IF(even(Suc(i)), 0, power(real(-1), nat_divide(Suc(i) - 1, 2))) * power(t, i) / of_nat(fact(i)), by(s1, L.eq_refl)
        assert real_sums(lambda i: IF(even(Suc(i)), 0, power(real(-1), nat_divide(Suc(i) - 1, 2))) * power(t, i) / of_nat(fact(i)), cos(t), from_(0)), by(L.real_sums_ext, h)
    return by(L.exp_type_has_real_derivative)


@theorem(theory="transcendentals")
def has_real_derivative_cos(x: real):
    show(has_real_derivative(cos, -sin(x), atreal(x)))
    for n in nat:
        assert abs(IF(even(n), power(real(-1), nat_divide(n, 2)), 0)) <= 1, by(L.cos_coeff_bound)
    for t in real:
        assert real_sums(lambda i: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(t, i) / of_nat(fact(i)), cos(t), from_(0)), by(L.cos_type_sums)
    for t in real:
        h0: real_sums(lambda i: IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(t, i) / of_nat(fact(i)), sin(t), from_(0)) = L.sin_type_sums
        h: real_sums(lambda i: -(IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(t, i) / of_nat(fact(i))), -sin(t), from_(0)) = by(L.real_series_neg, h0)
        for i in nat:
            s: IF(even(Suc(i)), power(real(-1), nat_divide(Suc(i), 2)), 0) == -IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) = L.cos_coeff_Suc
            s1: -IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) == IF(even(Suc(i)), power(real(-1), nat_divide(Suc(i), 2)), 0) = by(linarith, s)
            assert -(IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(t, i) / of_nat(fact(i))) == -IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(t, i) / of_nat(fact(i)) == IF(even(Suc(i)), power(real(-1), nat_divide(Suc(i), 2)), 0) * power(t, i) / of_nat(fact(i)), by(L.neg_mul_div, s1)
        assert real_sums(lambda i: IF(even(Suc(i)), power(real(-1), nat_divide(Suc(i), 2)), 0) * power(t, i) / of_nat(fact(i)), -sin(t), from_(0)), by(L.real_sums_ext, h)
    return by(L.exp_type_has_real_derivative)


@theorem(theory="transcendentals")
def real_square_sum_zero(a: real, b: real):
    given(h=a * a + b * b == 0)
    show(a == 0 and b == 0)
    p: 0 <= a * a = by(nlinarith, a)
    q: 0 <= b * b = by(nlinarith, b)
    a1: a * a == 0 = by(linarith, h, p, q)
    b1: b * b == 0 = by(linarith, h, p, q)
    a2: a == 0 = by(nlinarith, a1)
    b2: b == 0 = by(nlinarith, b1)
    return by(L.conjI, a2, b2)


@theorem(theory="transcendentals")
def real_rotation_deriv(a: real, b: real):
    show(a * b + b * a + (b * -a + -a * b) == 0)
    return ring


@theorem(theory="transcendentals")
def rotation_const(f: Fn[real, real], g: Fn[real, real], x: real):
    given(hf=all(has_real_derivative(f, g(x), atreal(x)) for x in real), hg=all(has_real_derivative(g, -f(x), atreal(x)) for x in real))
    show(f(x) * f(x) + g(x) * g(x) == f(0) * f(0) + g(0) * g(0))
    for t in real:
        a: has_real_derivative(f, g(t), atreal(t)) = by(hf)
        b: has_real_derivative(g, -f(t), atreal(t)) = by(hg)
        a2: has_real_derivative(lambda t: f(t) * f(t), f(t) * g(t) + g(t) * f(t), atreal(t)) = by(L.has_real_derivative_mul_atreal, a, a)
        b2: has_real_derivative(lambda t: g(t) * g(t), g(t) * -f(t) + -f(t) * g(t), atreal(t)) = by(L.has_real_derivative_mul_atreal, b, b)
        c: has_real_derivative(lambda t: f(t) * f(t) + g(t) * g(t), f(t) * g(t) + g(t) * f(t) + (g(t) * -f(t) + -f(t) * g(t)), atreal(t)) = by(L.has_real_derivative_add, a2, b2)
        z: f(t) * g(t) + g(t) * f(t) + (g(t) * -f(t) + -f(t) * g(t)) == 0 = L.real_rotation_deriv
        assert has_real_derivative(lambda t: f(t) * f(t) + g(t) * g(t), 0, atreal(t)), by(z, c)
    ex: any(all(f(t) * f(t) + g(t) * g(t) == c for t in real) for c in real) = L.real_derivative_zero_const
    c0 = choose(ex)
    hc: all(f(t) * f(t) + g(t) * g(t) == c0 for t in real)
    q1: f(x) * f(x) + g(x) * g(x) == c0 = by(hc)
    q2: f(0) * f(0) + g(0) * g(0) == c0 = by(hc)
    return by(linarith, q1, q2)


@theorem(theory="transcendentals")
def rotation_zero(f: Fn[real, real], g: Fn[real, real]):
    given(hf=all(has_real_derivative(f, g(x), atreal(x)) for x in real), hg=all(has_real_derivative(g, -f(x), atreal(x)) for x in real), f0=f(0) == 0, g0=g(0) == 0)
    show(all(f(x) == 0 and g(x) == 0 for x in real))
    for x in real:
        c: f(x) * f(x) + g(x) * g(x) == f(0) * f(0) + g(0) * g(0) = by(L.rotation_const, hf, hg)
        z: f(0) * f(0) + g(0) * g(0) == 0 * 0 + 0 * 0 == 0 = by((f0, g0), ring)
        c1: f(x) * f(x) + g(x) * g(x) == 0 = by(linarith, c, z)
        assert f(x) == 0 and g(x) == 0, by(L.real_square_sum_zero, c1)


@theorem(theory="transcendentals")
def sin_circle(x: real):
    show(power(sin(x), 2) + power(cos(x), 2) == 1)
    for t in real:
        assert has_real_derivative(sin, cos(t), atreal(t)), by(L.has_real_derivative_sin)
    for t in real:
        assert has_real_derivative(cos, -sin(t), atreal(t)), by(L.has_real_derivative_cos)
    zs: real_sums(lambda i: IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(real(0), i) / of_nat(fact(i)), sin(0), from_(0)) = L.sin_type_sums
    zc: real_sums(lambda i: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(real(0), i) / of_nat(fact(i)), cos(0), from_(0)) = L.cos_type_sums
    s1: IF(even(nat(0)), 0, power(real(-1), nat_divide(nat(0) - 1, 2))) == 0 = L.sin_coeff_0
    c1: IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == 1 = L.cos_coeff_0
    s0: sin(0) == 0 = by(L.exp_type_at_zero, zs, s1)
    c0: cos(0) == 1 = by(L.exp_type_at_zero, zc, c1)
    r: sin(x) * sin(x) + cos(x) * cos(x) == sin(0) * sin(0) + cos(0) * cos(0) = L.rotation_const
    z: sin(0) * sin(0) + cos(0) * cos(0) == 0 * 0 + 1 * 1 == 1 = by((s0, c0), ring)
    assert power(sin(x), 2) + power(cos(x), 2) == sin(x) * sin(x) + cos(x) * cos(x) == 1, by(ring, (r, z))


@theorem(theory="transcendentals")
def rotation_unique(a: real, b: real, f: Fn[real, real], g: Fn[real, real]):
    given(hf=all(has_real_derivative(f, g(x), atreal(x)) for x in real), hg=all(has_real_derivative(g, -f(x), atreal(x)) for x in real), fa=f(0) == a, gb=g(0) == b)
    show(all(f(x) == a * cos(x) + b * sin(x) and g(x) == b * cos(x) - a * sin(x) for x in real))
    zs: real_sums(lambda i: IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(real(0), i) / of_nat(fact(i)), sin(0), from_(0)) = L.sin_type_sums
    zc: real_sums(lambda i: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(real(0), i) / of_nat(fact(i)), cos(0), from_(0)) = L.cos_type_sums
    s1: IF(even(nat(0)), 0, power(real(-1), nat_divide(nat(0) - 1, 2))) == 0 = L.sin_coeff_0
    c1: IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == 1 = L.cos_coeff_0
    s0: sin(0) == 0 = by(L.exp_type_at_zero, zs, s1)
    c0: cos(0) == 1 = by(L.exp_type_at_zero, zc, c1)
    for t in real:
        h: has_real_derivative(f, g(t), atreal(t)) = by(hf)
        ds: has_real_derivative(sin, cos(t), atreal(t)) = L.has_real_derivative_sin
        dc: has_real_derivative(cos, -sin(t), atreal(t)) = L.has_real_derivative_cos
        d1: has_real_derivative(lambda t: a * cos(t), a * -sin(t), atreal(t)) = by(L.has_real_derivative_lmul_atreal, dc)
        d2: has_real_derivative(lambda t: b * sin(t), b * cos(t), atreal(t)) = by(L.has_real_derivative_lmul_atreal, ds)
        d3: has_real_derivative(lambda t: a * cos(t) + b * sin(t), a * -sin(t) + b * cos(t), atreal(t)) = by(L.has_real_derivative_add, d1, d2)
        d4: has_real_derivative(lambda t: f(t) - (a * cos(t) + b * sin(t)), g(t) - (a * -sin(t) + b * cos(t)), atreal(t)) = by(L.has_real_derivative_sub, h, d3)
        e: g(t) - (a * -sin(t) + b * cos(t)) == g(t) - (b * cos(t) - a * sin(t)) = ring
        assert has_real_derivative(lambda t: f(t) - (a * cos(t) + b * sin(t)), g(t) - (b * cos(t) - a * sin(t)), atreal(t)), by(e, d4)
    for t in real:
        h: has_real_derivative(g, -f(t), atreal(t)) = by(hg)
        ds: has_real_derivative(sin, cos(t), atreal(t)) = L.has_real_derivative_sin
        dc: has_real_derivative(cos, -sin(t), atreal(t)) = L.has_real_derivative_cos
        d1: has_real_derivative(lambda t: b * cos(t), b * -sin(t), atreal(t)) = by(L.has_real_derivative_lmul_atreal, dc)
        d2: has_real_derivative(lambda t: a * sin(t), a * cos(t), atreal(t)) = by(L.has_real_derivative_lmul_atreal, ds)
        d3: has_real_derivative(lambda t: b * cos(t) - a * sin(t), b * -sin(t) - a * cos(t), atreal(t)) = by(L.has_real_derivative_sub, d1, d2)
        d4: has_real_derivative(lambda t: g(t) - (b * cos(t) - a * sin(t)), -f(t) - (b * -sin(t) - a * cos(t)), atreal(t)) = by(L.has_real_derivative_sub, h, d3)
        e: -f(t) - (b * -sin(t) - a * cos(t)) == -(f(t) - (a * cos(t) + b * sin(t))) = ring
        assert has_real_derivative(lambda t: g(t) - (b * cos(t) - a * sin(t)), -(f(t) - (a * cos(t) + b * sin(t))), atreal(t)), by(e, d4)
    u: f(0) - (a * cos(0) + b * sin(0)) == a - (a * 1 + b * 0) == 0 = by((fa, s0, c0), ring)
    v: g(0) - (b * cos(0) - a * sin(0)) == b - (b * 1 - a * 0) == 0 = by((gb, s0, c0), ring)
    ra: all(f(x) - (a * cos(x) + b * sin(x)) == 0 and g(x) - (b * cos(x) - a * sin(x)) == 0 for x in real) = L.rotation_zero
    for x in real:
        r: f(x) - (a * cos(x) + b * sin(x)) == 0 and g(x) - (b * cos(x) - a * sin(x)) == 0 = by(ra)
        r1: f(x) == a * cos(x) + b * sin(x) = by(linarith, r)
        r2: g(x) == b * cos(x) - a * sin(x) = by(linarith, r)
        assert f(x) == a * cos(x) + b * sin(x) and g(x) == b * cos(x) - a * sin(x), by(L.conjI, r1, r2)


@theorem(theory="transcendentals")
def sin_cos_add(x: real, y: real):
    show(sin(x + y) == sin(y) * cos(x) + cos(y) * sin(x) and cos(x + y) == cos(y) * cos(x) - sin(y) * sin(x))
    for t in real:
        i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
        k: has_real_derivative(lambda t: y, 0, atreal(t)) = L.has_real_derivative_const
        a: has_real_derivative(lambda t: t + y, 1 + 0, atreal(t)) = by(L.has_real_derivative_add, i, k)
        s: has_real_derivative(sin, cos(t + y), atreal(t + y)) = L.has_real_derivative_sin
        c: has_real_derivative(lambda t: sin(t + y), cos(t + y) * (1 + 0), atreal(t)) = by(L.real_diff_chain_atreal, a, s)
        e: cos(t + y) * (1 + 0) == cos(t + y) = L.real_mul_one_add_zero
        assert has_real_derivative(lambda t: sin(t + y), cos(t + y), atreal(t)), by(e, c)
    for t in real:
        i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
        k: has_real_derivative(lambda t: y, 0, atreal(t)) = L.has_real_derivative_const
        a: has_real_derivative(lambda t: t + y, 1 + 0, atreal(t)) = by(L.has_real_derivative_add, i, k)
        s: has_real_derivative(cos, -sin(t + y), atreal(t + y)) = L.has_real_derivative_cos
        c: has_real_derivative(lambda t: cos(t + y), -sin(t + y) * (1 + 0), atreal(t)) = by(L.real_diff_chain_atreal, a, s)
        e: -sin(t + y) * (1 + 0) == -sin(t + y) = L.real_mul_one_add_zero
        assert has_real_derivative(lambda t: cos(t + y), -sin(t + y), atreal(t)), by(e, c)
    z: 0 + y == y = by(linarith)
    s1: sin(0 + y) == sin(y) == sin(y) = by(z, L.eq_refl)
    c1: cos(0 + y) == cos(y) == cos(y) = by(z, L.eq_refl)
    ra: all(sin(x + y) == sin(y) * cos(x) + cos(y) * sin(x) and cos(x + y) == cos(y) * cos(x) - sin(y) * sin(x) for x in real) = L.rotation_unique
    return by(ra)


@theorem(theory="transcendentals")
def sin_cos_neg(x: real):
    show(sin(-x) == -sin(x) and -cos(-x) == -cos(x))
    zs: real_sums(lambda i: IF(even(i), 0, power(real(-1), nat_divide(i - 1, 2))) * power(real(0), i) / of_nat(fact(i)), sin(0), from_(0)) = L.sin_type_sums
    zc: real_sums(lambda i: IF(even(i), power(real(-1), nat_divide(i, 2)), 0) * power(real(0), i) / of_nat(fact(i)), cos(0), from_(0)) = L.cos_type_sums
    s1: IF(even(nat(0)), 0, power(real(-1), nat_divide(nat(0) - 1, 2))) == 0 = L.sin_coeff_0
    c1: IF(even(nat(0)), power(real(-1), nat_divide(nat(0), 2)), 0) == 1 = L.cos_coeff_0
    s0: sin(0) == 0 = by(L.exp_type_at_zero, zs, s1)
    c0: cos(0) == 1 = by(L.exp_type_at_zero, zc, c1)
    for t in real:
        i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
        m0: has_real_derivative(lambda t: -t, -1, atreal(t)) = by(L.has_real_derivative_neg, i)
        m: has_real_derivative(uminus, -1, atreal(t)) = by(m0)
        s: has_real_derivative(sin, cos(-t), atreal(-t)) = L.has_real_derivative_sin
        c: has_real_derivative(lambda t: sin(-t), cos(-t) * -1, atreal(t)) = by(L.real_diff_chain_atreal, m, s)
        e: cos(-t) * -1 == -cos(-t) = by(linarith)
        assert has_real_derivative(lambda t: sin(-t), -cos(-t), atreal(t)), by(e, c)
    for t in real:
        i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
        m0: has_real_derivative(lambda t: -t, -1, atreal(t)) = by(L.has_real_derivative_neg, i)
        m: has_real_derivative(uminus, -1, atreal(t)) = by(m0)
        s: has_real_derivative(cos, -sin(-t), atreal(-t)) = L.has_real_derivative_cos
        c: has_real_derivative(lambda t: cos(-t), -sin(-t) * -1, atreal(t)) = by(L.real_diff_chain_atreal, m, s)
        d: has_real_derivative(lambda t: -cos(-t), -(-sin(-t) * -1), atreal(t)) = by(L.has_real_derivative_neg, c)
        e: -(-sin(-t) * -1) == -sin(-t) = by(linarith)
        assert has_real_derivative(lambda t: -cos(-t), -sin(-t), atreal(t)), by(e, d)
    z: -real(0) == 0 = by(linarith)
    s2: sin(-0) == sin(0) == 0 = by(z, s0)
    c2: -cos(-0) == -cos(0) == -1 = by(z, c0)
    ra: all(sin(-x) == 0 * cos(x) + -1 * sin(x) and -cos(-x) == -1 * cos(x) - 0 * sin(x) for x in real) = L.rotation_unique
    r: sin(-x) == 0 * cos(x) + -1 * sin(x) and -cos(-x) == -1 * cos(x) - 0 * sin(x) = by(ra)
    a: sin(-x) == -sin(x) = by(linarith, r)
    b: -cos(-x) == -cos(x) = by(linarith, r)
    return by(L.conjI, a, b)


@theorem(theory="transcendentals")
def sin_add(x: real, y: real):
    show(sin(x + y) == sin(x) * cos(y) + cos(x) * sin(y))
    h: sin(x + y) == sin(y) * cos(x) + cos(y) * sin(x) and cos(x + y) == cos(y) * cos(x) - sin(y) * sin(x) = L.sin_cos_add
    return by(linarith, h)


@theorem(theory="transcendentals")
def cos_add(x: real, y: real):
    show(cos(x + y) == cos(x) * cos(y) - sin(x) * sin(y))
    h: sin(x + y) == sin(y) * cos(x) + cos(y) * sin(x) and cos(x + y) == cos(y) * cos(x) - sin(y) * sin(x) = L.sin_cos_add
    return by(linarith, h)


@theorem(theory="transcendentals")
def sin_neg(x: real):
    show(sin(-x) == -sin(x))
    h: sin(-x) == -sin(x) and -cos(-x) == -cos(x) = L.sin_cos_neg
    return by(linarith, h)


@theorem(theory="transcendentals")
def cos_neg(x: real):
    show(cos(-x) == cos(x))
    h: sin(-x) == -sin(x) and -cos(-x) == -cos(x) = L.sin_cos_neg
    return by(linarith, h)


@theorem(theory="transcendentals")
def sin_nearzero():
    show(any(0 < x and all(implies(0 < y, implies(y <= x, 0 < sin(y))) for y in real) for x in real))
    d0: has_real_derivative(sin, cos(0), atreal(0)) = L.has_real_derivative_sin
    c0: cos(0) == 1 = L.cos_at_zero_one
    s0: sin(0) == 0 = L.sin_at_zero
    t: tendsto_real(lambda x: (sin(x) - sin(0)) / (x - 0), cos(0), atreal(0)) = by(L.has_real_derivative_atreal, d0)
    a: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs((sin(x) - sin(0)) / (x - 0) - cos(0)) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal, t)
    o: 0 < real(1) = by(linarith)
    ex: any(0 < d and all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs((sin(x) - sin(0)) / (x - 0) - cos(0)) < 1)) for x in real) for d in real) = by(a, o)
    d = choose(ex)
    dp: 0 < d = L.conjD1
    da: all(implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs((sin(x) - sin(0)) / (x - 0) - cos(0)) < 1)) for x in real) = L.conjD2
    for y in real:
        if 0 < y:
            if y <= d / 2:
                yp: 0 < y
                yd: y <= d / 2
                y1: 0 < abs(y - 0) = by(linarith, yp)
                y2: abs(y - 0) < d = by(linarith, dp, yp, yd)
                q: abs((sin(y) - sin(0)) / (y - 0) - cos(0)) < 1 = by(da, y1, y2)
                q1: 0 < (sin(y) - sin(0)) / (y - 0) = by(linarith, q, c0)
                q2: 0 < y - 0 = by(linarith, yp)
                q3: 0 * (y - 0) < sin(y) - sin(0) = by(L.real_lt_rdiv_eq, q2, q1)
                assert 0 < sin(y), by(linarith, q3, s0)
    h: 0 < d / 2 = by(linarith, dp)
    k: all(implies(0 < y, implies(y <= d / 2, 0 < sin(y))) for y in real) = auto
    w: 0 < d / 2 and all(implies(0 < y, implies(y <= d / 2, 0 < sin(y))) for y in real) = by(L.conjI, h, k)
    assert any(0 < x and all(implies(0 < y, implies(y <= x, 0 < sin(y))) for y in real) for x in real), by(witness=d / 2)


@theorem(theory="transcendentals")
def sin_sub_mul_cos_pos(u: real):
    given(h0=0 <= u, h1=u <= pi)
    show(u * cos(u) <= sin(u))
    for t in real:
        if t in real_closed_interval(0, u):
            i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
            s: has_real_derivative(sin, cos(t), atreal(t)) = L.has_real_derivative_sin
            c: has_real_derivative(cos, -sin(t), atreal(t)) = L.has_real_derivative_cos
            m: has_real_derivative(lambda t: t * cos(t), t * -sin(t) + 1 * cos(t), atreal(t)) = by(L.has_real_derivative_mul_atreal, i, c)
            d: has_real_derivative(lambda t: sin(t) - t * cos(t), cos(t) - (t * -sin(t) + 1 * cos(t)), atreal(t)) = by(L.has_real_derivative_sub, s, m)
            e: cos(t) - (t * -sin(t) + 1 * cos(t)) == t * sin(t) = ring
            d1: has_real_derivative(lambda t: sin(t) - t * cos(t), t * sin(t), atreal(t)) = by(e, d)
            assert has_real_derivative(lambda t: sin(t) - t * cos(t), t * sin(t), within(atreal(t), real_closed_interval(0, u))), by(L.has_real_derivative_atreal_within, d1)
    ex: any(x in real_closed_interval(0, u) and (sin(u) - u * cos(u)) - (sin(0) - 0 * cos(0)) == x * sin(x) * (u - 0) for x in real) = by(L.real_mvt_very_simple, h0)
    x = choose(ex)
    xi: x in real_closed_interval(0, u) = L.conjD1
    xe: (sin(u) - u * cos(u)) - (sin(0) - 0 * cos(0)) == x * sin(x) * (u - 0) = L.conjD2
    xs: x in {p for p in real if 0 <= p and p <= u} = by(L.real_closed_interval_def, xi)
    xb: 0 <= x and x <= u = by(L.member_collect, xs)
    x1: 0 <= x = by(L.conjD1, xb)
    x2: x <= pi = by(linarith, xb, h1)
    sp: 0 <= sin(x) = by(L.sin_pos_pi_le, x1, x2)
    p: 0 <= x * sin(x) = by(L.real_le_mul, x1, sp)
    u0: 0 <= u - 0 = by(linarith, h0)
    p1: 0 <= x * sin(x) * (u - 0) = by(L.real_le_mul, p, u0)
    z: 0 * cos(0) == 0 = L.real_mul_lzero
    s0: sin(0) == 0 = L.sin_at_zero
    return by(linarith, xe, p1, s0, z)


@theorem(theory="transcendentals")
def cos_pos_imp_lt_pi2(u: real):
    given(h1=-pi < u, h2=u < pi, hc=0 < cos(u))
    show(-(pi / 2) < u and u < pi / 2)
    p: 0 < pi = L.pi_pos
    if pi / 2 <= u:
        a: pi / 2 <= u
        s: sin(pi / 2 - u) == cos(u) = L.cos_sin
        n: sin(-(u - pi / 2)) == -sin(u - pi / 2) = L.sin_neg
        z: -(u - pi / 2) == pi / 2 - u = by(linarith)
        n1: sin(pi / 2 - u) == sin(-(u - pi / 2)) == -sin(u - pi / 2) = by(z, n)
        b1: 0 <= u - pi / 2 = by(linarith, a)
        b2: u - pi / 2 <= pi = by(linarith, h2, p)
        q: 0 <= sin(u - pi / 2) = by(L.sin_pos_pi_le, b1, b2)
        x: u < pi / 2 = by(linarith, s, n1, q, hc)
    else:
        x: u < pi / 2 = by(linarith)
    if u <= -(pi / 2):
        a: u <= -(pi / 2)
        s: sin(pi / 2 - u) == cos(u) = L.cos_sin
        m: sin(-(u + pi / 2) + pi) == -sin(-(u + pi / 2)) = L.sin_periodic_pi
        z: -(u + pi / 2) + pi == pi / 2 - u = by(linarith)
        b1: 0 <= -(u + pi / 2) = by(linarith, a)
        b2: -(u + pi / 2) <= pi = by(linarith, h1, p)
        q: 0 <= sin(-(u + pi / 2)) = by(L.sin_pos_pi_le, b1, b2)
        m1: sin(pi / 2 - u) == sin(-(u + pi / 2) + pi) == -sin(-(u + pi / 2)) = by(z, m)
        y: -(pi / 2) < u = by(linarith, s, m1, q, hc)
    else:
        y: -(pi / 2) < u = by(linarith)
    return by(L.conjI, y, x)


@theorem(theory="transcendentals")
def real_cos_add_factor(a: real, b: real, x: real, y: real):
    show(a * b - x * a * (y * b) == a * b * (1 - x * y))
    return ring


@theorem(theory="transcendentals")
def has_real_derivative_log(x: real):
    given(hx=0 < x)
    show(has_real_derivative(log, real_inverse(x), atreal(x)))
    e: exp(log(x)) == x = L.exp_log
    o: real_open(real_open_interval(log(x) - 1, log(x) + 1)) = L.real_open_real_interval
    a1: log(x) - 1 < log(x) = by(linarith)
    a2: log(x) < log(x) + 1 = by(linarith)
    a3: log(x) - 1 < log(x) and log(x) < log(x) + 1 = by(L.conjI, a1, a2)
    i: log(x) in real_open_interval(log(x) - 1, log(x) + 1) = by(L.in_real_open_interval, a3)
    c: real_continuous_on(exp, real_open_interval(log(x) - 1, log(x) + 1)) = L.real_continuous_on_exp
    for t in real:
        if t in real_open_interval(log(x) - 1, log(x) + 1):
            assert log(exp(t)) == t, by(L.log_exp)
    d0: has_real_derivative(exp, exp(log(x)), atreal(log(x))) = L.has_real_derivative_exp
    d: has_real_derivative(exp, x, atreal(log(x))) = by(e, d0)
    n: ~(x == 0) = by(arith, hx)
    return by(L.has_real_derivative_inverse_strong_x, o, i, c, d, n, e)


@theorem(theory="transcendentals")
def has_real_derivative_atn(x: real):
    show(has_real_derivative(atn, real_inverse(1 + power(x, 2)), atreal(x)))
    e: tan(atn(x)) == x = L.atn_tan
    b: abs(atn(x)) < pi / 2 = L.atn_bound
    o: real_open(real_open_interval(-(pi / 2), pi / 2)) = L.real_open_real_interval
    a1: -(pi / 2) < atn(x) = by(linarith, b)
    a2: atn(x) < pi / 2 = by(linarith, b)
    a3: -(pi / 2) < atn(x) and atn(x) < pi / 2 = by(L.conjI, a1, a2)
    i: atn(x) in real_open_interval(-(pi / 2), pi / 2) = by(L.in_real_open_interval, a3)
    for t in real:
        if t in real_open_interval(-(pi / 2), pi / 2):
            ti: t in real_open_interval(-(pi / 2), pi / 2)
            t3: -(pi / 2) < t and t < pi / 2 = by(L.in_real_open_interval, ti)
            t1: -(pi / 2) < t = by(L.conjD1, t3)
            t2: t < pi / 2 = by(L.conjD2, t3)
            p: 0 < cos(t) = by(L.cos_pos_pi, t1, t2)
            assert ~(cos(t) == 0), by(arith, p)
    c: real_continuous_on(tan, real_open_interval(-(pi / 2), pi / 2)) = L.real_continuous_on_tan
    for t in real:
        if t in real_open_interval(-(pi / 2), pi / 2):
            ti: t in real_open_interval(-(pi / 2), pi / 2)
            t3: -(pi / 2) < t and t < pi / 2 = by(L.in_real_open_interval, ti)
            t1: -(pi / 2) < t = by(L.conjD1, t3)
            t2: t < pi / 2 = by(L.conjD2, t3)
            assert atn(tan(t)) == t, by(L.tan_atn, t1, t2)
    p: 0 < cos(atn(x)) = by(L.cos_pos_pi, a1, a2)
    nz: ~(cos(atn(x)) == 0) = by(arith, p)
    d0: has_real_derivative(tan, power(sec(atn(x)), 2), atreal(atn(x))) = by(L.has_real_derivative_tan, nz)
    s: 1 + power(tan(atn(x)), 2) == power(sec(atn(x)), 2) = by(L.tan_sec, nz)
    s1: power(sec(atn(x)), 2) == 1 + power(tan(atn(x)), 2) == 1 + power(x, 2) = by(s, e)
    d: has_real_derivative(tan, 1 + power(x, 2), atreal(atn(x))) = by(s1, d0)
    q: 0 <= power(x, 2) = by(nlinarith, x)
    q1: 0 < 1 + power(x, 2) = by(linarith, q)
    n: ~(1 + power(x, 2) == 0) = by(arith, q1)
    return by(L.has_real_derivative_inverse_strong_x, o, i, c, d, n, e)


@theorem(theory="transcendentals")
def atn_le_x(x: real):
    given(hx=0 <= x)
    show(atn(x) <= x)
    e: tan(atn(x)) == x = L.atn_tan
    b: abs(atn(x)) < pi / 2 = L.atn_bound
    if atn(x) <= 0:
        u0: atn(x) <= 0
        assert atn(x) <= x, by(linarith, hx, u0)
    else:
        n: ~(atn(x) <= 0)
        u: 0 <= atn(x) = by(linarith, n)
        a1: -(pi / 2) < atn(x) = by(linarith, b)
        a2: atn(x) < pi / 2 = by(linarith, b)
        a3: atn(x) <= pi = by(linarith, u, a2)
        c: 0 < cos(atn(x)) = by(L.cos_pos_pi, a1, a2)
        s: atn(x) * cos(atn(x)) <= sin(atn(x)) = L.sin_sub_mul_cos_pos
        q: atn(x) <= sin(atn(x)) / cos(atn(x)) = by(L.real_le_rdiv_eq, c, s)
        t: tan(atn(x)) == sin(atn(x)) / cos(atn(x)) = L.tan_def
        assert atn(x) <= x, by(linarith, q, t, e)


@theorem(theory="transcendentals")
def atn_add_small(x: real, y: real):
    given(h=abs(x * y) < 1)
    show(atn(x) + atn(y) == atn((x + y) / (1 - x * y)))
    ex: tan(atn(x)) == x = L.atn_tan
    ey: tan(atn(y)) == y = L.atn_tan
    bx: abs(atn(x)) < pi / 2 = L.atn_bound
    by_: abs(atn(y)) < pi / 2 = L.atn_bound
    x1: -(pi / 2) < atn(x) = by(linarith, bx)
    x2: atn(x) < pi / 2 = by(linarith, bx)
    y1: -(pi / 2) < atn(y) = by(linarith, by_)
    y2: atn(y) < pi / 2 = by(linarith, by_)
    cx: 0 < cos(atn(x)) = by(L.cos_pos_pi, x1, x2)
    cy: 0 < cos(atn(y)) = by(L.cos_pos_pi, y1, y2)
    nx: ~(cos(atn(x)) == 0) = by(arith, cx)
    ny: ~(cos(atn(y)) == 0) = by(arith, cy)
    tx: tan(atn(x)) == sin(atn(x)) / cos(atn(x)) = L.tan_def
    ty: tan(atn(y)) == sin(atn(y)) / cos(atn(y)) = L.tan_def
    sx: sin(atn(x)) / cos(atn(x)) * cos(atn(x)) == sin(atn(x)) = by(L.real_div_rmul, nx)
    sy: sin(atn(y)) / cos(atn(y)) * cos(atn(y)) == sin(atn(y)) = by(L.real_div_rmul, ny)
    tx1: sin(atn(x)) / cos(atn(x)) == x = by(linarith, tx, ex)
    ty1: sin(atn(y)) / cos(atn(y)) == y = by(linarith, ty, ey)
    sx1: sin(atn(x)) == sin(atn(x)) / cos(atn(x)) * cos(atn(x)) == x * cos(atn(x)) = by(sx, tx1)
    sy1: sin(atn(y)) == sin(atn(y)) / cos(atn(y)) * cos(atn(y)) == y * cos(atn(y)) = by(sy, ty1)
    ca: cos(atn(x) + atn(y)) == cos(atn(x)) * cos(atn(y)) - sin(atn(x)) * sin(atn(y)) = L.cos_add
    cb: cos(atn(x)) * cos(atn(y)) - sin(atn(x)) * sin(atn(y)) == cos(atn(x)) * cos(atn(y)) - x * cos(atn(x)) * (y * cos(atn(y))) == cos(atn(x)) * cos(atn(y)) * (1 - x * y) = by((sx1, sy1), L.real_cos_add_factor)
    pp: 0 < cos(atn(x)) * cos(atn(y)) = by(L.real_lt_mul, cx, cy)
    pq: 0 < 1 - x * y = by(linarith, h)
    pr: 0 < cos(atn(x)) * cos(atn(y)) * (1 - x * y) = by(L.real_lt_mul, pp, pq)
    cp: 0 < cos(atn(x) + atn(y)) = by(linarith, ca, cb, pr)
    nc: ~(cos(atn(x) + atn(y)) == 0) = by(arith, cp)
    l1: -pi < atn(x) + atn(y) = by(linarith, x1, y1)
    l2: atn(x) + atn(y) < pi = by(linarith, x2, y2)
    r: -(pi / 2) < atn(x) + atn(y) and atn(x) + atn(y) < pi / 2 = by(L.cos_pos_imp_lt_pi2, l1, l2, cp)
    r1: -(pi / 2) < atn(x) + atn(y) = by(L.conjD1, r)
    r2: atn(x) + atn(y) < pi / 2 = by(L.conjD2, r)
    t: tan(atn(x) + atn(y)) == (tan(atn(x)) + tan(atn(y))) / (1 - tan(atn(x)) * tan(atn(y))) = by(L.tan_add, nx, ny, nc)
    f: atn(tan(atn(x) + atn(y))) == atn(x) + atn(y) = by(L.tan_atn, r1, r2)
    t1: (tan(atn(x)) + tan(atn(y))) / (1 - tan(atn(x)) * tan(atn(y))) == (x + y) / (1 - x * y) == (x + y) / (1 - x * y) = by((ex, ey), L.eq_refl)
    t2: tan(atn(x) + atn(y)) == (x + y) / (1 - x * y) = by(linarith, t, t1)
    t3: (x + y) / (1 - x * y) == tan(atn(x) + atn(y)) = by(linarith, t2)
    f1: atn((x + y) / (1 - x * y)) == atn(tan(atn(x) + atn(y))) == atn(x) + atn(y) = by(t3, f)
    return by(linarith, f1)


NEW: list[tuple[str, dict]] = [
    ("exp", {
        "name": "real_of_nat_Suc", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": "of_nat (Suc n) = of_nat n + (1::real)",
    }),
    ("real_of_nat_Suc", {
        "name": "real_of_nat_fact_pos", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": "(0::real) < of_nat (fact n)",
    }),
    ("real_of_nat_fact_pos", {
        "name": "real_of_nat_fact_Suc", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": "(of_nat::nat ⇒ real) (fact (Suc n)) = of_nat (Suc n) * of_nat (fact n)",
    }),
    ("real_of_nat_fact_Suc", {
        "name": "abs_ratio_half", "ty": "thm",
        "vars": {"a": "real", "b": "real", "t": "real"},
        "prop": "0 < b ⟶ 2 * abs a ≤ b ⟶ abs (a / b * t) ≤ 1 / 2 * abs t",
    }),
    ("abs_ratio_half", {
        "name": "real_frac_mul", "ty": "thm",
        "vars": {"a": "real", "b": "real", "c": "real", "d": "real"},
        "prop": "a * b / (c * d) = a / c * (b / d)",
    }),
    ("real_frac_mul", {
        "name": "exp_sums", "ty": "thm",
        "vars": {"x": "real"},
        "prop": "real_sums (λn. x ^ n / of_nat (fact n)) (exp x) (from 0)",
    }),
    ("exp_sums", {
        "name": "exp_type_term_bound", "ty": "thm",
        "vars": {"c": "real", "n": "nat", "r": "real", "x": "real"},
        "prop": [
            "abs c ≤ 1 ",
            "⟶ abs x ≤ r ⟶ abs (c * x ^ n / of_nat (fact n)) ≤ r ^ n / of_nat (fact n)",
        ],
    }),
    ("exp_type_term_bound", {
        "name": "exp_type_summable", "ty": "thm",
        "vars": {"c": "nat ⇒ real", "x": "real"},
        "prop": [
            "(∀n. abs (c n) ≤ 1) ",
            "⟶ (∃l. real_sums (λn. c n * x ^ n / of_nat (fact n)) l (from 0))",
        ],
    }),
    ("exp_type_summable", {
        "name": "sum_from_0_Suc", "ty": "thm",
        "vars": {"f": "nat ⇒ real", "n": "nat"},
        "prop": "sum ({0..Suc n}) f = sum ({0..n}) f + f (Suc n)",
    }),
    ("sum_from_0_Suc", {
        "name": "real_mul_div_cancel_left", "ty": "thm",
        "vars": {"a": "real", "b": "real", "c": "real", "p": "real"},
        "prop": "0 < a ⟶ 0 < b ⟶ c * (a * p) / (a * b) = c * p / b",
    }),
    ("real_mul_div_cancel_left", {
        "name": "exp_type_term_derivative", "ty": "thm",
        "vars": {"c": "real", "n": "nat", "s": "real set", "x": "real"},
        "prop": [
            "has_real_derivative (λt. c * t ^ n / of_nat (fact n)) ",
            "  (c * (of_nat n * x ^ (n - 1)) / of_nat (fact n)) ",
            "  (within (atreal x) s)",
        ],
    }),
    ("exp_type_term_derivative", {
        "name": "exp_type_term_shift", "ty": "thm",
        "vars": {"c": "real", "i": "nat", "x": "real"},
        "prop": [
            "c * (of_nat (Suc i) * x ^ (Suc i - 1)) / of_nat (fact (Suc i)) = ",
            "c * x ^ i / of_nat (fact i)",
        ],
    }),
    ("exp_type_term_shift", {
        "name": "zero_term", "ty": "thm",
        "vars": {"a": "real", "b": "real", "d": "real"},
        "prop": "a * (0 * b) / d = 0",
    }),
    ("zero_term", {
        "name": "exp_type_partial_shift", "ty": "thm",
        "vars": {"c": "nat ⇒ real", "n": "nat", "x": "real"},
        "prop": [
            "sum ({0..Suc n}) (λi. c i * (of_nat i * x ^ (i - 1)) / of_nat (fact i)) = ",
            "sum ({0..n}) (λi. c (Suc i) * x ^ i / of_nat (fact i))",
        ],
    }),
    ("exp_type_partial_shift", {
        "name": "exp_type_tail_bound", "ty": "thm",
        "vars": {"c": "nat ⇒ real", "l": "real", "n": "nat", "r": "real", "x": "real"},
        "prop": [
            "(∀n1. abs (c n1) ≤ 1) ",
            "⟶ abs x ≤ r ",
            "   ⟶ real_sums (λi. c i * x ^ i / of_nat (fact i)) l (from 0) ",
            "      ⟶ abs (l - sum ({0..n}) (λi. c i * x ^ i / of_nat (fact i))) ≤ ",
            "         exp r - sum ({0..n}) (λi. r ^ i / of_nat (fact i))",
        ],
    }),
    ("exp_type_tail_bound", {
        "name": "exp_partial_sums", "ty": "thm",
        "vars": {"e": "real", "r": "real"},
        "prop": "0 < e ⟶ (∃N. ∀n. N ≤ n ⟶ exp r - sum ({0..n}) (λi. r ^ i / of_nat (fact i)) < e)",
    }),
    ("exp_partial_sums", {
        "name": "exp_type_derivative_uniform", "ty": "thm",
        "vars": {"G": "real ⇒ real", "c": "nat ⇒ real", "e": "real", "r": "real"},
        "prop": [
            "0 < e ",
            "⟶ (∀n. abs (c n) ≤ 1) ",
            "   ⟶ (∀x. real_sums (λi. c (Suc i) * x ^ i / of_nat (fact i)) (G x) (from 0)) ",
            "      ⟶ (∃N. ∀n. ∀x. N ≤ n ∧ x ∈ real_open_interval (-r) r ",
            "                ⟶ abs ",
            "                     (sum (from 0 ∩ {0..n}) (λi. c i * (of_nat i * x ^ (i - 1)) / of_nat (fact i)) - ",
            "                      G x) ≤ ",
            "                   e)",
        ],
    }),
    ("exp_type_derivative_uniform", {
        "name": "exp_type_has_real_derivative", "ty": "thm",
        "vars": {"F": "real ⇒ real", "G": "real ⇒ real", "c": "nat ⇒ real", "x": "real"},
        "prop": [
            "(∀n. abs (c n) ≤ 1) ",
            "⟶ (∀t. real_sums (λi. c i * t ^ i / of_nat (fact i)) (F t) (from 0)) ",
            "   ⟶ (∀t. real_sums (λi. c (Suc i) * t ^ i / of_nat (fact i)) (G t) (from 0)) ",
            "      ⟶ has_real_derivative F (G x) (atreal x)",
        ],
    }),
    ("exp_type_has_real_derivative", {
        "name": "exp_type_at_zero", "ty": "thm",
        "vars": {"a": "real", "c": "nat ⇒ real", "l": "real"},
        "prop": "real_sums (λi. c i * 0 ^ i / of_nat (fact i)) l (from 0) ⟶ c 0 = a ⟶ l = a",
    }),
    ("exp_type_at_zero", {
        "name": "real_derivative_zero_eq", "ty": "thm",
        "vars": {"a": "real", "b": "real", "f": "real ⇒ real"},
        "prop": "(∀x. has_real_derivative f 0 (atreal x)) ⟶ f a = f b",
    }),
    ("real_derivative_zero_eq", {
        "name": "real_derivative_zero_const", "ty": "thm",
        "vars": {"f": "real ⇒ real"},
        "prop": "(∀x. has_real_derivative f 0 (atreal x)) ⟶ (∃c. ∀x. f x = c)",
    }),
    ("real_derivative_zero_const", {
        "name": "real_sums_ext", "ty": "thm",
        "vars": {"f": "nat ⇒ real", "g": "nat ⇒ real", "l": "real", "s": "nat set"},
        "prop": "(∀n. f n = g n) ⟶ real_sums f l s ⟶ real_sums g l s",
    }),
    ("real_sums_ext", {
        "name": "exp_sums_unit", "ty": "thm",
        "vars": {"x": "real"},
        "prop": "real_sums (λi. 1 * x ^ i / of_nat (fact i)) (exp x) (from 0)",
    }),
    ("exp_sums_unit", {
        "name": "real_deriv_cancel", "ty": "thm",
        "vars": {"a": "real", "b": "real"},
        "prop": "a * (b * -1) + a * (1 + 0) * b = 0",
    }),
    ("real_deriv_cancel", {
        "name": "real_mul_swap3", "ty": "thm",
        "vars": {"a": "real", "b": "real", "c": "real"},
        "prop": "a * (b * c) = b * (a * c)",
    }),
    ("real_mul_swap3", {
        "name": "if_mul_div", "ty": "thm",
        "vars": {"P": "bool", "a": "real", "b": "real", "d": "real"},
        "prop": "(if P then a * b / d else 0) = (if P then a else 0) * b / d",
    }),
    ("if_mul_div", {
        "name": "abs_neg_one_power", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": "abs (-(1::real) ^ n) = 1",
    }),
    ("abs_neg_one_power", {
        "name": "cos_coeff_bound", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": "abs (if even n then -(1::real) ^ (n DIV 2) else 0) ≤ 1",
    }),
    ("cos_coeff_bound", {
        "name": "cos_coeff_Suc", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": [
            "(if even (Suc n) then -(1::real) ^ (Suc n DIV 2) else 0) = ",
            "-(if even n then 0 else -1 ^ ((n - 1) DIV 2))",
        ],
    }),
    ("cos_coeff_Suc", {
        "name": "if_zero_mul_div", "ty": "thm",
        "vars": {"P": "bool", "a": "real", "b": "real", "d": "real"},
        "prop": "(if P then 0 else a * b / d) = (if P then 0 else a) * b / d",
    }),
    ("if_zero_mul_div", {
        "name": "sin_coeff_bound", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": "abs (if even n then (0::real) else -1 ^ ((n - 1) DIV 2)) ≤ 1",
    }),
    ("sin_coeff_bound", {
        "name": "sin_coeff_Suc", "ty": "thm",
        "vars": {"n": "nat"},
        "prop": [
            "(if even (Suc n) then (0::real) else -1 ^ ((Suc n - 1) DIV 2)) = ",
            "(if even n then -1 ^ (n DIV 2) else 0)",
        ],
    }),
    ("sin_coeff_Suc", {
        "name": "neg_mul_div", "ty": "thm",
        "vars": {"a": "real", "b": "real", "d": "real"},
        "prop": "-(a * b / d) = -a * b / d",
    }),
    ("neg_mul_div", {
        "name": "real_mul_div_swap", "ty": "thm",
        "vars": {"a": "real", "b": "real", "d": "real"},
        "prop": "a * b / d = a / d * b",
    }),
    ("real_mul_div_swap", {
        "name": "real_square_sum_zero", "ty": "thm",
        "vars": {"a": "real", "b": "real"},
        "prop": "a * a + b * b = 0 ⟶ a = 0 ∧ b = 0",
    }),
    ("real_square_sum_zero", {
        "name": "real_rotation_deriv", "ty": "thm",
        "vars": {"a": "real", "b": "real"},
        "prop": "a * b + b * a + (b * -a + -a * b) = 0",
    }),
    ("real_rotation_deriv", {
        "name": "rotation_const", "ty": "thm",
        "vars": {"f": "real ⇒ real", "g": "real ⇒ real", "x": "real"},
        "prop": [
            "(∀x1. has_real_derivative f (g x1) (atreal x1)) ",
            "⟶ (∀x1. has_real_derivative g (-(f x1)) (atreal x1)) ",
            "   ⟶ f x * f x + g x * g x = f 0 * f 0 + g 0 * g 0",
        ],
    }),
    ("rotation_const", {
        "name": "rotation_zero", "ty": "thm",
        "vars": {"f": "real ⇒ real", "g": "real ⇒ real"},
        "prop": [
            "(∀x. has_real_derivative f (g x) (atreal x)) ",
            "⟶ (∀x. has_real_derivative g (-(f x)) (atreal x)) ",
            "   ⟶ f 0 = 0 ⟶ g 0 = 0 ⟶ (∀x. f x = 0 ∧ g x = 0)",
        ],
    }),
    ("rotation_zero", {
        "name": "sin_coeff_0", "ty": "thm",
        "vars": {},
        "prop": "(if even 0 then (0::real) else -1 ^ ((0 - 1) DIV 2)) = 0",
    }),
    ("sin_coeff_0", {
        "name": "cos_coeff_0", "ty": "thm",
        "vars": {},
        "prop": "(if even 0 then -(1::real) ^ (0 DIV 2) else 0) = 1",
    }),
    ("cos_coeff_0", {
        "name": "real_mul_one_add_zero", "ty": "thm",
        "vars": {"a": "real"},
        "prop": "a * (1 + 0) = a",
    }),
    ("sin", {
        "name": "cos_type_sums", "ty": "thm",
        "vars": {"x": "real"},
        "prop": [
            "real_sums (λn. (if even n then -1 ^ (n DIV 2) else 0) * x ^ n / of_nat (fact n)) ",
            "  (cos x) ",
            "  (from 0)",
        ],
    }),
    ("cos_type_sums", {
        "name": "cos_sums", "ty": "thm",
        "vars": {"x": "real"},
        "prop": [
            "real_sums (λn. if even n then -1 ^ (n DIV 2) * x ^ n / of_nat (fact n) else 0) ",
            "  (cos x) ",
            "  (from 0)",
        ],
    }),
    ("cos_sums", {
        "name": "sin_type_sums", "ty": "thm",
        "vars": {"x": "real"},
        "prop": [
            "real_sums ",
            "  (λn. (if even n then 0 else -1 ^ ((n - 1) DIV 2)) * x ^ n / of_nat (fact n)) ",
            "  (sin x) ",
            "  (from 0)",
        ],
    }),
    ("sin_type_sums", {
        "name": "sin_sums", "ty": "thm",
        "vars": {"x": "real"},
        "prop": [
            "real_sums ",
            "  (λn. if even n then 0 else -1 ^ ((n - 1) DIV 2) * x ^ n / of_nat (fact n)) ",
            "  (sin x) ",
            "  (from 0)",
        ],
    }),
    ("has_real_derivative_cos", {
        "name": "rotation_unique", "ty": "thm",
        "vars": {"a": "real", "b": "real", "f": "real ⇒ real", "g": "real ⇒ real"},
        "prop": [
            "(∀x. has_real_derivative f (g x) (atreal x)) ",
            "⟶ (∀x. has_real_derivative g (-(f x)) (atreal x)) ",
            "   ⟶ f 0 = a ",
            "      ⟶ g 0 = b ⟶ (∀x. f x = a * cos x + b * sin x ∧ g x = b * cos x - a * sin x)",
        ],
    }),
    ("rotation_unique", {
        "name": "sin_cos_add", "ty": "thm",
        "vars": {"x": "real", "y": "real"},
        "prop": [
            "sin (x + y) = sin y * cos x + cos y * sin x ∧ ",
            "cos (x + y) = cos y * cos x - sin y * sin x",
        ],
    }),
    ("sin_cos_add", {
        "name": "sin_cos_neg", "ty": "thm",
        "vars": {"x": "real"},
        "prop": "sin (-x) = -(sin x) ∧ -(cos (-x)) = -(cos x)",
    }),
    ("sin_pos_pi_le", {
        "name": "sin_sub_mul_cos_pos", "ty": "thm",
        "vars": {"u": "real"},
        "prop": "0 ≤ u ⟶ u ≤ pi ⟶ u * cos u ≤ sin u",
    }),
    ("sin_sub_mul_cos_pos", {
        "name": "cos_pos_imp_lt_pi2", "ty": "thm",
        "vars": {"u": "real"},
        "prop": "-pi < u ⟶ u < pi ⟶ 0 < cos u ⟶ -(pi / 2) < u ∧ u < pi / 2",
    }),
    ("cos_pos_imp_lt_pi2", {
        "name": "real_cos_add_factor", "ty": "thm",
        "vars": {"a": "real", "b": "real", "x": "real", "y": "real"},
        "prop": "a * b - x * a * (y * b) = a * b * (1 - x * y)",
    }),
]


# ruff: noqa: F722, F841, F842  (steps and "'a net" are pyproof, not Python)
# --- Repaired proofs: stored proofs that did not replay or had gaps, in theory order ------

from typing import TypeVar  # noqa: E402

from holpy.kernel.type import RealType, TFun  # noqa: E402
from holpy.pyproof import Domain, Fn, register_domain  # noqa: E402

a = TypeVar("a")


@register_domain("real_functions")
def _real_functions(compiler, node):
    """``any(P(l) for l in real_functions)``: pyproof has no domain for ``real ⇒ real``."""
    return Domain(TFun(RealType, RealType))


NEW += [
    ("cos_npi", {
        "name": "integer_real_of_nat", "ty": "thm", "vars": {"n": "nat"},
        "prop": "integer ((of_nat n)::real)"}),
    ("cos_sec_inverse", {
        "name": "tan_total", "ty": "thm", "vars": {"y": "real"},
        "prop": "∃x. -(pi / 2) < x ∧ x < pi / 2 ∧ tan x = y"}),
    ("atn", {
        "name": "atn_works", "ty": "thm", "vars": {"y": "real"},
        "prop": "-(pi / 2) < atn y ∧ atn y < pi / 2 ∧ tan (atn y) = y"}),
    ("rpow_sub", {
        "name": "rpow_nat_sub", "ty": "thm", "vars": {"x": "real", "m": "nat", "n": "nat"},
        "prop": "¬(x = 0) ⟶ x ^ ((of_nat::nat ⇒ real) m - (of_nat::nat ⇒ real) n) = x ^ m / x ^ n"}),
]


@theorem(theory="transcendentals")
def real_exp_le_x(x: real):
    show(1 + x <= exp(x))
    e0: exp(0) == 1 = L.real_exp_0
    for a in real:
        for b in real:
            if a < b:
                for t in real:
                    if t in real_closed_interval(a, b):
                        d: has_real_derivative(exp, exp(t), atreal(t)) = L.has_real_derivative_exp
                        w: has_real_derivative(exp, exp(t), within(atreal(t), real_closed_interval(a, b))) = L.has_real_derivative_atreal_within
                ex: any((t in real_open_interval(a, b)) & (exp(b) - exp(a) == exp(t) * (b - a)) for t in real) = L.real_mvt_simple
                t = choose(ex)
                tin: t in real_open_interval(a, b) = L.conjD1
                tv: exp(b) - exp(a) == exp(t) * (b - a) = L.conjD2
                ts: t in {p for p in real if (a < p) & (p < b)} = by(L.real_open_interval_def, tin)
                tb: (a < t) & (t < b) = by(L.member_collect, ts)
                both: ((a < t) & (t < b)) & (exp(b) - exp(a) == exp(t) * (b - a)) = L.conjI
                mvt: any(((a < t) & (t < b)) & (exp(b) - exp(a) == exp(t) * (b - a)) for t in real) = by(witness=t)
    mvt_all: all(all(implies(a < b, any(((a < t) & (t < b)) & (exp(b) - exp(a) == exp(t) * (b - a)) for t in real)) for b in real) for a in real)
    for a in real:
        for b in real:
            if a < b:
                m: any(((a < t) & (t < b)) & (exp(b) - exp(a) == exp(t) * (b - a)) for t in real) = mvt_all
                t = choose(m)
                tv: exp(b) - exp(a) == exp(t) * (b - a) = L.conjD2
                tp: 0 < exp(t) = L.real_exp_pos_lt
                gap: 0 < b - a = linarith
                prod: 0 < exp(t) * (b - a) = L.real_lt_mul
                mono: exp(a) < exp(b) = by(linarith, tv, prod)
    mono_all: all(all(implies(a < b, exp(a) < exp(b)) for b in real) for a in real)
    if 0 < x:
        m: any(((0 < t) & (t < x)) & (exp(x) - exp(0) == exp(t) * (x - 0)) for t in real) = mvt_all
        t = choose(m)
        tb: (0 < t) & (t < x) = L.conjD1
        tl: 0 < t = L.conjD1
        tv: exp(x) - exp(0) == exp(t) * (x - 0) = L.conjD2
        big: exp(0) < exp(t) = mono_all
        hx: 0 < x
        steep: 1 < exp(t) = by(linarith, big, e0)
        prod: 1 * x < exp(t) * x = by(nlinarith, steep, hx)
        flat: x - 0 == x = linarith
        val: exp(x) - exp(0) == exp(t) * (x - 0) == exp(t) * x = by(tv, flat)
        fin: 1 + x <= exp(x) = by(linarith, val, prod, e0)
    else:
        if x < 0:
            m: any(((x < t) & (t < 0)) & (exp(0) - exp(x) == exp(t) * (0 - x)) for t in real) = mvt_all
            t = choose(m)
            tb: (x < t) & (t < 0) = L.conjD1
            tl: t < 0 = L.conjD2
            tv: exp(0) - exp(x) == exp(t) * (0 - x) = L.conjD2
            small: exp(t) < exp(0) = mono_all
            hx: x < 0
            slow: exp(t) < 1 = by(linarith, small, e0)
            prod: exp(t) * (0 - x) < 1 * (0 - x) = by(nlinarith, slow, hx)
            neg: 1 + x <= exp(x) = by(linarith, tv, prod, e0)
        else:
            z: x == 0 = auto
            ez: exp(x) == exp(0) == 1 = by(z, e0)
            neg: 1 + x <= exp(x) = by(linarith, z, ez)


@theorem(theory="transcendentals")
def sin_bound(x: real):
    show(abs(sin(x)) <= 1)
    circle: power(sin(x), 2) + power(cos(x), 2) == 1 = L.sin_circle
    lower: -1 <= sin(x) = by(nlinarith, circle)
    upper: sin(x) <= 1 = by(nlinarith, circle)
    return by(arith, lower, upper)


@theorem(theory="transcendentals")
def cos_bound(x: real):
    show(abs(cos(x)) <= 1)
    circle: power(sin(x), 2) + power(cos(x), 2) == 1 = L.sin_circle
    lower: -1 <= cos(x) = by(nlinarith, circle)
    upper: cos(x) <= 1 = by(nlinarith, circle)
    return by(arith, lower, upper)


@theorem(theory="transcendentals")
def exp_log(x: real):
    given(h=0 < x)
    show(exp(log(x)) == x)
    inv: 0 < 1 / x = by(arith, h)
    big: 1 + 1 / x <= exp(1 / x) = L.real_exp_le_x
    recip: exp(1 / x) * exp(-(1 / x)) == 1 = L.real_exp_neg_mul
    pos: 0 < exp(-(1 / x)) = L.real_exp_pos_lt
    xx: x * (1 / x) == 1 = by(arith, h)
    above: 1 / x <= exp(1 / x) = by(linarith, big)
    scaled: exp(-(1 / x)) * (1 / x) <= exp(-(1 / x)) * exp(1 / x) = by(nlinarith, above, pos)
    unit: exp(-(1 / x)) * (1 / x) <= 1 = by(nlinarith, scaled, recip)
    times_x: exp(-(1 / x)) * (1 / x) * x <= 1 * x = by(nlinarith, unit, h)
    same_x: exp(-(1 / x)) * (1 / x) * x == exp(-(1 / x)) * (x * (1 / x)) == exp(-(1 / x)) * 1 == exp(-(1 / x)) = by(ring, xx, L.real_mul_rid)
    low: exp(-(1 / x)) <= x = by(linarith, times_x, same_x)
    up: 1 + x <= exp(x) = L.real_exp_le_x
    high: x <= exp(x) = by(linarith, up)
    order: -(1 / x) <= x = by(linarith, inv, h)
    for t in real:
        if t in real_closed_interval(-(1 / x), x):
            d: has_real_derivative(exp, exp(t), atreal(t)) = L.has_real_derivative_exp
            c: real_continuous(exp, atreal(t)) = L.has_real_derivative_imp_continuous_atreal
            w: real_continuous(exp, within(atreal(t), real_closed_interval(-(1 / x), x))) = L.real_continuous_atreal_withinreal
    cont: real_continuous_on(exp, real_closed_interval(-(1 / x), x)) = L.real_continuous_on_eq_continuous_within
    ivt: any((t in real_closed_interval(-(1 / x), x)) & (exp(t) == x) for t in real) = L.real_ivt_increasing
    y = choose(ivt)
    ey: exp(y) == x = L.conjD2
    for z in real:
        if exp(z) == x:
            ez: exp(z) == x
            same: exp(z) == exp(y) = by(linarith, ez, ey)
            eq: z == y = L.real_exp_inj
    ly: log(x) == y = by(L.log_def, L.the_equality)
    out: exp(log(x)) == exp(y) == x = by(ly, ey)


@theorem(theory="transcendentals")
def integer_real_of_nat(n: nat):
    show(integer(real(n)))
    r: real(n) == real(n) = auto
    some: any(real(n) == real(k) for k in nat) = by(witness=n)
    out: any(real(n) == real(k) for k in nat) | any(real(n) == -real(k) for k in nat) = auto
    return L.integer_cases


@theorem(theory="transcendentals")
def sin_pimul_eq_0(n: real):
    show((sin(n * pi) == 0) == integer(n))
    for m in real:
        if integer(m):
            cases: any(m == real(k) for k in nat) | any(m == -real(k) for k in nat) = L.integer_cases
            if any(m == real(k) for k in nat):
                up: any(m == real(k) for k in nat)
                k = choose(up)
                mk: m == real(k)
                zero: sin(m * pi) == sin(real(k) * pi) == 0 = by(mk, L.sin_npi)
            elif any(m == -real(k) for k in nat):
                down: any(m == -real(k) for k in nat)
                k = choose(down)
                mk: m == -real(k)
                flip: m * pi == -real(k) * pi == -(real(k) * pi) = by(mk, L.real_mul_lneg)
                at_k: sin(real(k) * pi) == 0 = L.sin_npi
                neg: sin(m * pi) == sin(-(real(k) * pi)) == -sin(real(k) * pi) = by(flip, L.sin_neg)
                zero: sin(m * pi) == 0 = by(linarith, neg, at_k)
    whole: all(implies(integer(m), sin(m * pi) == 0) for m in real)
    if sin(n * pi) == 0:
        sn: sin(n * pi) == 0
        split: any(any(integer(m) & ((0 <= r) & ((r < 1) & (n == m + r))) for r in real) for m in real) = L.real_truncate
        m = choose(split)
        split_r: any(integer(m) & ((0 <= r) & ((r < 1) & (n == m + r))) for r in real)
        r = choose(split_r)
        im: integer(m) = auto
        r0: 0 <= r = auto
        r1: r < 1 = auto
        nm: n == m + r = auto
        sm: sin(m * pi) == 0 = whole
        circle: power(sin(m * pi), 2) + power(cos(m * pi), 2) == 1 = L.sin_circle
        parts: n * pi == (m + r) * pi == m * pi + r * pi = by(nm, ring)
        add: sin(n * pi) == sin(m * pi + r * pi) == sin(m * pi) * cos(r * pi) + cos(m * pi) * sin(r * pi) == cos(m * pi) * sin(r * pi) = by(parts, L.sin_add, (sm, L.real_mul_lzero, L.real_add_lid))
        prod: cos(m * pi) * sin(r * pi) == 0 = by(linarith, add, sn)
        if 0 < r:
            pp: 0 < pi = L.pi_pos
            low: 0 < r * pi = L.real_lt_mul
            high: r * pi < pi = by(nlinarith, r1, pp)
            spos: 0 < sin(r * pi) = L.sin_pos_pi
            snz: ~(sin(r * pi) == 0) = by(auto, spos)
            cz: cos(m * pi) == 0 = by(auto, prod, snz, L.real_entire)
            absurd: real(0) == 1 = by(nlinarith, circle, sm, cz)
            rz: r == 0 = by(arith, absurd)
        else:
            rz: r == 0 = auto
        same: n == m = by(linarith, nm, rz)
        fwd: integer(n) = by(same, im)
    if integer(n):
        bwd: sin(n * pi) == 0 = whole
    return L.iffI(fwd, bwd)


@theorem(theory="transcendentals")
def sin_eq_0(x: real):
    show((sin(x) == 0) == any(integer(n) & (x == n * pi) for n in real))
    pp: 0 < pi = L.pi_pos
    pz: ~(pi == 0) = by(auto, pp)
    back: x / pi * pi == x = L.real_div_rmul
    key: (sin(x / pi * pi) == 0) == integer(x / pi) = L.sin_pimul_eq_0
    if sin(x) == 0:
        sx: sin(x) == 0
        sq: sin(x / pi * pi) == sin(x) == 0 = by(back, sx)
        iq: integer(x / pi) = by(auto, key, sq)
        xq: x == x / pi * pi = back
        both: integer(x / pi) & (x == x / pi * pi) = auto
        fwd: any(integer(n) & (x == n * pi) for n in real) = by(witness=x / pi)
    if any(integer(n) & (x == n * pi) for n in real):
        ex: any(integer(n) & (x == n * pi) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        xn: x == n * pi = auto
        at_n: (sin(n * pi) == 0) == integer(n) = L.sin_pimul_eq_0
        bwd: sin(x) == 0 = by(auto, at_n, i, xn)
    return L.iffI(fwd, bwd)


@theorem(theory="transcendentals")
def sin_zero_pi(x: real):
    show((sin(x) == 0) == (any(x == real(n) * pi for n in nat) | any(x == -(real(n) * pi) for n in nat)))
    key: (sin(x) == 0) == any(integer(n) & (x == n * pi) for n in real) = L.sin_eq_0
    if sin(x) == 0:
        ex: any(integer(n) & (x == n * pi) for n in real) = auto
        m = choose(ex)
        im: integer(m) = auto
        xm: x == m * pi = auto
        cases: any(m == real(k) for k in nat) | any(m == -real(k) for k in nat) = L.integer_cases
        if any(m == real(k) for k in nat):
            up: any(m == real(k) for k in nat)
            k = choose(up)
            mk: m == real(k)
            xk: x == m * pi == real(k) * pi = by(xm, mk)
            some: any(x == real(n) * pi for n in nat) = by(witness=k)
            out: any(x == real(n) * pi for n in nat) | any(x == -(real(n) * pi) for n in nat) = auto
        elif any(m == -real(k) for k in nat):
            down: any(m == -real(k) for k in nat)
            k = choose(down)
            mk: m == -real(k)
            xk: x == m * pi == -(real(k) * pi) = by(xm, (mk, L.real_mul_lneg))
            some: any(x == -(real(n) * pi) for n in nat) = by(witness=k)
            out: any(x == real(n) * pi for n in nat) | any(x == -(real(n) * pi) for n in nat) = auto
    if any(x == real(n) * pi for n in nat) | any(x == -(real(n) * pi) for n in nat):
        if any(x == real(n) * pi for n in nat):
            up: any(x == real(n) * pi for n in nat)
            k = choose(up)
            xk: x == real(k) * pi
            zero: sin(x) == sin(real(k) * pi) == 0 = by(xk, L.sin_npi)
        elif any(x == -(real(n) * pi) for n in nat):
            down: any(x == -(real(n) * pi) for n in nat)
            k = choose(down)
            xk: x == -(real(k) * pi)
            at_k: sin(real(k) * pi) == 0 = L.sin_npi
            neg: sin(x) == sin(-(real(k) * pi)) == -sin(real(k) * pi) = by(xk, L.sin_neg)
            zero: sin(x) == 0 = by(linarith, neg, at_k)
    return L.iffI


@theorem(theory="transcendentals")
def sincos_principal_value(x: real):
    show(any(((-pi < y) & (y <= pi)) & ((sin(y) == sin(x)) & (cos(y) == cos(x))) for y in real))
    pp: 0 < pi = L.pi_pos
    p2: 0 < 2 * pi = by(linarith, pp)
    pz: ~(2 * pi == 0) = by(auto, p2)
    split: any(any(integer(m) & ((0 <= r) & ((r < 1) & ((pi - x) / (2 * pi) == m + r))) for r in real) for m in real) = L.real_truncate
    m = choose(split)
    split_r: any(integer(m) & ((0 <= r) & ((r < 1) & ((pi - x) / (2 * pi) == m + r))) for r in real)
    r = choose(split_r)
    im: integer(m) = auto
    r0: 0 <= r = auto
    r1: r < 1 = auto
    q: (pi - x) / (2 * pi) == m + r = auto
    back: 2 * pi * ((pi - x) / (2 * pi)) == pi - x = L.real_div_lmul
    eq: 2 * pi * (m + r) == 2 * pi * ((pi - x) / (2 * pi)) == pi - x = by(q, back)
    flat: 2 * pi * (m + r) == 2 * pi * m + 2 * (r * pi) = ring
    turns: x + 2 * pi * m == pi - 2 * (r * pi) = by(linarith, eq, flat)
    p0: 0 <= pi = by(linarith, pp)
    rp: 0 <= r * pi = L.real_le_mul
    rq: r * pi < pi = by(nlinarith, r1, pp)
    low: -pi < x + 2 * pi * m = by(linarith, turns, rq)
    high: x + 2 * pi * m <= pi = by(linarith, turns, rp)
    s0: sin(2 * pi * m) == 0 = L.sin_integer_2pi
    c0: cos(2 * pi * m) == 1 = L.cos_integer_2pi
    s: sin(x + 2 * pi * m) == sin(x) * cos(2 * pi * m) + cos(x) * sin(2 * pi * m) == sin(x) * 1 + cos(x) * 0 == sin(x) = by(L.sin_add, (s0, c0), ring)
    c: cos(x + 2 * pi * m) == cos(x) * cos(2 * pi * m) - sin(x) * sin(2 * pi * m) == cos(x) * 1 - sin(x) * 0 == cos(x) = by(L.cos_add, (s0, c0), ring)
    y: ((-pi < x + 2 * pi * m) & (x + 2 * pi * m <= pi)) & ((sin(x + 2 * pi * m) == sin(x)) & (cos(x + 2 * pi * m) == cos(x))) = by(auto, low, high, s, c)
    return by(witness=x + 2 * pi * m)


@theorem(theory="transcendentals")
def cos_eq_1(x: real):
    show((cos(x) == 1) == any(integer(n) & (x == 2 * n * pi) for n in real))
    key: (cos(x) == 1) == (any(x == real(k) * 2 * pi for k in nat) | any(x == -(real(k) * 2 * pi) for k in nat)) = L.cos_one_2pi
    if cos(x) == 1:
        cases: any(x == real(k) * 2 * pi for k in nat) | any(x == -(real(k) * 2 * pi) for k in nat) = auto
        if any(x == real(k) * 2 * pi for k in nat):
            up: any(x == real(k) * 2 * pi for k in nat)
            k = choose(up)
            xk: x == real(k) * 2 * pi
            ik: integer(real(k)) = L.integer_real_of_nat
            xk2: x == 2 * real(k) * pi = by(linarith, xk)
            both: integer(real(k)) & (x == 2 * real(k) * pi) = auto
            some: any(integer(n) & (x == 2 * n * pi) for n in real) = by(witness=real(k))
        elif any(x == -(real(k) * 2 * pi) for k in nat):
            down: any(x == -(real(k) * 2 * pi) for k in nat)
            k = choose(down)
            xk: x == -(real(k) * 2 * pi)
            ik0: integer(real(k)) = L.integer_real_of_nat
            neg: integer(-real(k)) = L.integer_neg
            # not -real(k): the stored form of that instance does not parse back
            same: 0 - real(k) == -real(k) = linarith
            ik: integer(0 - real(k)) = by(same, neg)
            xk2: x == 2 * (0 - real(k)) * pi = by(linarith, xk)
            both: integer(0 - real(k)) & (x == 2 * (0 - real(k)) * pi) = auto
            some: any(integer(n) & (x == 2 * n * pi) for n in real) = by(witness=0 - real(k))
    if any(integer(n) & (x == 2 * n * pi) for n in real):
        ex: any(integer(n) & (x == 2 * n * pi) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        xn: x == 2 * n * pi = auto
        xn2: x == 2 * pi * n = by(linarith, xn)
        one: cos(x) == cos(2 * pi * n) == 1 = by(xn2, L.cos_integer_2pi)
    return L.iffI


@theorem(theory="transcendentals")
def sin_eq_1(x: real):
    show((sin(x) == 1) == any(integer(n) & (x == (2 * n + 1 / 2) * pi) for n in real))
    turn: cos(pi / 2 - x) == sin(x) = L.sin_cos
    key: (cos(pi / 2 - x) == 1) == any(integer(n) & (pi / 2 - x == 2 * n * pi) for n in real) = L.cos_eq_1
    if sin(x) == 1:
        sx: sin(x) == 1
        cx: cos(pi / 2 - x) == sin(x) == 1 = by(turn, sx)
        ex: any(integer(n) & (pi / 2 - x == 2 * n * pi) for n in real) = by(auto, key, cx)
        n = choose(ex)
        i: integer(n) = auto
        xn: pi / 2 - x == 2 * n * pi = auto
        j: integer(-n) = L.integer_neg
        xn2: x == (2 * -n + 1 / 2) * pi = by(nlinarith, xn)
        both: integer(-n) & (x == (2 * -n + 1 / 2) * pi) = auto
        fwd: any(integer(n) & (x == (2 * n + 1 / 2) * pi) for n in real) = by(witness=-n)
    if any(integer(n) & (x == (2 * n + 1 / 2) * pi) for n in real):
        ex: any(integer(n) & (x == (2 * n + 1 / 2) * pi) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        xn: x == (2 * n + 1 / 2) * pi = auto
        j: integer(-n) = L.integer_neg
        xn2: pi / 2 - x == 2 * pi * -n = by(nlinarith, xn)
        one: sin(x) == cos(pi / 2 - x) == cos(2 * pi * -n) == 1 = by(turn, xn2, L.cos_integer_2pi)
    return L.iffI


@theorem(theory="transcendentals")
def sin_eq_minus1(x: real):
    show((sin(x) == -1) == any(integer(n) & (x == (2 * n + 3 / 2) * pi) for n in real))
    split: real(3) / 2 == 1 + 1 / 2 = nlinarith
    pp: 0 < pi = L.pi_pos
    for n in real:
        low: (2 * n + 1 / 2) * pi == 2 * (n * pi) + pi / 2 = by(arith, pp)
    for n in real:
        high: (2 * n + (1 + 1 / 2)) * pi == 2 * (n * pi) + pi + pi / 2 = by(arith, pp)
        shifted: (2 * n + 3 / 2) * pi == (2 * n + (1 + 1 / 2)) * pi == 2 * (n * pi) + pi + pi / 2 = by(split, high)
    lows: all((2 * n + 1 / 2) * pi == 2 * (n * pi) + pi / 2 for n in real)
    highs: all((2 * n + 3 / 2) * pi == 2 * (n * pi) + pi + pi / 2 for n in real)
    neg: sin(-x) == -sin(x) = L.sin_neg
    key: (sin(-x) == 1) == any(integer(n) & (-x == (2 * n + 1 / 2) * pi) for n in real) = L.sin_eq_1
    e1: real(1) == of_nat(1) = L.real_one_def
    i1n: integer(of_nat(1)) = L.integer_real_of_nat
    i1: integer(real(1)) = by(e1, i1n)
    if sin(x) == -1:
        sx: sin(x) == -1
        cx: sin(-x) == 1 = by(linarith, neg, sx)
        ex: any(integer(n) & (-x == (2 * n + 1 / 2) * pi) for n in real) = by(auto, key, cx)
        n = choose(ex)
        i: integer(n) = auto
        xn: -x == (2 * n + 1 / 2) * pi = auto
        j: integer(-n) = L.integer_neg
        k: integer(-n - 1) = L.integer_sub
        up: (2 * (-n - 1) + 3 / 2) * pi == 2 * ((-n - 1) * pi) + pi + pi / 2 = highs
        down: (2 * n + 1 / 2) * pi == 2 * (n * pi) + pi / 2 = lows
        turn: (-n - 1) * pi == -(n * pi) - pi = by(arith, pp)
        xn2: x == (2 * (-n - 1) + 3 / 2) * pi = by(linarith, xn, up, down, turn)
        both: integer(-n - 1) & (x == (2 * (-n - 1) + 3 / 2) * pi) = auto
        fwd: any(integer(n) & (x == (2 * n + 3 / 2) * pi) for n in real) = by(witness=-n - 1)
    if any(integer(n) & (x == (2 * n + 3 / 2) * pi) for n in real):
        ex: any(integer(n) & (x == (2 * n + 3 / 2) * pi) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        xn: x == (2 * n + 3 / 2) * pi = auto
        j: integer(-n) = L.integer_neg
        k: integer(-n - 1) = L.integer_sub
        up: (2 * n + 3 / 2) * pi == 2 * (n * pi) + pi + pi / 2 = highs
        down: (2 * (-n - 1) + 1 / 2) * pi == 2 * ((-n - 1) * pi) + pi / 2 = lows
        turn: (-n - 1) * pi == -(n * pi) - pi = by(arith, pp)
        xn2: -x == (2 * (-n - 1) + 1 / 2) * pi = by(linarith, xn, up, down, turn)
        both: integer(-n - 1) & (-x == (2 * (-n - 1) + 1 / 2) * pi) = auto
        some: any(integer(n) & (-x == (2 * n + 1 / 2) * pi) for n in real) = by(witness=-n - 1)
        cx: sin(-x) == 1 = by(auto, key, some)
        bwd: sin(x) == -1 = by(linarith, neg, cx)
    return L.iffI


@theorem(theory="transcendentals")
def cos_eq_minus1(x: real):
    show((cos(x) == -1) == any(integer(n) & (x == (2 * n + 1) * pi) for n in real))
    half: cos(x + pi) == -cos(x) = L.cos_periodic_pi
    key: (cos(x + pi) == 1) == any(integer(n) & (x + pi == 2 * n * pi) for n in real) = L.cos_eq_1
    e1: real(1) == of_nat(1) = L.real_one_def
    i1n: integer(of_nat(1)) = L.integer_real_of_nat
    i1: integer(real(1)) = by(e1, i1n)
    if cos(x) == -1:
        sx: cos(x) == -1
        cx: cos(x + pi) == 1 = by(linarith, half, sx)
        ex: any(integer(n) & (x + pi == 2 * n * pi) for n in real) = by(auto, key, cx)
        n = choose(ex)
        i: integer(n) = auto
        xn: x + pi == 2 * n * pi = auto
        k: integer(n - 1) = L.integer_sub
        xn2: x == (2 * (n - 1) + 1) * pi = by(linarith, xn)
        both: integer(n - 1) & (x == (2 * (n - 1) + 1) * pi) = auto
        fwd: any(integer(n) & (x == (2 * n + 1) * pi) for n in real) = by(witness=n - 1)
    if any(integer(n) & (x == (2 * n + 1) * pi) for n in real):
        ex: any(integer(n) & (x == (2 * n + 1) * pi) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        xn: x == (2 * n + 1) * pi = auto
        k: integer(n + 1) = L.integer_add
        xn2: x + pi == 2 * (n + 1) * pi = by(linarith, xn)
        both: integer(n + 1) & (x + pi == 2 * (n + 1) * pi) = auto
        some: any(integer(n) & (x + pi == 2 * n * pi) for n in real) = by(witness=n + 1)
        cx: cos(x + pi) == 1 = by(auto, key, some)
        bwd: cos(x) == -1 = by(linarith, half, cx)
    return L.iffI


@theorem(theory="transcendentals")
def sin_eq(x: real, y: real):
    show((sin(x) == sin(y)) == any(integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) for n in real))
    pp: 0 < pi = L.pi_pos
    for n in real:
        whole: (2 * n + 1) * pi == 2 * (n * pi) + pi = by(arith, pp)
        half: (n + 1 / 2) * pi == n * pi + pi / 2 = by(arith, pp)
        double: (2 * n + 1) * pi == 2 * ((n + 1 / 2) * pi) = by(linarith, whole, half)
    odd: all((2 * n + 1) * pi == 2 * ((n + 1 / 2) * pi) for n in real)
    diff: sin(x) - sin(y) == 2 * sin((x - y) / 2) * cos((x + y) / 2) = L.real_sub_sin
    szero: (sin((x - y) / 2) == 0) == any(integer(n) & ((x - y) / 2 == n * pi) for n in real) = L.sin_eq_0
    czero: (cos((x + y) / 2) == 0) == any(integer(n) & ((x + y) / 2 == (n + 1 / 2) * pi) for n in real) = L.cos_eq_0
    if sin(x) == sin(y):
        same: sin(x) == sin(y)
        prod: sin((x - y) / 2) * cos((x + y) / 2) == 0 = by(nlinarith, diff, same)
        either: (sin((x - y) / 2) == 0) | (cos((x + y) / 2) == 0) = L.real_entire
        if sin((x - y) / 2) == 0:
            ex: any(integer(n) & ((x - y) / 2 == n * pi) for n in real) = auto
            n = choose(ex)
            i: integer(n) = auto
            e: (x - y) / 2 == n * pi = auto
            xn: x == y + 2 * n * pi = by(linarith, e)
            both: integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) = by(auto, i, xn)
            out: any(integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) for n in real) = by(witness=n)
        elif cos((x + y) / 2) == 0:
            ex: any(integer(n) & ((x + y) / 2 == (n + 1 / 2) * pi) for n in real) = auto
            n = choose(ex)
            i: integer(n) = auto
            e: (x + y) / 2 == (n + 1 / 2) * pi = auto
            r: (2 * n + 1) * pi == 2 * ((n + 1 / 2) * pi) = odd
            xn: x == -y + (2 * n + 1) * pi = by(linarith, e, r)
            both: integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) = by(auto, i, xn)
            out: any(integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) for n in real) = by(witness=n)
    if any(integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) for n in real):
        ex: any(integer(n) & ((x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi)) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        either: (x == y + 2 * n * pi) | (x == -y + (2 * n + 1) * pi) = auto
        if x == y + 2 * n * pi:
            xn: x == y + 2 * n * pi
            e: (x - y) / 2 == n * pi = by(linarith, xn)
            both: integer(n) & ((x - y) / 2 == n * pi) = auto
            some: any(integer(n) & ((x - y) / 2 == n * pi) for n in real) = by(witness=n)
            z: sin((x - y) / 2) == 0 = by(auto, szero, some)
            pz: sin((x - y) / 2) * cos((x + y) / 2) == 0 = by(L.real_entire, auto)
            d0: sin(x) - sin(y) == 0 = by(nlinarith, diff, pz)
            out: sin(x) == sin(y) = by(linarith, d0)
        elif x == -y + (2 * n + 1) * pi:
            xn: x == -y + (2 * n + 1) * pi
            r: (2 * n + 1) * pi == 2 * ((n + 1 / 2) * pi) = odd
            e: (x + y) / 2 == (n + 1 / 2) * pi = by(linarith, xn, r)
            both: integer(n) & ((x + y) / 2 == (n + 1 / 2) * pi) = auto
            some: any(integer(n) & ((x + y) / 2 == (n + 1 / 2) * pi) for n in real) = by(witness=n)
            z: cos((x + y) / 2) == 0 = by(auto, czero, some)
            pz: sin((x - y) / 2) * cos((x + y) / 2) == 0 = by(L.real_entire, auto)
            d0: sin(x) - sin(y) == 0 = by(nlinarith, diff, pz)
            out: sin(x) == sin(y) = by(linarith, d0)
    return L.iffI


@theorem(theory="transcendentals")
def tan_pi4():
    show(tan(pi / 4) == 1)
    pp: 0 < pi = L.pi_pos
    quarter: pi / 4 == 1 / 4 * pi = by(arith, pp)
    s: sin(pi / 4) == sin(1 / 4 * pi) == sqrt(2) / 2 = by(quarter, L.real_sin_pi4)
    c: cos(pi / 4) == cos(1 / 4 * pi) == sqrt(2) / 2 = by(quarter, L.real_cos_pi4)
    root: 0 < sqrt(2) = L.sqrt_pos_lt
    half: 0 < sqrt(2) / 2 = by(linarith, root)
    nonzero: ~(sqrt(2) / 2 == 0) = by(auto, half)
    chain: tan(pi / 4) == sin(pi / 4) / cos(pi / 4) == sqrt(2) / 2 / (sqrt(2) / 2) == 1 = by(L.tan_def, (s, c), L.real_div_refl)


@theorem(theory="transcendentals")
def real_abs_sin_bound_lt(x: real):
    given(h=~(x == 0))
    show(abs(sin(x)) < abs(x))
    pp: 0 < pi = L.pi_pos
    for b in real:
        if 0 < b:
            for t in real:
                if t in real_closed_interval(0, b):
                    d: has_real_derivative(sin, cos(t), atreal(t)) = L.has_real_derivative_sin
                    w: has_real_derivative(sin, cos(t), within(atreal(t), real_closed_interval(0, b))) = L.has_real_derivative_atreal_within
            ex: any((t in real_open_interval(0, b)) & (sin(b) - sin(0) == cos(t) * (b - 0)) for t in real) = L.real_mvt_simple
            t = choose(ex)
            tin: t in real_open_interval(0, b) = L.conjD1
            tv: sin(b) - sin(0) == cos(t) * (b - 0) = L.conjD2
            ts: t in {p for p in real if (0 < p) & (p < b)} = by(L.real_open_interval_def, tin)
            tb: (0 < t) & (t < b) = by(L.member_collect, ts)
            s0: sin(0) == 0 = L.real_sin_0
            flat: b - 0 == b = linarith
            val: sin(b) - sin(0) == cos(t) * (b - 0) == cos(t) * b = by(tv, flat)
            v: sin(b) == cos(t) * b = by(linarith, val, s0)
            both: ((0 < t) & (t < b)) & (sin(b) == cos(t) * b) = L.conjI
            mvt: any(((0 < t) & (t < b)) & (sin(b) == cos(t) * b) for t in real) = by(witness=t)
    mvt_all: all(implies(0 < b, any(((0 < t) & (t < b)) & (sin(b) == cos(t) * b) for t in real)) for b in real)
    half: 0 < pi / 2 = by(linarith, pp)
    at_half: any(((0 < t) & (t < pi / 2)) & (sin(pi / 2) == cos(t) * (pi / 2)) for t in real) = mvt_all
    u = choose(at_half)
    su: sin(pi / 2) == cos(u) * (pi / 2) = L.conjD2
    one: sin(pi / 2) == 1 = L.real_sin_pi2
    cu: cos(u) <= 1 = L.cos_ubound
    prod: cos(u) * (pi / 2) <= 1 * (pi / 2) = by(nlinarith, cu, half)
    two: 2 <= pi = by(linarith, su, one, prod)
    for b in real:
        if 0 < b:
            b0: 0 < b
            if b < pi:
                bp: b < pi
                m: any(((0 < t) & (t < b)) & (sin(b) == cos(t) * b) for t in real) = mvt_all
                t = choose(m)
                tb: (0 < t) & (t < b) = L.conjD1
                t0: 0 < t = L.conjD1
                t1: t < b = L.conjD2
                sb: sin(b) == cos(t) * b = L.conjD2
                tp: t < pi = by(linarith, t1, bp)
                tp2: t <= pi = by(linarith, tp)
                t02: 0 <= t = by(linarith, t0)
                zero: real(0) <= 0 = linarith
                full: pi <= pi = linarith
                c0: cos(0) == 1 = L.real_cos_0
                cp: cos(pi) == -1 = L.real_cos_pi
                hi: cos(t) < cos(0) = L.cos_mono_lt
                lo: cos(pi) < cos(t) = L.cos_mono_lt
                hi1: cos(t) < 1 = by(linarith, hi, c0)
                lo1: -1 < cos(t) = by(linarith, lo, cp)
                hib: cos(t) * b < 1 * b = by(nlinarith, hi1, b0)
                lob: -1 * b < cos(t) * b = by(nlinarith, lo1, b0)
                fin: abs(sin(b)) < b = by(arith, sb, hib, lob)
            else:
                bp: pi <= b = by(arith)
                bound: abs(sin(b)) <= 1 = L.sin_bound
                fin: abs(sin(b)) < b = by(linarith, bound, bp, two)
    pos: all(implies(0 < b, abs(sin(b)) < b) for b in real)
    if 0 < x:
        x0: 0 < x
        f: abs(sin(x)) < x = pos
        out: abs(sin(x)) < abs(x) = by(arith, f, x0)
    else:
        nx: ~(0 < x)
        x1: 0 < -x = by(arith, nx, h)
        f: abs(sin(-x)) < -x = pos
        s: sin(-x) == -sin(x) = L.sin_neg
        out: abs(sin(x)) < abs(x) = by(arith, f, x1, s)


@theorem(theory="transcendentals")
def tan_total(y: real):
    show(any((-(pi / 2) < x) & ((x < pi / 2) & (tan(x) == y)) for x in real))
    pp: 0 < pi = L.pi_pos
    for v in real:
        if 0 <= v:
            vv: 0 <= power(v, 2) = L.real_pow_le
            q: 0 < 1 + power(v, 2) = by(linarith, vv)
            q0: 0 <= 1 + power(v, 2) = by(linarith, vv)
            r: 0 < sqrt(1 + power(v, 2)) = L.sqrt_pos_lt
            rr: power(sqrt(1 + power(v, 2)), 2) == 1 + power(v, 2) = L.sqrt_pow_2
            inv: 0 < 1 / sqrt(1 + power(v, 2)) = by(arith, r)
            inv0: 0 <= 1 / sqrt(1 + power(v, 2)) = by(linarith, inv)
            unit: 1 / sqrt(1 + power(v, 2)) * sqrt(1 + power(v, 2)) == 1 = by(arith, r)
            for w in real:
                if w * sqrt(1 + power(v, 2)) == 1:
                    wr: w * sqrt(1 + power(v, 2)) == 1
                    sq: power(w, 2) * power(sqrt(1 + power(v, 2)), 2) == power(w * sqrt(1 + power(v, 2)), 2) == power(real(1), 2) == 1 = by(ring, wr, ring)
                    circ: power(w, 2) + power(v * w, 2) == power(w, 2) * (1 + power(v, 2)) == power(w, 2) * power(sqrt(1 + power(v, 2)), 2) == 1 = by(ring, rr, sq)
            circ_all: all(implies(w * sqrt(1 + power(v, 2)) == 1, power(w, 2) + power(v * w, 2) == 1) for w in real)
            circle: power(1 / sqrt(1 + power(v, 2)), 2) + power(v * (1 / sqrt(1 + power(v, 2))), 2) == 1 = by(circ_all, unit)
            prod: 0 <= v * (1 / sqrt(1 + power(v, 2))) = L.real_le_mul
            pt: any((0 <= t) & ((t <= pi / 2) & ((1 / sqrt(1 + power(v, 2)) == cos(t)) & (v * (1 / sqrt(1 + power(v, 2))) == sin(t)))) for t in real) = L.sincos_total_pi2
            t = choose(pt)
            t0: 0 <= t = auto
            t1: t <= pi / 2 = auto
            ct: 1 / sqrt(1 + power(v, 2)) == cos(t) = auto
            st: v * (1 / sqrt(1 + power(v, 2))) == sin(t) = auto
            st2: sin(t) == v * (1 / sqrt(1 + power(v, 2))) == v * cos(t) = by(st, ct)
            cp: 0 < cos(t) = by(linarith, inv, ct)
            c2: cos(pi / 2) == 0 = L.real_cos_pi2
            if t == pi / 2:
                te: t == pi / 2
                cz: cos(t) == cos(pi / 2) == 0 = by(te, c2)
                strict: t < pi / 2 = by(linarith, cz, cp)
            else:
                ne: ~(t == pi / 2)
                strict: t < pi / 2 = by(arith, t1, ne)
            tt: tan(t) == sin(t) / cos(t) = L.tan_def
            dv: sin(t) / cos(t) == v = by(arith, cp, st2)
            tv: tan(t) == v = by(linarith, tt, dv)
            pack: (0 <= t) & ((t < pi / 2) & (tan(t) == v)) = auto
            pos: any((0 <= t) & ((t < pi / 2) & (tan(t) == v)) for t in real) = by(witness=t)
    all_pos: all(implies(0 <= v, any((0 <= t) & ((t < pi / 2) & (tan(t) == v)) for t in real)) for v in real)
    if 0 <= y:
        ex: any((0 <= t) & ((t < pi / 2) & (tan(t) == y)) for t in real) = all_pos
        t = choose(ex)
        t0: 0 <= t = auto
        lo: -(pi / 2) < t = by(linarith, t0, pp)
        pack: (-(pi / 2) < t) & ((t < pi / 2) & (tan(t) == y)) = auto
        fin: any((-(pi / 2) < x) & ((x < pi / 2) & (tan(x) == y)) for x in real) = by(witness=t)
    else:
        yn: 0 <= -y = by(arith)
        ex: any((0 <= t) & ((t < pi / 2) & (tan(t) == -y)) for t in real) = all_pos
        t = choose(ex)
        t0: 0 <= t = auto
        t1: t < pi / 2 = auto
        ty: tan(t) == -y = auto
        lo: -(pi / 2) < -t = by(linarith, t1)
        hi: -t < pi / 2 = by(linarith, t0, pp)
        neg: tan(-t) == -tan(t) = L.tan_neg
        val: tan(-t) == y = by(linarith, neg, ty)
        pack: (-(pi / 2) < -t) & ((-t < pi / 2) & (tan(-t) == y)) = auto
        fin: any((-(pi / 2) < x) & ((x < pi / 2) & (tan(x) == y)) for x in real) = by(witness=-t)


@theorem(theory="transcendentals")
def atn_works(y: real):
    show((-(pi / 2) < atn(y)) & ((atn(y) < pi / 2) & (tan(atn(y)) == y)))
    ex: any((-(pi / 2) < x) & ((x < pi / 2) & (tan(x) == y)) for x in real) = L.tan_total
    x = choose(ex)
    fx: (-(pi / 2) < x) & ((x < pi / 2) & (tan(x) == y))
    x0: -(pi / 2) < x = auto
    x1: x < pi / 2 = auto
    tx: tan(x) == y = auto
    for z in real:
        if (-(pi / 2) < z) & ((z < pi / 2) & (tan(z) == y)):
            z0: -(pi / 2) < z = auto
            z1: z < pi / 2 = auto
            tz: tan(z) == y = auto
            le: (tan(z) <= tan(x)) == (z <= x) = L.tan_mono_le_eq
            ge: (tan(x) <= tan(z)) == (x <= z) = L.tan_mono_le_eq
            a: tan(z) <= tan(x) = by(linarith, tz, tx)
            b: tan(x) <= tan(z) = by(linarith, tz, tx)
            zx: z <= x = by(auto, le, a)
            xz: x <= z = by(auto, ge, b)
            eq: z == x = by(auto, zx, xz)
    val: atn(y) == x = by(L.atn_def, L.the_equality)
    return by(val, fx)


@theorem(theory="transcendentals")
def atn_tan(y: real):
    show(tan(atn(y)) == y)
    all3: (-(pi / 2) < atn(y)) & ((atn(y) < pi / 2) & (tan(atn(y)) == y)) = L.atn_works
    return auto


@theorem(theory="transcendentals")
def atn_bound(y: real):
    show(abs(atn(y)) < pi / 2)
    all3: (-(pi / 2) < atn(y)) & ((atn(y) < pi / 2) & (tan(atn(y)) == y)) = L.atn_works
    lo: -(pi / 2) < atn(y) = auto
    hi: atn(y) < pi / 2 = auto
    return by(arith, lo, hi)


@theorem(theory="transcendentals")
def tan_atn(x: real):
    given(lo=-(pi / 2) < x, hi=x < pi / 2)
    show(atn(tan(x)) == x)
    all3: (-(pi / 2) < atn(tan(x))) & ((atn(tan(x)) < pi / 2) & (tan(atn(tan(x))) == tan(x))) = L.atn_works
    a0: -(pi / 2) < atn(tan(x)) = auto
    a1: atn(tan(x)) < pi / 2 = auto
    same: tan(atn(tan(x))) == tan(x) = auto
    le: (tan(atn(tan(x))) <= tan(x)) == (atn(tan(x)) <= x) = L.tan_mono_le_eq
    ge: (tan(x) <= tan(atn(tan(x)))) == (x <= atn(tan(x))) = L.tan_mono_le_eq
    a: tan(atn(tan(x))) <= tan(x) = by(linarith, same)
    b: tan(x) <= tan(atn(tan(x))) = by(linarith, same)
    u: atn(tan(x)) <= x = by(auto, le, a)
    v: x <= atn(tan(x)) = by(auto, ge, b)
    return by(auto, u, v)


@theorem(theory="transcendentals")
def root_1(n: nat):
    show(root(n, 1) == 1)
    sign: real_sgn(real(1)) == 1 = L.real_sgn_imp_pos
    one: abs(real(1)) == 1 = auto
    l: log(real(1)) / of_nat(n) == real(0) / of_nat(n) == 0 = by(L.log_1, (L.real_divide_def, L.real_mul_lzero))
    chain: root(n, 1) == real_sgn(real(1)) * exp(log(abs(real(1))) / of_nat(n)) == 1 * exp(log(real(1)) / of_nat(n)) == 1 * exp(real(0)) == 1 = by(L.root_def, (sign, one), l, (L.real_exp_0, L.real_mul_lid))


@theorem(theory="transcendentals")
def real_root_pow_gen(m: nat, n: nat, x: real):
    show(root(n, power(x, m)) == power(root(n, x), m))
    match m:
        case 0:
            c0: root(n, power(x, 0)) == root(n, 1) == 1 == power(root(n, x), 0) = by(L.real_nat_power_def_1, L.root_1, L.real_nat_power_def_1)
        case Suc(k):
            ih = real_root_pow_gen(k, n, x)
            c1: root(n, power(x, Suc(k))) == root(n, x * power(x, k)) == root(n, x) * root(n, power(x, k)) == root(n, x) * power(root(n, x), k) == power(root(n, x), Suc(k)) = by(L.real_nat_power_def_2, L.real_root_mul, ih, L.real_nat_power_def_2)


@theorem(theory="transcendentals")
def rpow_pos_le(x: real, y: real):
    given(h=0 <= x)
    show(0 <= power(x, y))
    if 0 < x:
        pos: 0 < power(x, y) = L.rpow_pos_lt
        fin: 0 <= power(x, y) = by(linarith, pos)
    else:
        zero: x == 0 = auto
        irr: ~(real(0) < 0) = auto
        val: power(x, y) == power(real(0), y) == (1 if y == 0 else 0) = by(zero, (L.real_real_power_def, L.if_not_P, L.if_P))
        if y == 0:
            one: power(x, y) == (1 if y == 0 else 0) == 1 = by(val, L.if_P)
            fin: 0 <= power(x, y) = by(linarith, one)
        else:
            nil: power(x, y) == (1 if y == 0 else 0) == 0 = by(val, L.if_not_P)
            fin: 0 <= power(x, y) = by(linarith, nil)


@theorem(theory="transcendentals")
def rpow_lt2(x: real, y: real, z: real):
    given(h=0 <= x, hxy=x < y, hz=0 < z)
    show(power(x, z) < power(y, z))
    ypos: 0 < y = linarith
    if 0 < x:
        l: log(x) < log(y) = L.log_mono_lt_imp
        zl: z * log(x) < z * log(y) = by(nlinarith, l, hz)
        e: exp(z * log(x)) < exp(z * log(y)) = L.real_exp_mono_lt
        px: power(x, z) == exp(z * log(x)) = by((L.real_real_power_def, L.if_P))
        py: power(y, z) == exp(z * log(y)) = by((L.real_real_power_def, L.if_P))
        fin: power(x, z) < power(y, z) = by(linarith, e, px, py)
    else:
        zero: x == 0 = auto
        pos: 0 < power(y, z) = L.rpow_pos_lt
        irr: ~(real(0) < 0) = auto
        nz: ~(z == 0) = by(auto, hz)
        val: power(x, z) == power(real(0), z) == 0 = by(zero, (L.real_real_power_def, L.if_not_P, L.if_P, L.if_not_P))
        fin: power(x, z) < power(y, z) = by(linarith, val, pos)


@theorem(theory="transcendentals")
def rpow_zero(y: real):
    show(power(real(0), y) == (1 if y == 0 else 0))
    irr: ~(real(0) < 0) = auto
    same: real(0) == 0 = auto
    return by((L.real_real_power_def, L.if_not_P, L.if_P))


@theorem(theory="transcendentals")
def rpow_nat_sub(x: real, m: nat, n: nat):
    given(h=~(x == 0))
    show(power(x, real(m) - real(n)) == power(x, m) / power(x, n))
    for a in nat:
        for b in nat:
            if b <= a:
                sub: real(a - b) == real(a) - real(b) = by((L.real_of_nat_minus, L.if_P))
                val: power(x, real(a) - real(b)) == power(x, real(a - b)) == power(x, a - b) == power(x, a) / power(x, b) = by(sub, L.rpow_pow, L.real_pow_sub)
    up: all(all(implies(b <= a, power(x, real(a) - real(b)) == power(x, a) / power(x, b)) for b in nat) for a in nat)
    if n <= m:
        out: power(x, real(m) - real(n)) == power(x, m) / power(x, n) = up
    else:
        le: m <= n = by(linarith)
        back: power(x, real(n) - real(m)) == power(x, n) / power(x, m) = up
        # d stands for real(n) - real(m): the stored form of -(real(n) - real(m)) does not parse back
        for d in real:
            if d == real(n) - real(m):
                dv: d == real(n) - real(m)
                neg: real(m) - real(n) == -d = by(linarith, dv)
                out: power(x, real(m) - real(n)) == power(x, -d) == real_inverse(power(x, d)) == real_inverse(power(x, real(n) - real(m))) == real_inverse(power(x, n) / power(x, m)) == power(x, m) * real_inverse(power(x, n)) == power(x, m) / power(x, n) = by(neg, L.rpow_neg, dv, back, ((L.real_divide_def, L.real_inv_mul, L.real_inv_inv, L.real_mult_comm)), L.real_divide_def)
        any_d: all(implies(d == real(n) - real(m), power(x, real(m) - real(n)) == power(x, m) / power(x, n)) for d in real)
        refl: real(n) - real(m) == real(n) - real(m) = L.eq_refl
        out: power(x, real(m) - real(n)) == power(x, m) / power(x, n) = by(any_d, refl)


@theorem(theory="transcendentals")
def rpow_add_integer(m: real, n: real, x: real):
    given(hm=integer(m), hn=integer(n), hz=~((x == 0) & ((m + n == 0) & ~(n == 0))))
    show(power(x, m + n) == power(x, m) * power(x, n))
    if x == 0:
        x0: x == 0
        zm: power(real(0), m) == (1 if m == 0 else 0) = L.rpow_zero
        zn: power(real(0), n) == (1 if n == 0 else 0) = L.rpow_zero
        zs: power(real(0), m + n) == (1 if m + n == 0 else 0) = L.rpow_zero
        if n == 0:
            n0: n == 0
            s: m + n == m = by(linarith, n0)
            p1: power(x, n) == power(x, real(0)) == 1 = by(n0, L.rpow_0)
            out: power(x, m + n) == power(x, m) == power(x, m) * 1 == power(x, m) * power(x, n) = by(s, L.real_mul_rid, p1)
        else:
            sn: ~(m + n == 0) = auto
            v1: power(x, m + n) == power(real(0), m + n) == 0 = by(x0, (L.rpow_zero, L.if_not_P))
            v2: power(x, n) == power(real(0), n) == 0 = by(x0, (L.rpow_zero, L.if_not_P))
            out: power(x, m + n) == 0 == power(x, m) * 0 == power(x, m) * power(x, n) = by(v1, L.real_mul_rzero, v2)
    else:
        for t in real:
            if integer(t):
                cases: any(t == real(k) for k in nat) | any(t == -real(k) for k in nat) = L.integer_cases
                if any(t == real(k) for k in nat):
                    ex: any(t == real(k) for k in nat)
                    k = choose(ex)
                    tk: t == real(k)
                    z: real(0) == of_nat(0) = L.real_zero_def
                    e2: t == real(k) - of_nat(0) = by(linarith, tk, z)
                    i1: any(t == real(k) - real(b) for b in nat) = by(witness=0)
                    i2: any(any(t == real(a) - real(b) for b in nat) for a in nat) = by(witness=k)
                elif any(t == -real(k) for k in nat):
                    ex: any(t == -real(k) for k in nat)
                    k = choose(ex)
                    tk: t == -real(k)
                    z: real(0) == of_nat(0) = L.real_zero_def
                    e2: t == of_nat(0) - real(k) = by(linarith, tk, z)
                    i1: any(t == of_nat(0) - real(b) for b in nat) = by(witness=k)
                    i2: any(any(t == real(a) - real(b) for b in nat) for a in nat) = by(witness=0)
        split: all(implies(integer(t), any(any(t == real(a) - real(b) for b in nat) for a in nat)) for t in real)
        sm: any(any(m == real(a) - real(b) for b in nat) for a in nat) = split
        a = choose(sm)
        sm2: any(m == real(a) - real(b) for b in nat)
        b = choose(sm2)
        em: m == real(a) - real(b)
        tn: any(any(n == real(a) - real(b) for b in nat) for a in nat) = split
        c = choose(tn)
        tn2: any(n == real(c) - real(b) for b in nat)
        d = choose(tn2)
        en: n == real(c) - real(d)
        ac: real(a + c) == real(a) + real(c) = L.real_of_nat_add
        bd: real(b + d) == real(b) + real(d) = L.real_of_nat_add
        es: m + n == real(a + c) - real(b + d) = by(linarith, em, en, ac, bd)
        pm: power(x, m) == power(x, real(a) - real(b)) == power(x, a) / power(x, b) = by(em, L.rpow_nat_sub)
        pn: power(x, n) == power(x, real(c) - real(d)) == power(x, c) / power(x, d) = by(en, L.rpow_nat_sub)
        ps: power(x, m + n) == power(x, real(a + c) - real(b + d)) == power(x, a + c) / power(x, b + d) == power(x, a) * power(x, c) / (power(x, b) * power(x, d)) = by(es, L.rpow_nat_sub, (L.real_pow_add, L.real_pow_add))
        bz: ~(power(x, b) == 0) = L.real_pow_nz
        dz: ~(power(x, d) == 0) = L.real_pow_nz
        frac: power(x, a) / power(x, b) * (power(x, c) / power(x, d)) == power(x, a) * real_inverse(power(x, b)) * (power(x, c) * real_inverse(power(x, d))) == power(x, a) * power(x, c) * (real_inverse(power(x, b)) * real_inverse(power(x, d))) == power(x, a) * power(x, c) * real_inverse(power(x, b) * power(x, d)) == power(x, a) * power(x, c) / (power(x, b) * power(x, d)) = by((L.real_divide_def, L.real_divide_def), ring, L.real_inv_mul, L.real_divide_def)
        out: power(x, m + n) == power(x, a) * power(x, c) / (power(x, b) * power(x, d)) == power(x, a) / power(x, b) * (power(x, c) / power(x, d)) == power(x, m) * power(x, n) = by(ps, frac, (pm, pn))


@theorem(theory="transcendentals")
def real_differentiable_at_tan(x: real):
    given(h=~(cos(x) == 0))
    show(real_differentiable(tan, atreal(x)))
    d: has_real_derivative(tan, power(sec(x), 2), atreal(x)) = L.has_real_derivative_tan
    ex: any(has_real_derivative(tan, f1, atreal(x)) for f1 in real) = by(witness=power(sec(x), 2))
    return L.real_differentiable_def


@theorem(theory="transcendentals")
def reallim_rpow_compose(f: Fn[a, real], g: Fn[a, real], l: real, m: real, net: "'a net"):
    given(hf=tendsto_real(f, l, net), hg=tendsto_real(g, m, net), hl=0 < l)
    show(tendsto_real(lambda x: power(f(x), g(x)), power(l, m), net))
    lc: real_continuous(log, atreal(l)) = L.real_continuous_at_log
    lf: tendsto_real(lambda x: log(f(x)), log(l), net) = L.reallim_real_continuous_function
    glf: tendsto_real(lambda x: g(x) * log(f(x)), m * log(l), net) = L.reallim_mul
    ec: real_continuous(exp, atreal(m * log(l))) = L.real_continuous_at_exp
    c: tendsto_real(lambda x: exp(g(x) * log(f(x))), exp(m * log(l)), net) = L.reallim_real_continuous_function(ec, glf)
    pos: eventually(lambda x: 0 < f(x), net) = L.reallim_eventually_lbound
    for x in a:
        if 0 < f(x):
            v: power(f(x), g(x)) == exp(g(x) * log(f(x))) = by((L.real_real_power_def, L.if_P))
            w: exp(g(x) * log(f(x))) == power(f(x), g(x)) = v
    ev: eventually(lambda x: exp(g(x) * log(f(x))) == power(f(x), g(x)), net) = L.eventually_mono
    lim: power(l, m) == exp(m * log(l)) = by((L.real_real_power_def, L.if_P))
    d: tendsto_real(lambda x: power(f(x), g(x)), exp(m * log(l)), net) = L.reallim_transform_eventually
    return by(lim, d)


@theorem(theory="transcendentals")
def real_cauchy_hadamard_radius_uniform(a: Fn[nat, real], b: real, k: Set[nat], s: Set[real]):
    given(hl=has_limsup(lambda n: root(n, abs(a(n))), b, within(sequentially, k)), hc=real_compact(s),
          hb=all(b * abs(x) < 1 for x in real if x in s))
    show(any(all(implies(0 < e, any(all(all(implies((N <= n) & (x in s), abs(sum(k & nat_interval(0, n), lambda i: a(i) * power(x, i)) - l(x)) < e) for x in real) for n in nat) for N in nat)) for e in real) for l in real_functions))
    # a bound R of |x| on s that is still inside the radius of convergence
    if s == set():
        r0: (0 <= real(0)) & (b * 0 < 1) = by(arith)
        for x in real:
            if x in s:
                bad: abs(x) <= 0 = by(auto, L.member_empty_simp)
        r0x: ((0 <= real(0)) & (b * 0 < 1)) & all(implies(x in s, abs(x) <= 0) for x in real) = L.conjI
        some_r: any(((0 <= r) & (b * r < 1)) & all(implies(x in s, abs(x) <= r) for x in real) for r in real) = by(witness=0)
    else:
        c: real_continuous_on(abs, s) = L.real_continuous_on_abs
        top: any((x in s) & all(implies(y in s, abs(y) <= abs(x)) for y in real) for x in real) = L.real_continuous_attains_sup
        x0 = choose(top)
        xin: x0 in s = L.conjD1
        xtop: all(implies(y in s, abs(y) <= abs(x0)) for y in real) = L.conjD2
        r1: 0 <= abs(x0) = L.real_abs_pos
        r2: b * abs(x0) < 1 = hb
        r3: (0 <= abs(x0)) & (b * abs(x0) < 1) = L.conjI
        r4: ((0 <= abs(x0)) & (b * abs(x0) < 1)) & all(implies(x in s, abs(x) <= abs(x0)) for x in real) = by(L.conjI, r3, xtop)
        some_r: any(((0 <= r) & (b * r < 1)) & all(implies(x in s, abs(x) <= r) for x in real) for r in real) = by(witness=abs(x0))
    r = choose(some_r)
    rr: (0 <= r) & (b * r < 1) = L.conjD1
    r_pos: 0 <= r = L.conjD1
    r_in: b * r < 1 = L.conjD2
    r_top: all(implies(x in s, abs(x) <= r) for x in real) = L.conjD2
    # the majorant |a n| * r ^ n is summable by the root test
    for n in nat:
        apos: 0 <= abs(a(n)) = L.real_abs_pos
        roots: 0 <= root(n, abs(a(n))) = L.root_pos_le
    ev_root: eventually(lambda n: 0 <= root(n, abs(a(n))), within(sequentially, k)) = L.always_eventually
    for n in nat:
        again: 0 <= r = r_pos
    ev_r: eventually(lambda n: 0 <= r, within(sequentially, k)) = L.always_eventually
    const: tendsto_real(lambda n: r, r, within(sequentially, k)) = L.reallim_const
    lim: has_limsup(lambda n: root(n, abs(a(n))) * r, b * r, within(sequentially, k)) = L.has_limsup_mul_reallim_right
    for n in nat:
        if n in k:
            if 1 <= n:
                npos: 0 < n = linarith
                n0: ~(n == 0) = by(auto, L.less_lesseq, npos)
                out: root(n, abs(a(n))) * r == root(n, abs(a(n))) * root(n, power(r, n)) == root(n, abs(a(n)) * power(r, n)) = by(L.real_root_pow2, L.real_root_mul)
    late: any(all(implies(n in k, implies(N <= n, root(n, abs(a(n))) * r == root(n, abs(a(n)) * power(r, n)))) for n in nat) for N in nat) = by(witness=1)
    late2: finite(k) | any(all(implies(n in k, implies(N <= n, root(n, abs(a(n))) * r == root(n, abs(a(n)) * power(r, n)))) for n in nat) for N in nat) = L.disjI2
    same: eventually(lambda n: root(n, abs(a(n))) * r == root(n, abs(a(n)) * power(r, n)), within(sequentially, k)) = L.eventually_sequentially_within
    lim2: has_limsup(lambda n: root(n, abs(a(n)) * power(r, n)), b * r, within(sequentially, k)) = L.has_limsup_transform
    for n in nat:
        if n in k:
            p1: 0 <= abs(a(n)) = L.real_abs_pos
            p2: 0 <= power(r, n) = L.real_pow_le
            p3: 0 <= abs(a(n)) * power(r, n) = L.real_le_mul
    summable: real_summable(k, lambda n: abs(a(n)) * power(r, n)) = L.real_series_root_test
    total: any(real_sums(lambda n: abs(a(n)) * power(r, n), l, k) for l in real) = by(L.real_summable_def, summable)
    # and it dominates a n * x ^ n on s
    for i in nat:
        for x in real:
            if 0 <= i:
                if i in k:
                    if x in s:
                        xr: abs(x) <= r = r_top
                        q0: 0 <= abs(x) = L.real_abs_pos
                        q1: power(abs(x), i) <= power(r, i) = L.real_pow_le2
                        q2: 0 <= abs(a(i)) = L.real_abs_pos
                        q3: abs(a(i)) * power(abs(x), i) <= abs(a(i)) * power(r, i) = L.real_le_lmul
                        q4: abs(a(i) * power(x, i)) == abs(a(i)) * abs(power(x, i)) == abs(a(i)) * power(abs(x), i) = by(L.real_abs_mul, L.real_abs_pow)
                        q5: abs(a(i) * power(x, i)) <= abs(a(i)) * power(r, i) = by(linarith, q3, q4)
    dominated: any(all(all(implies(N <= i, implies(i in k, implies(x in s, abs(a(i) * power(x, i)) <= abs(a(i)) * power(r, i)))) for x in real) for i in nat) for N in nat) = by(witness=0)
    uniform: any(all(implies(0 < e, any(all(all(implies(N <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: a(j) * power(x, j)) - l(x)) < e)) for x in real) for i in nat) for N in nat)) for e in real) for l in real_functions) = L.real_series_comparison_uniform(total, dominated)
    l = choose(uniform)
    for e in real:
        if 0 < e:
            near: any(all(all(implies(N <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: a(j) * power(x, j)) - l(x)) < e)) for x in real) for i in nat) for N in nat) = all(implies(0 < e, any(all(all(implies(N <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: a(j) * power(x, j)) - l(x)) < e)) for x in real) for i in nat) for N in nat)) for e in real)
            N0 = choose(near)
            close: all(all(implies(N0 <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: a(j) * power(x, j)) - l(x)) < e)) for x in real) for i in nat)
            for n in nat:
                for x in real:
                    if (N0 <= n) & (x in s):
                        c1: N0 <= n = L.conjD1
                        c2: x in s = L.conjD2
                        c3: abs(sum(k & nat_interval(0, n), lambda i: a(i) * power(x, i)) - l(x)) < e = close
            some: any(all(all(implies((N <= n) & (x in s), abs(sum(k & nat_interval(0, n), lambda i: a(i) * power(x, i)) - l(x)) < e) for x in real) for n in nat) for N in nat) = by(witness=N0)
    return by(witness=l)


# --- inverse trigonometric functions, real powers, derived power series ---

NEW += [
    ("asn", {
        "name": "asn_works", "ty": "thm", "vars": {"y": "real"},
        "prop": "-1 ≤ y ⟶ y ≤ 1 ⟶ -(pi / 2) ≤ asn y ∧ asn y ≤ pi / 2 ∧ sin (asn y) = y"}),
    ("acs_cos", {
        "name": "acs_pi2_sub_asn", "ty": "thm", "vars": {"y": "real"},
        "prop": "-1 ≤ y ⟶ y ≤ 1 ⟶ acs y = pi / 2 - asn y"}),
    ("rpow_lneg", {
        "name": "rpow_neg_cases", "ty": "thm", "vars": {"y": "real"},
        "prop": "(∀x::real. (-x) ^ y = -(x ^ y)) ∨ (∀x::real. (-x) ^ y = x ^ y)"}),
    ("real_continuous_within_acs", {
        "name": "asn_upper_near", "ty": "thm", "vars": {"e": "real", "x": "real"},
        "prop": "-1 ≤ x ⟶ x ≤ 1 ⟶ 0 < e ⟶ (∃d. 0 < d ∧ (∀t. -1 ≤ t ⟶ t ≤ 1 ⟶ t < x + d ⟶ asn t < asn x + e))"}),
    ("asn_upper_near", {
        "name": "asn_near", "ty": "thm", "vars": {"e": "real", "x": "real"},
        "prop": "-1 ≤ x ⟶ x ≤ 1 ⟶ 0 < e ⟶ (∃d. 0 < d ∧ (∀t. -1 ≤ t ⟶ t ≤ 1 ⟶ abs (t - x) < d ⟶ abs (asn t - asn x) < e))"}),
]


@theorem(theory="transcendentals")
def atn_neg(x: real):
    show(atn(-x) == -atn(x))
    b: abs(atn(x)) < pi / 2 = L.atn_bound
    lo: -(pi / 2) < -atn(x) = by(linarith, b)
    hi: -atn(x) < pi / 2 = by(linarith, b)
    t: tan(-atn(x)) == -tan(atn(x)) == -x = by(L.tan_neg, L.atn_tan)
    back: atn(tan(-atn(x))) == -atn(x) = L.tan_atn
    fin: atn(-x) == atn(tan(-atn(x))) == -atn(x) = by(t, back)


@theorem(theory="transcendentals")
def atn_neg_alt(c: real, x: real):
    show(atn(-c * x) == -atn(c * x))
    e: -c * x == -(c * x) = ring
    fin: atn(-c * x) == atn(-(c * x)) == -atn(c * x) = by(e, L.atn_neg)


@theorem(theory="transcendentals")
def atn_mono_lt_eq(x: real, y: real):
    show((atn(x) < atn(y)) == (x < y))
    bx: abs(atn(x)) < pi / 2 = L.atn_bound
    yb: abs(atn(y)) < pi / 2 = L.atn_bound
    x1: -(pi / 2) < atn(x) = by(linarith, bx)
    x2: atn(x) < pi / 2 = by(linarith, bx)
    y1: -(pi / 2) < atn(y) = by(linarith, yb)
    y2: atn(y) < pi / 2 = by(linarith, yb)
    m: (tan(atn(x)) < tan(atn(y))) == (atn(x) < atn(y)) = by(L.tan_mono_lt_eq, x1, x2, y1, y2)
    ex: tan(atn(x)) == x = L.atn_tan
    ey: tan(atn(y)) == y = L.atn_tan
    return by(auto, m, ex, ey)


@theorem(theory="transcendentals")
def atn_mono_lt(x: real, y: real):
    given(h=x < y)
    show(atn(x) < atn(y))
    bx: abs(atn(x)) < pi / 2 = L.atn_bound
    yb: abs(atn(y)) < pi / 2 = L.atn_bound
    x1: -(pi / 2) < atn(x) = by(linarith, bx)
    x2: atn(x) < pi / 2 = by(linarith, bx)
    y1: -(pi / 2) < atn(y) = by(linarith, yb)
    y2: atn(y) < pi / 2 = by(linarith, yb)
    m: (tan(atn(x)) < tan(atn(y))) == (atn(x) < atn(y)) = by(L.tan_mono_lt_eq, x1, x2, y1, y2)
    ex: tan(atn(x)) == x = L.atn_tan
    ey: tan(atn(y)) == y = L.atn_tan
    t: tan(atn(x)) < tan(atn(y)) = by(linarith, h, ex, ey)
    return by(auto, m, t)


@theorem(theory="transcendentals")
def atn_mono_le_eq(x: real, y: real):
    show((atn(x) <= atn(y)) == (x <= y))
    m: (atn(y) < atn(x)) == (y < x) = L.atn_mono_lt_eq
    a: (~(atn(y) < atn(x))) == (atn(x) <= atn(y)) = L.real_not_lt
    b: (~(y < x)) == (x <= y) = L.real_not_lt
    return by(auto, m, a, b)


@theorem(theory="transcendentals")
def atn_inj(x: real, y: real):
    show((atn(x) == atn(y)) == (x == y))
    if atn(x) == atn(y):
        h: atn(x) == atn(y)
        fwd: x == tan(atn(x)) == tan(atn(y)) == y = by(L.atn_tan, h, L.atn_tan)
    if x == y:
        h: x == y
        bwd: atn(x) == atn(y) == atn(y) = by(h, L.eq_refl)
    return by(L.iffI, fwd, bwd)


@theorem(theory="transcendentals")
def atn_pos_lt(x: real):
    show((0 < atn(x)) == (0 < x))
    m: (atn(0) < atn(x)) == (0 < x) = L.atn_mono_lt_eq
    z: atn(0) == 0 = L.atn_0
    return by(auto, m, z)


@theorem(theory="transcendentals")
def atn_pos_le(x: real):
    show((0 <= atn(x)) == (0 <= x))
    m: (atn(0) <= atn(x)) == (0 <= x) = L.atn_mono_le_eq
    z: atn(0) == 0 = L.atn_0
    return by(auto, m, z)


@theorem(theory="transcendentals")
def atn_lt_pi4_pos(x: real):
    given(h=x < 1)
    show(atn(x) < pi / 4)
    m: atn(x) < atn(1) = by(L.atn_mono_lt, h)
    o: atn(1) == pi / 4 = L.atn_1
    return by(linarith, m, o)


@theorem(theory="transcendentals")
def atn_lt_pi4_neg(x: real):
    given(h=-1 < x)
    show(-(pi / 4) < atn(x))
    k: -x < 1 = by(linarith, h)
    m: atn(-x) < atn(1) = by(L.atn_mono_lt, k)
    o: atn(1) == pi / 4 = L.atn_1
    n: atn(-x) == -atn(x) = L.atn_neg
    return by(linarith, m, o, n)


@theorem(theory="transcendentals")
def atn_lt_pi4(x: real):
    given(h=abs(x) < 1)
    show(abs(atn(x)) < pi / 4)
    h1: x < 1 = by(linarith, h)
    h2: -1 < x = by(linarith, h)
    a: atn(x) < pi / 4 = by(L.atn_lt_pi4_pos, h1)
    b: -(pi / 4) < atn(x) = by(L.atn_lt_pi4_neg, h2)
    return by(arith, a, b)


@theorem(theory="transcendentals")
def atn_le_pi4(x: real):
    given(h=abs(x) <= 1)
    show(abs(atn(x)) <= pi / 4)
    h1: x <= 1 = by(linarith, h)
    h2: -x <= 1 = by(linarith, h)
    a: atn(x) <= atn(1) = by(L.atn_mono_le_eq, h1)
    b: atn(-x) <= atn(1) = by(L.atn_mono_le_eq, h2)
    o: atn(1) == pi / 4 = L.atn_1
    n: atn(-x) == -atn(x) = L.atn_neg
    return by(arith, a, b, o, n)


@theorem(theory="transcendentals")
def cos_atn_nz(x: real):
    show(~(cos(atn(x)) == 0))
    b: abs(atn(x)) < pi / 2 = L.atn_bound
    a1: -(pi / 2) < atn(x) = by(linarith, b)
    a2: atn(x) < pi / 2 = by(linarith, b)
    p: 0 < cos(atn(x)) = by(L.cos_pos_pi, a1, a2)
    return by(arith, p)


@theorem(theory="transcendentals")
def tan_sec(x: real):
    given(h=~(cos(x) == 0))
    show(1 + power(tan(x), 2) == power(sec(x), 2))
    c: power(sin(x), 2) + power(cos(x), 2) == 1 = L.sin_circle
    t: tan(x) == sin(x) / cos(x) = L.tan_def
    s: sec(x) == 1 / cos(x) = L.sec_def
    tc: tan(x) * cos(x) == sin(x) / cos(x) * cos(x) == sin(x) = by(t, L.real_div_rmul)
    sc: sec(x) * cos(x) == 1 / cos(x) * cos(x) == 1 = by(s, L.real_div_rmul)
    ts: sin(x) * sec(x) == (tan(x) * cos(x)) * sec(x) == tan(x) * (sec(x) * cos(x)) == tan(x) * 1 == tan(x) = by(tc, ring, sc, ring)
    one: power(sec(x) * cos(x), 2) == power(real(1), 2) == 1 = by(sc, ring)
    e: power(sin(x) * sec(x), 2) + power(sec(x) * cos(x), 2) == (power(sin(x), 2) + power(cos(x), 2)) * power(sec(x), 2) == 1 * power(sec(x), 2) = by(ring, c)
    f: power(sin(x) * sec(x), 2) == power(tan(x), 2) == power(tan(x), 2) = by(ts, L.eq_refl)
    return by(linarith, one, e, f)


@theorem(theory="transcendentals")
def tan_sec_alt(x: real):
    given(h=~(cos(x) == 0))
    show(power(tan(x), 2) == power(sec(x), 2) - 1)
    e: 1 + power(tan(x), 2) == power(sec(x), 2) = by(L.tan_sec, h)
    return by(linarith, e)


@theorem(theory="transcendentals")
def cot_csc_alt(x: real):
    given(h=~(sin(x) == 0))
    show(power(cot(x), 2) == power(csc(x), 2) - 1)
    c: power(sin(x), 2) + power(cos(x), 2) == 1 = L.sin_circle
    t: cot(x) == cos(x) / sin(x) = L.cot_def
    s: csc(x) == 1 / sin(x) = L.csc_def
    tc: cot(x) * sin(x) == cos(x) / sin(x) * sin(x) == cos(x) = by(t, L.real_div_rmul)
    sc: csc(x) * sin(x) == 1 / sin(x) * sin(x) == 1 = by(s, L.real_div_rmul)
    ts: cos(x) * csc(x) == (cot(x) * sin(x)) * csc(x) == cot(x) * (csc(x) * sin(x)) == cot(x) * 1 == cot(x) = by(tc, ring, sc, ring)
    one: power(csc(x) * sin(x), 2) == power(real(1), 2) == 1 = by(sc, ring)
    e: power(csc(x) * sin(x), 2) + power(cos(x) * csc(x), 2) == (power(sin(x), 2) + power(cos(x), 2)) * power(csc(x), 2) == 1 * power(csc(x), 2) = by(ring, c)
    f: power(cos(x) * csc(x), 2) == power(cot(x), 2) == power(cot(x), 2) = by(ts, L.eq_refl)
    return by(linarith, one, e, f)


@theorem(theory="transcendentals")
def cos_atn(x: real):
    show(cos(atn(x)) == 1 / sqrt(1 + power(x, 2)))
    b: abs(atn(x)) < pi / 2 = L.atn_bound
    c: cos(atn(x)) == 1 / sqrt(1 + power(tan(atn(x)), 2)) = L.cos_tan
    t: tan(atn(x)) == x = L.atn_tan
    fin: cos(atn(x)) == 1 / sqrt(1 + power(tan(atn(x)), 2)) == 1 / sqrt(1 + power(x, 2)) = by(c, t)


@theorem(theory="transcendentals")
def atn_abs(x: real):
    show(atn(abs(x)) == abs(atn(x)))
    if 0 <= x:
        h: 0 <= x
        p: 0 <= atn(x) = by(L.atn_pos_le, h)
        ax: abs(x) == x = by(arith, h)
        aa: atn(x) == abs(atn(x)) = by(arith, p)
        fin: atn(abs(x)) == atn(x) == abs(atn(x)) = by(ax, aa)
    else:
        h: ~(0 <= x)
        h1: 0 <= -x = by(arith, h)
        n: atn(-x) == -atn(x) = L.atn_neg
        p: 0 <= atn(-x) = by(L.atn_pos_le, h1)
        ax: abs(x) == -x = by(arith, h)
        aa: atn(-x) == abs(atn(x)) = by(arith, p, n)
        fin: atn(abs(x)) == atn(-x) == abs(atn(x)) = by(ax, aa)


@theorem(theory="transcendentals")
def atn_inv(x: real):
    given(h=0 < x)
    show(atn(real_inverse(x)) == pi / 2 - atn(x))
    b: abs(atn(x)) < pi / 2 = L.atn_bound
    p: 0 < atn(x) = by(L.atn_pos_lt, h)
    a1: -(pi / 2) < pi / 2 - atn(x) = by(linarith, b)
    a2: pi / 2 - atn(x) < pi / 2 = by(linarith, p)
    a3: -(pi / 2) < atn(x) = by(linarith, b)
    a4: atn(x) < pi / 2 = by(linarith, b)
    c: 0 < cos(atn(x)) = by(L.cos_pos_pi, a3, a4)
    e: tan(atn(x)) == x = L.atn_tan
    t: tan(atn(x)) == sin(atn(x)) / cos(atn(x)) = L.tan_def
    s: sin(atn(x)) == x * cos(atn(x)) = by(arith, e, t, c)
    q: tan(pi / 2 - atn(x)) == cot(atn(x)) = L.tan_cot
    d: cot(atn(x)) == cos(atn(x)) / sin(atn(x)) = L.cot_def
    sp: 0 < x * cos(atn(x)) = by(L.real_lt_mul, h, c)
    nx: ~(x == 0) = by(arith, h)
    r0: real_inverse(x) * (x * cos(atn(x))) == real_inverse(x) * x * cos(atn(x)) == 1 * cos(atn(x)) == cos(atn(x)) = by(ring, L.real_mul_linv, ring)
    r1: real_inverse(x) * (x * cos(atn(x))) == cos(atn(x)) = by(linarith, r0)
    r: real_inverse(x) == cos(atn(x)) / (x * cos(atn(x))) = by(L.real_eq_rdiv_eq, sp, r1)
    v: real_inverse(x) == cos(atn(x)) / (x * cos(atn(x))) == cos(atn(x)) / sin(atn(x)) == cot(atn(x)) == tan(pi / 2 - atn(x)) = by(r, s, d, q)
    k: atn(tan(pi / 2 - atn(x))) == pi / 2 - atn(x) = by(L.tan_atn, a1, a2)
    fin: atn(real_inverse(x)) == atn(tan(pi / 2 - atn(x))) == pi / 2 - atn(x) = by(v, k)


@theorem(theory="transcendentals")
def atn_abs_le_x(x: real):
    show(abs(atn(x)) <= abs(x))
    n: atn(abs(x)) == abs(atn(x)) = L.atn_abs
    e: tan(atn(abs(x))) == abs(x) = L.atn_tan
    b: abs(atn(abs(x))) < pi / 2 = L.atn_bound
    u: 0 <= atn(abs(x)) = by(arith, n)
    a1: -(pi / 2) < atn(abs(x)) = by(linarith, b)
    a2: atn(abs(x)) < pi / 2 = by(linarith, b)
    a3: atn(abs(x)) <= pi = by(linarith, u, a2)
    c: 0 < cos(atn(abs(x))) = by(L.cos_pos_pi, a1, a2)
    s: atn(abs(x)) * cos(atn(abs(x))) <= sin(atn(abs(x))) = by(L.sin_sub_mul_cos_pos, u, a3)
    q: atn(abs(x)) <= sin(atn(abs(x))) / cos(atn(abs(x))) = by(L.real_le_rdiv_eq, c, s)
    t: tan(atn(abs(x))) == sin(atn(abs(x))) / cos(atn(abs(x))) = L.tan_def
    k: atn(abs(x)) <= tan(atn(abs(x))) = by(linarith, q, t)
    return by(linarith, k, n, e)


@theorem(theory="transcendentals")
def tan_abs_ge_x(x: real):
    given(h=abs(x) < pi / 2)
    show(abs(x) <= abs(tan(x)))
    a1: -(pi / 2) < x = by(linarith, h)
    a2: x < pi / 2 = by(linarith, h)
    e: atn(tan(x)) == x = by(L.tan_atn, a1, a2)
    f: abs(atn(tan(x))) == abs(x) == abs(x) = by(e, L.eq_refl)
    b: abs(atn(tan(x))) <= abs(tan(x)) = L.atn_abs_le_x
    return by(linarith, b, f)


@theorem(theory="transcendentals")
def asn_works(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show((-(pi / 2) <= asn(y)) & ((asn(y) <= pi / 2) & (sin(asn(y)) == y)))
    pp: 0 < pi = L.pi_pos
    r: -(pi / 2) <= pi / 2 = by(linarith, pp)
    s1: sin(pi / 2) == 1 = L.real_sin_pi2
    s2: sin(-(pi / 2)) == -sin(pi / 2) = L.sin_neg
    lo: sin(-(pi / 2)) <= y = by(linarith, s1, s2, h1)
    hi: y <= sin(pi / 2) = by(linarith, s1, h2)
    sc: real_continuous_on(sin, real_closed_interval(-(pi / 2), pi / 2)) = L.sin_cont_on
    ivt: any(x in real_closed_interval(-(pi / 2), pi / 2) and sin(x) == y for x in real) = by(L.real_ivt_increasing, r, sc, lo, hi)
    x = choose(ivt)
    xi: x in real_closed_interval(-(pi / 2), pi / 2) = L.conjD1
    sx: sin(x) == y = L.conjD2
    xr: x in {p for p in real if -(pi / 2) <= p and p <= pi / 2} = by(L.real_closed_interval_def, xi)
    xc: -(pi / 2) <= x and x <= pi / 2 = by(L.member_collect, xr)
    x0: -(pi / 2) <= x = by(L.conjD1, xc)
    x1: x <= pi / 2 = by(L.conjD2, xc)
    m: -pi / 2 == -(pi / 2) = by(arith, pp)
    x2: -pi / 2 <= x = by(linarith, m, x0)
    fx: (-pi / 2 <= x) & ((x <= pi / 2) & (sin(x) == y)) = auto
    for z in real:
        if (-pi / 2 <= z) & ((z <= pi / 2) & (sin(z) == y)):
            z2: -pi / 2 <= z = auto
            z0: -(pi / 2) <= z = by(linarith, m, z2)
            z1: z <= pi / 2 = auto
            sz: sin(z) == y = auto
            e: sin(z) == sin(x) = by(linarith, sz, sx)
            eq: z == x = by(L.sin_inj_pi, z0, z1, x0, x1, e)
    val: asn(y) == x = by(L.asn_def, L.the_equality)
    gx: (-(pi / 2) <= x) & ((x <= pi / 2) & (sin(x) == y)) = auto
    return by(val, gx)


@theorem(theory="transcendentals")
def sin_asn(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show(sin(asn(y)) == y)
    w: (-(pi / 2) <= asn(y)) & ((asn(y) <= pi / 2) & (sin(asn(y)) == y)) = by(L.asn_works, h1, h2)
    return by(taut, w)


@theorem(theory="transcendentals")
def asn_sin(x: real):
    given(h1=-(pi / 2) <= x, h2=x <= pi / 2)
    show(asn(sin(x)) == x)
    a: -1 <= sin(x) = L.sin_lbound
    b: sin(x) <= 1 = L.sin_ubound
    w: (-(pi / 2) <= asn(sin(x))) & ((asn(sin(x)) <= pi / 2) & (sin(asn(sin(x))) == sin(x))) = by(L.asn_works, a, b)
    w1: -(pi / 2) <= asn(sin(x)) = by(taut, w)
    w2: asn(sin(x)) <= pi / 2 = by(taut, w)
    w3: sin(asn(sin(x))) == sin(x) = by(taut, w)
    return by(L.sin_inj_pi, w1, w2, h1, h2, w3)


@theorem(theory="transcendentals")
def ans_bounds_lt(y: real):
    given(h1=-1 < y, h2=y < 1)
    show((-(pi / 2) < asn(y)) & (asn(y) < pi / 2))
    g1: -1 <= y = by(linarith, h1)
    g2: y <= 1 = by(linarith, h2)
    w: (-(pi / 2) <= asn(y)) & ((asn(y) <= pi / 2) & (sin(asn(y)) == y)) = by(L.asn_works, g1, g2)
    w1: -(pi / 2) <= asn(y) = by(taut, w)
    w2: asn(y) <= pi / 2 = by(taut, w)
    w3: sin(asn(y)) == y = by(taut, w)
    s1: sin(pi / 2) == 1 = L.real_sin_pi2
    s2: sin(-(pi / 2)) == -sin(pi / 2) = L.sin_neg
    if asn(y) == pi / 2:
        e: asn(y) == pi / 2
        f: y == sin(asn(y)) == sin(pi / 2) == 1 = by(w3, e, s1)
        b: asn(y) < pi / 2 = by(linarith, f, h2)
    else:
        m2: ~(asn(y) == pi / 2)
        b: asn(y) < pi / 2 = by(arith, w2, m2)
    if asn(y) == -(pi / 2):
        e: asn(y) == -(pi / 2)
        f: y == sin(asn(y)) == sin(-(pi / 2)) == -sin(pi / 2) = by(w3, e, s2)
        a: -(pi / 2) < asn(y) = by(linarith, f, s1, h1)
    else:
        m1: ~(asn(y) == -(pi / 2))
        a: -(pi / 2) < asn(y) = by(arith, w1, m1)
    return by(L.conjI, a, b)


@theorem(theory="transcendentals")
def asn_0():
    show(asn(0) == 0)
    pp: 0 < pi = L.pi_pos
    a: -(pi / 2) <= 0 = by(linarith, pp)
    b: 0 <= pi / 2 = by(linarith, pp)
    s: sin(0) == 0 = L.real_sin_0
    e: asn(sin(0)) == 0 = by(L.asn_sin, a, b)
    fin: asn(0) == asn(sin(0)) == 0 = by(s, e)


@theorem(theory="transcendentals")
def asn_1():
    show(asn(1) == pi / 2)
    pp: 0 < pi = L.pi_pos
    a: -(pi / 2) <= pi / 2 = by(linarith, pp)
    b: pi / 2 <= pi / 2 = by(linarith, pp)
    s: sin(pi / 2) == 1 = L.real_sin_pi2
    e: asn(sin(pi / 2)) == pi / 2 = by(L.asn_sin, a, b)
    fin: asn(1) == asn(sin(pi / 2)) == pi / 2 = by(s, e)


@theorem(theory="transcendentals")
def asn_neg_1():
    show(asn(-1) == -(pi / 2))
    pp: 0 < pi = L.pi_pos
    a: -(pi / 2) <= pi / 2 = by(linarith, pp)
    b: -(pi / 2) <= -(pi / 2) = by(linarith, pp)
    s: sin(pi / 2) == 1 = L.real_sin_pi2
    n: sin(-(pi / 2)) == -sin(pi / 2) == -1 = by(L.sin_neg, s)
    e: asn(sin(-(pi / 2))) == -(pi / 2) = by(L.asn_sin, a, b)
    fin: asn(-1) == asn(sin(-(pi / 2))) == -(pi / 2) = by(n, e)


@theorem(theory="transcendentals")
def asn_bounds(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show((-(pi / 2) <= asn(y)) & (asn(y) <= pi / 2))
    w: (-(pi / 2) <= asn(y)) & ((asn(y) <= pi / 2) & (sin(asn(y)) == y)) = by(L.asn_works, h1, h2)
    a: -(pi / 2) <= asn(y) = by(L.conjD1, w)
    b: (asn(y) <= pi / 2) & (sin(asn(y)) == y) = by(L.conjD2, w)
    c: asn(y) <= pi / 2 = by(L.conjD1, b)
    return by(L.conjI, a, c)


@theorem(theory="transcendentals")
def asn_neg(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(asn(-x) == -asn(x))
    w: (-(pi / 2) <= asn(x)) & ((asn(x) <= pi / 2) & (sin(asn(x)) == x)) = by(L.asn_works, h1, h2)
    w1: -(pi / 2) <= asn(x) = by(taut, w)
    w2: asn(x) <= pi / 2 = by(taut, w)
    w3: sin(asn(x)) == x = by(taut, w)
    a: -(pi / 2) <= -asn(x) = by(linarith, w2)
    b: -asn(x) <= pi / 2 = by(linarith, w1)
    s: sin(-asn(x)) == -sin(asn(x)) == -x = by(L.sin_neg, w3)
    e: asn(sin(-asn(x))) == -asn(x) = by(L.asn_sin, a, b)
    fin: asn(-x) == asn(sin(-asn(x))) == -asn(x) = by(s, e)


@theorem(theory="transcendentals")
def cos_asn_nz(x: real):
    given(h1=-1 < x, h2=x < 1)
    show(~(cos(asn(x)) == 0))
    w: (-(pi / 2) < asn(x)) & (asn(x) < pi / 2) = by(L.ans_bounds_lt, h1, h2)
    a: -(pi / 2) < asn(x) = by(taut, w)
    b: asn(x) < pi / 2 = by(taut, w)
    p: 0 < cos(asn(x)) = by(L.cos_pos_pi, a, b)
    return by(arith, p)


@theorem(theory="transcendentals")
def asn_mono_lt_eq(x: real, y: real):
    given(hx=abs(x) <= 1, hy=abs(y) <= 1)
    show((asn(x) < asn(y)) == (x < y))
    x1: -1 <= x = by(linarith, hx)
    x2: x <= 1 = by(linarith, hx)
    y1: -1 <= y = by(linarith, hy)
    y2: y <= 1 = by(linarith, hy)
    u: (-(pi / 2) <= asn(x)) & ((asn(x) <= pi / 2) & (sin(asn(x)) == x)) = by(L.asn_works, x1, x2)
    v: (-(pi / 2) <= asn(y)) & ((asn(y) <= pi / 2) & (sin(asn(y)) == y)) = by(L.asn_works, y1, y2)
    u1: -(pi / 2) <= asn(x) = by(taut, u)
    u2: asn(x) <= pi / 2 = by(taut, u)
    u3: sin(asn(x)) == x = by(taut, u)
    v1: -(pi / 2) <= asn(y) = by(taut, v)
    v2: asn(y) <= pi / 2 = by(taut, v)
    v3: sin(asn(y)) == y = by(taut, v)
    m: (sin(asn(x)) < sin(asn(y))) == (asn(x) < asn(y)) = by(L.sin_mono_lt_eq, u1, u2, v1, v2)
    return by(auto, m, u3, v3)


@theorem(theory="transcendentals")
def asn_mono_lt(x: real, y: real):
    given(hx=-1 <= x, h=x < y, hy=y <= 1)
    show(asn(x) < asn(y))
    a: abs(x) <= 1 = by(arith, hx, h, hy)
    b: abs(y) <= 1 = by(arith, hx, h, hy)
    m: (asn(x) < asn(y)) == (x < y) = by(L.asn_mono_lt_eq, a, b)
    return by(taut, m, h)


@theorem(theory="transcendentals")
def asn_mono_le_eq(x: real, y: real):
    given(hx=abs(x) <= 1, hy=abs(y) <= 1)
    show((asn(x) <= asn(y)) == (x <= y))
    x1: -1 <= x = by(linarith, hx)
    x2: x <= 1 = by(linarith, hx)
    y1: -1 <= y = by(linarith, hy)
    y2: y <= 1 = by(linarith, hy)
    u: (-(pi / 2) <= asn(x)) & ((asn(x) <= pi / 2) & (sin(asn(x)) == x)) = by(L.asn_works, x1, x2)
    v: (-(pi / 2) <= asn(y)) & ((asn(y) <= pi / 2) & (sin(asn(y)) == y)) = by(L.asn_works, y1, y2)
    u1: -(pi / 2) <= asn(x) = by(taut, u)
    u2: asn(x) <= pi / 2 = by(taut, u)
    u3: sin(asn(x)) == x = by(taut, u)
    v1: -(pi / 2) <= asn(y) = by(taut, v)
    v2: asn(y) <= pi / 2 = by(taut, v)
    v3: sin(asn(y)) == y = by(taut, v)
    m: (sin(asn(x)) <= sin(asn(y))) == (asn(x) <= asn(y)) = by(L.sin_mono_le_eq, u1, u2, v1, v2)
    return by(auto, m, u3, v3)


@theorem(theory="transcendentals")
def asn_mono_le(x: real, y: real):
    given(hx=-1 <= x, h=x <= y, hy=y <= 1)
    show(asn(x) <= asn(y))
    a: abs(x) <= 1 = by(arith, hx, h, hy)
    b: abs(y) <= 1 = by(arith, hx, h, hy)
    m: (asn(x) <= asn(y)) == (x <= y) = by(L.asn_mono_le_eq, a, b)
    return by(taut, m, h)


@theorem(theory="transcendentals")
def asn_bounds_pi2(x: real):
    given(h1=0 <= x, h2=x <= 1)
    show((0 <= asn(x)) & (asn(x) <= pi / 2))
    g: -1 <= x = by(linarith, h1)
    w: (-(pi / 2) <= asn(x)) & ((asn(x) <= pi / 2) & (sin(asn(x)) == x)) = by(L.asn_works, g, h2)
    w1: -(pi / 2) <= asn(x) = by(taut, w)
    w2: asn(x) <= pi / 2 = by(taut, w)
    w3: sin(asn(x)) == x = by(taut, w)
    pp: 0 < pi = L.pi_pos
    a: -(pi / 2) <= 0 = by(linarith, pp)
    b: 0 <= pi / 2 = by(linarith, pp)
    m: (sin(0) <= sin(asn(x))) == (0 <= asn(x)) = by(L.sin_mono_le_eq, a, b, w1, w2)
    z: sin(0) == 0 = L.real_sin_0
    k: sin(0) <= sin(asn(x)) = by(linarith, z, w3, h1)
    return by(taut, m, k, w2)


@theorem(theory="transcendentals")
def acs_cos(x: real):
    given(h1=0 <= x, h2=x <= pi)
    show(acs(cos(x)) == x)
    for z in real:
        if (0 <= z) & ((z <= pi) & (cos(z) == cos(x))):
            z0: 0 <= z = auto
            z1: z <= pi = auto
            sz: cos(z) == cos(x) = auto
            eq: z == x = by(L.cos_inj_pi, z0, z1, h1, h2, sz)
    r: cos(x) == cos(x) = L.eq_refl
    fx: (0 <= x) & ((x <= pi) & (cos(x) == cos(x))) = auto
    return by(L.acs_def, L.the_equality)


@theorem(theory="transcendentals")
def acs_pi2_sub_asn(y: real):
    given(h1=-1 <= y, h2=y <= 1)
    show(acs(y) == pi / 2 - asn(y))
    w: (-(pi / 2) <= asn(y)) & (asn(y) <= pi / 2) = by(L.asn_bounds, h1, h2)
    w1: -(pi / 2) <= asn(y) = by(L.conjD1, w)
    w2: asn(y) <= pi / 2 = by(L.conjD2, w)
    c: cos(pi / 2 - asn(y)) == sin(asn(y)) == y = by(L.sin_cos, L.sin_asn)
    a: 0 <= pi / 2 - asn(y) = by(linarith, w2)
    b: pi / 2 - asn(y) <= pi = by(linarith, w1)
    e: acs(cos(pi / 2 - asn(y))) == pi / 2 - asn(y) = by(L.acs_cos, a, b)
    fin: acs(y) == acs(cos(pi / 2 - asn(y))) == pi / 2 - asn(y) = by(c, e)


@theorem(theory="transcendentals")
def acs_bounds_lt(y: real):
    given(h1=-1 < y, h2=y < 1)
    show((0 < acs(y)) & (acs(y) < pi))
    g1: -1 <= y = by(linarith, h1)
    g2: y <= 1 = by(linarith, h2)
    e: acs(y) == pi / 2 - asn(y) = by(L.acs_pi2_sub_asn, g1, g2)
    w: (-(pi / 2) < asn(y)) & (asn(y) < pi / 2) = by(L.ans_bounds_lt, h1, h2)
    w1: -(pi / 2) < asn(y) = by(L.conjD1, w)
    w2: asn(y) < pi / 2 = by(L.conjD2, w)
    a: 0 < acs(y) = by(linarith, e, w2)
    b: acs(y) < pi = by(linarith, e, w1)
    return by(L.conjI, a, b)


@theorem(theory="transcendentals")
def acs_0():
    show(acs(0) == pi / 2)
    e: acs(0) == pi / 2 - asn(0) = L.acs_pi2_sub_asn
    z: asn(0) == 0 = L.asn_0
    return by(linarith, e, z)


@theorem(theory="transcendentals")
def acs_1():
    show(acs(1) == 0)
    a: real(-1) <= 1 = linarith
    b: real(1) <= 1 = linarith
    e: acs(1) == pi / 2 - asn(1) = by(L.acs_pi2_sub_asn, a, b)
    z: asn(1) == pi / 2 = L.asn_1
    return by(linarith, e, z)


@theorem(theory="transcendentals")
def acs_neg_1():
    show(acs(-1) == pi)
    a: real(-1) <= -1 = linarith
    b: real(-1) <= 1 = linarith
    e: acs(-1) == pi / 2 - asn(-1) = by(L.acs_pi2_sub_asn, a, b)
    z: asn(-1) == -(pi / 2) = L.asn_neg_1
    return by(linarith, e, z)


@theorem(theory="transcendentals")
def acs_neg(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(acs(-x) == pi - acs(x))
    a: -1 <= -x = by(linarith, h2)
    b: -x <= 1 = by(linarith, h1)
    e: acs(-x) == pi / 2 - asn(-x) = by(L.acs_pi2_sub_asn, a, b)
    f: acs(x) == pi / 2 - asn(x) = by(L.acs_pi2_sub_asn, h1, h2)
    n: asn(-x) == -asn(x) = by(L.asn_neg, h1, h2)
    return by(linarith, e, f, n)


@theorem(theory="transcendentals")
def sin_acs_nz(x: real):
    given(h1=-1 < x, h2=x < 1)
    show(~(sin(acs(x)) == 0))
    w: (0 < acs(x)) & (acs(x) < pi) = by(L.acs_bounds_lt, h1, h2)
    a: 0 < acs(x) = by(L.conjD1, w)
    b: acs(x) < pi = by(L.conjD2, w)
    p: 0 < sin(acs(x)) = by(L.sin_pos_pi, a, b)
    return by(arith, p)


@theorem(theory="transcendentals")
def asn_plus_acs(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(asn(x) + acs(x) == pi / 2)
    e: acs(x) == pi / 2 - asn(x) = by(L.acs_pi2_sub_asn, h1, h2)
    return by(linarith, e)


@theorem(theory="transcendentals")
def asn_acs(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(asn(x) == pi / 2 - acs(x))
    e: acs(x) == pi / 2 - asn(x) = by(L.acs_pi2_sub_asn, h1, h2)
    return by(linarith, e)


@theorem(theory="transcendentals")
def acs_asn(x: real):
    given(h1=-1 <= x, h2=x <= 1)
    show(acs(x) == pi / 2 - asn(x))
    return by(L.acs_pi2_sub_asn, h1, h2)


@theorem(theory="transcendentals")
def asn_atn(x: real):
    given(h1=-1 < x, h2=x < 1)
    show(asn(x) == atn(x / sqrt(1 - power(x, 2))))
    g1: -1 <= x = by(linarith, h1)
    g2: x <= 1 = by(linarith, h2)
    w: (-(pi / 2) < asn(x)) & (asn(x) < pi / 2) = by(L.ans_bounds_lt, h1, h2)
    w1: -(pi / 2) < asn(x) = by(L.conjD1, w)
    w2: asn(x) < pi / 2 = by(L.conjD2, w)
    c: cos(asn(x)) == sqrt(1 - power(x, 2)) = by(L.cos_asn, g1, g2)
    e: sin(asn(x)) == x = by(L.sin_asn, g1, g2)
    t: tan(asn(x)) == sin(asn(x)) / cos(asn(x)) == x / sqrt(1 - power(x, 2)) = by(L.tan_def, (e, c))
    k: atn(tan(asn(x))) == asn(x) = by(L.tan_atn, w1, w2)
    fin: asn(x) == atn(tan(asn(x))) == atn(x / sqrt(1 - power(x, 2))) = by(k, t)


@theorem(theory="transcendentals")
def acs_atn(x: real):
    given(h1=-1 < x, h2=x < 1)
    show(acs(x) == pi / 2 - atn(x / sqrt(1 - power(x, 2))))
    g1: -1 <= x = by(linarith, h1)
    g2: x <= 1 = by(linarith, h2)
    w: (-(pi / 2) < asn(x)) & (asn(x) < pi / 2) = by(L.ans_bounds_lt, h1, h2)
    w1: -(pi / 2) < asn(x) = by(L.conjD1, w)
    w2: asn(x) < pi / 2 = by(L.conjD2, w)
    c: cos(asn(x)) == sqrt(1 - power(x, 2)) = by(L.cos_asn, g1, g2)
    e: sin(asn(x)) == x = by(L.sin_asn, g1, g2)
    t: tan(asn(x)) == sin(asn(x)) / cos(asn(x)) == x / sqrt(1 - power(x, 2)) = by(L.tan_def, (e, c))
    k: atn(tan(asn(x))) == asn(x) = by(L.tan_atn, w1, w2)
    k2: atn(x / sqrt(1 - power(x, 2))) == atn(tan(asn(x))) == asn(x) = by(t, k)
    f: acs(x) == pi / 2 - asn(x) = by(L.acs_pi2_sub_asn, g1, g2)
    return by(linarith, f, k2)


@theorem(theory="transcendentals")
def asn_acs_sqrt_pos(x: real):
    given(h1=0 <= x, h2=x <= 1)
    show(asn(x) == acs(sqrt(1 - power(x, 2))))
    g1: -1 <= x = by(linarith, h1)
    w: (0 <= asn(x)) & (asn(x) <= pi / 2) = by(L.asn_bounds_pi2, h1, h2)
    w1: 0 <= asn(x) = by(L.conjD1, w)
    w2: asn(x) <= pi / 2 = by(L.conjD2, w)
    w3: asn(x) <= pi = by(linarith, w1, w2)
    c: cos(asn(x)) == sqrt(1 - power(x, 2)) = by(L.cos_asn, g1, h2)
    k: acs(cos(asn(x))) == asn(x) = by(L.acs_cos, w1, w3)
    fin: asn(x) == acs(cos(asn(x))) == acs(sqrt(1 - power(x, 2))) = by(k, c)


@theorem(theory="transcendentals")
def asn_acs_sqrt_neg(x: real):
    given(h1=-1 <= x, h2=x <= 0)
    show(asn(x) == -acs(sqrt(1 - power(x, 2))))
    g2: x <= 1 = by(linarith, h2)
    a: 0 <= -x = by(linarith, h2)
    b: -x <= 1 = by(linarith, h1)
    e: asn(-x) == acs(sqrt(1 - power(-x, 2))) = by(L.asn_acs_sqrt_pos, a, b)
    q: power(-x, 2) == power(x, 2) = ring
    f: asn(-x) == acs(sqrt(1 - power(-x, 2))) == acs(sqrt(1 - power(x, 2))) = by(e, q)
    n: asn(-x) == -asn(x) = by(L.asn_neg, h1, g2)
    return by(linarith, f, n)


@theorem(theory="transcendentals")
def acs_asn_sqrt_pos(x: real):
    given(h1=0 <= x, h2=x <= 1)
    show(acs(x) == asn(sqrt(1 - power(x, 2))))
    g1: -1 <= x = by(linarith, h1)
    w: (0 <= asn(x)) & (asn(x) <= pi / 2) = by(L.asn_bounds_pi2, h1, h2)
    w1: 0 <= asn(x) = by(L.conjD1, w)
    w2: asn(x) <= pi / 2 = by(L.conjD2, w)
    f: acs(x) == pi / 2 - asn(x) = by(L.acs_pi2_sub_asn, g1, h2)
    a: -(pi / 2) <= acs(x) = by(linarith, f, w1, w2)
    b: acs(x) <= pi / 2 = by(linarith, f, w1)
    c: sin(acs(x)) == sqrt(1 - power(x, 2)) = by(L.sin_acs, g1, h2)
    k: asn(sin(acs(x))) == acs(x) = by(L.asn_sin, a, b)
    fin: acs(x) == asn(sin(acs(x))) == asn(sqrt(1 - power(x, 2))) = by(k, c)


@theorem(theory="transcendentals")
def has_real_derivative_asn_cos(x: real):
    given(h=abs(x) < 1)
    show(has_real_derivative(asn, real_inverse(cos(asn(x))), atreal(x)))
    h1: -1 < x = by(linarith, h)
    h2: x < 1 = by(linarith, h)
    g1: -1 <= x = by(linarith, h1)
    g2: x <= 1 = by(linarith, h2)
    e: sin(asn(x)) == x = by(L.sin_asn, g1, g2)
    o: real_open(real_open_interval(-(pi / 2), pi / 2)) = L.real_open_real_interval
    w: (-(pi / 2) < asn(x)) & (asn(x) < pi / 2) = by(L.ans_bounds_lt, h1, h2)
    i: asn(x) in real_open_interval(-(pi / 2), pi / 2) = by(L.in_real_open_interval, w)
    c: real_continuous_on(sin, real_open_interval(-(pi / 2), pi / 2)) = L.sin_cont_on
    for t in real:
        if t in real_open_interval(-(pi / 2), pi / 2):
            ti: t in real_open_interval(-(pi / 2), pi / 2)
            t3: -(pi / 2) < t and t < pi / 2 = by(L.in_real_open_interval, ti)
            t1: -(pi / 2) < t = by(L.conjD1, t3)
            t2: t < pi / 2 = by(L.conjD2, t3)
            t4: -(pi / 2) <= t = by(linarith, t1)
            t5: t <= pi / 2 = by(linarith, t2)
            assert asn(sin(t)) == t, by(L.asn_sin, t4, t5)
    d: has_real_derivative(sin, cos(asn(x)), atreal(asn(x))) = L.has_real_derivative_sin
    n: ~(cos(asn(x)) == 0) = by(L.cos_asn_nz, h1, h2)
    return by(L.has_real_derivative_inverse_strong_x, o, i, c, d, n, e)


@theorem(theory="transcendentals")
def has_real_derivative_acs_sin(x: real):
    given(h=abs(x) < 1)
    show(has_real_derivative(acs, -real_inverse(sin(acs(x))), atreal(x)))
    h1: -1 < x = by(linarith, h)
    h2: x < 1 = by(linarith, h)
    g1: -1 <= x = by(linarith, h1)
    g2: x <= 1 = by(linarith, h2)
    e: cos(acs(x)) == x = by(L.cos_acs, g1, g2)
    o: real_open(real_open_interval(0, pi)) = L.real_open_real_interval
    w: (0 < acs(x)) & (acs(x) < pi) = by(L.acs_bounds_lt, h1, h2)
    i: acs(x) in real_open_interval(0, pi) = by(L.in_real_open_interval, w)
    c: real_continuous_on(cos, real_open_interval(0, pi)) = L.cos_cont_on
    for t in real:
        if t in real_open_interval(0, pi):
            ti: t in real_open_interval(0, pi)
            t3: 0 < t and t < pi = by(L.in_real_open_interval, ti)
            t1: 0 < t = by(L.conjD1, t3)
            t2: t < pi = by(L.conjD2, t3)
            t4: 0 <= t = by(linarith, t1)
            t5: t <= pi = by(linarith, t2)
            assert acs(cos(t)) == t, by(L.acs_cos, t4, t5)
    d: has_real_derivative(cos, -sin(acs(x)), atreal(acs(x))) = L.has_real_derivative_cos
    n: ~(sin(acs(x)) == 0) = by(L.sin_acs_nz, h1, h2)
    n2: ~(-sin(acs(x)) == 0) = by(arith, n)
    r: has_real_derivative(acs, real_inverse(-sin(acs(x))), atreal(x)) = by(L.has_real_derivative_inverse_strong_x, o, i, c, d, n2, e)
    q: real_inverse(-sin(acs(x))) == -real_inverse(sin(acs(x))) = L.real_inv_neg
    return by(q, r)


@theorem(theory="transcendentals")
def asn_upper_near(x: real, e: real):
    given(h1=-1 <= x, h2=x <= 1, he=0 < e)
    show(any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(t < x + d, asn(t) < asn(x) + e))) for t in real) for d in real))
    w: (-(pi / 2) <= asn(x)) & (asn(x) <= pi / 2) = by(L.asn_bounds, h1, h2)
    w1: -(pi / 2) <= asn(x) = by(L.conjD1, w)
    sx: sin(asn(x)) == x = by(L.sin_asn, h1, h2)
    if asn(x) + e <= pi / 2:
        c: asn(x) + e <= pi / 2
        up: asn(x) < asn(x) + e = by(linarith, he)
        lt: sin(asn(x)) < sin(asn(x) + e) = by(L.sin_mono_lt, w1, up, c)
        dpos: 0 < sin(asn(x) + e) - x = by(linarith, lt, sx)
        for t in real:
            if -1 <= t:
                t1: -1 <= t
                if t <= 1:
                    t2: t <= 1
                    if t < x + (sin(asn(x) + e) - x):
                        t3: t < x + (sin(asn(x) + e) - x)
                        st: sin(asn(t)) == t = by(L.sin_asn, t1, t2)
                        v: (-(pi / 2) <= asn(t)) & (asn(t) <= pi / 2) = by(L.asn_bounds, t1, t2)
                        v2: asn(t) <= pi / 2 = by(L.conjD2, v)
                        if asn(t) < asn(x) + e:
                            near: asn(t) < asn(x) + e
                        else:
                            ge0: ~(asn(t) < asn(x) + e)
                            ge: asn(x) + e <= asn(t) = by(linarith, ge0)
                            lo: -(pi / 2) <= asn(x) + e = by(linarith, w1, he)
                            m: sin(asn(x) + e) <= sin(asn(t)) = by(L.sin_mono_le, lo, ge, v2)
                            near: asn(t) < asn(x) + e = by(linarith, m, st, t3)
        ball: all(implies(-1 <= t, implies(t <= 1, implies(t < x + (sin(asn(x) + e) - x), asn(t) < asn(x) + e))) for t in real)
        both: 0 < sin(asn(x) + e) - x and all(implies(-1 <= t, implies(t <= 1, implies(t < x + (sin(asn(x) + e) - x), asn(t) < asn(x) + e))) for t in real) = by(L.conjI, dpos, ball)
        fin: any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(t < x + d, asn(t) < asn(x) + e))) for t in real) for d in real) = by(witness=sin(asn(x) + e) - x)
    else:
        c: ~(asn(x) + e <= pi / 2)
        for t in real:
            if -1 <= t:
                t1: -1 <= t
                if t <= 1:
                    t2: t <= 1
                    if t < x + 1:
                        v: (-(pi / 2) <= asn(t)) & (asn(t) <= pi / 2) = by(L.asn_bounds, t1, t2)
                        v2: asn(t) <= pi / 2 = by(L.conjD2, v)
                        near: asn(t) < asn(x) + e = by(linarith, v2, c)
        ball: all(implies(-1 <= t, implies(t <= 1, implies(t < x + 1, asn(t) < asn(x) + e))) for t in real)
        one: 0 < real(1) = L.real_lt_01
        both: 0 < real(1) and all(implies(-1 <= t, implies(t <= 1, implies(t < x + 1, asn(t) < asn(x) + e))) for t in real) = by(L.conjI, one, ball)
        fin: any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(t < x + d, asn(t) < asn(x) + e))) for t in real) for d in real) = by(witness=1)


@theorem(theory="transcendentals")
def asn_near(x: real, e: real):
    given(h1=-1 <= x, h2=x <= 1, he=0 < e)
    show(any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e))) for t in real) for d in real))
    n1: -1 <= -x = by(linarith, h2)
    n2: -x <= 1 = by(linarith, h1)
    ua: any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(t < x + d, asn(t) < asn(x) + e))) for t in real) for d in real) = by(L.asn_upper_near, h1, h2, he)
    ub: any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(t < -x + d, asn(t) < asn(-x) + e))) for t in real) for d in real) = by(L.asn_upper_near, n1, n2, he)
    a = choose(ua)
    apos: 0 < a = L.conjD1
    aall: all(implies(-1 <= t, implies(t <= 1, implies(t < x + a, asn(t) < asn(x) + e))) for t in real) = L.conjD2
    b = choose(ub)
    bpos: 0 < b = L.conjD1
    ball: all(implies(-1 <= t, implies(t <= 1, implies(t < -x + b, asn(t) < asn(-x) + e))) for t in real) = L.conjD2
    nx: asn(-x) == -asn(x) = by(L.asn_neg, h1, h2)
    dpos: 0 < min(a, b) = by(linarith, apos, bpos)
    da: min(a, b) <= a = by(linarith)
    db: min(a, b) <= b = by(linarith)
    for t in real:
        if -1 <= t:
            t1: -1 <= t
            if t <= 1:
                t2: t <= 1
                if abs(t - x) < min(a, b):
                    t3: abs(t - x) < min(a, b)
                    s1: t < x + a = by(linarith, t3, da)
                    s2: -t < -x + b = by(linarith, t3, db)
                    s3: -1 <= -t = by(linarith, t2)
                    s4: -t <= 1 = by(linarith, t1)
                    p: asn(t) < asn(x) + e = by(aall, t1, t2, s1)
                    q: asn(-t) < asn(-x) + e = by(ball, s3, s4, s2)
                    nt: asn(-t) == -asn(t) = by(L.asn_neg, t1, t2)
                    lo: asn(x) - e < asn(t) = by(linarith, q, nt, nx)
                    near: abs(asn(t) - asn(x)) < e = by(arith, p, lo)
    dall: all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < min(a, b), abs(asn(t) - asn(x)) < e))) for t in real)
    both: 0 < min(a, b) and all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < min(a, b), abs(asn(t) - asn(x)) < e))) for t in real) = by(L.conjI, dpos, dall)
    return by(witness=min(a, b))


@theorem(theory="transcendentals")
def real_continuous_within_asn_strong(x: real):
    show(real_continuous(asn, within(atreal(x), {r for r in real if abs(r) <= 1})))
    for e in real:
        if 0 < e:
            he: 0 < e
            if abs(x) <= 1:
                h: abs(x) <= 1
                h1: -1 <= x = by(linarith, h)
                h2: x <= 1 = by(linarith, h)
                ex: any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e))) for t in real) for d in real) = by(L.asn_near, h1, h2, he)
                d = choose(ex)
                dpos: 0 < d = L.conjD1
                dall: all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e))) for t in real) = L.conjD2
                for t in real:
                    if t in {r for r in real if abs(r) <= 1}:
                        ts: t in {r for r in real if abs(r) <= 1}
                        u: abs(t) <= 1 = by(L.member_collect, ts)
                        u1: -1 <= t = by(linarith, u)
                        u2: t <= 1 = by(linarith, u)
                        if abs(t - x) < d:
                            t2: abs(t - x) < d
                            near: abs(asn(t) - asn(x)) < e = by(dall, u1, u2, t2)
                tall: all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e)) for t in real)
                both: 0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e)) for t in real) = by(L.conjI, dpos, tall)
                fin: any(0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e)) for t in real) for d in real) = by(witness=d)
            else:
                h: ~(abs(x) <= 1)
                dpos: 0 < abs(x) - 1 = by(linarith, h)
                for t in real:
                    if t in {r for r in real if abs(r) <= 1}:
                        ts: t in {r for r in real if abs(r) <= 1}
                        u: abs(t) <= 1 = by(L.member_collect, ts)
                        if abs(t - x) < abs(x) - 1:
                            t2: abs(t - x) < abs(x) - 1
                            near: abs(asn(t) - asn(x)) < e = by(linarith, t2, u)
                tall: all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < abs(x) - 1, abs(asn(t) - asn(x)) < e)) for t in real)
                both: 0 < abs(x) - 1 and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < abs(x) - 1, abs(asn(t) - asn(x)) < e)) for t in real) = by(L.conjI, dpos, tall)
                fin: any(0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e)) for t in real) for d in real) = by(witness=abs(x) - 1)
    eps: all(implies(0 < e, any(0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e)) for t in real) for d in real)) for e in real)
    return by(L.real_continuous_withinreal1, eps)


@theorem(theory="transcendentals")
def real_continuous_within_acs_strong(x: real):
    show(real_continuous(acs, within(atreal(x), {r for r in real if abs(r) <= 1})))
    for e in real:
        if 0 < e:
            he: 0 < e
            if abs(x) <= 1:
                h: abs(x) <= 1
                h1: -1 <= x = by(linarith, h)
                h2: x <= 1 = by(linarith, h)
                ex: any(0 < d and all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e))) for t in real) for d in real) = by(L.asn_near, h1, h2, he)
                d = choose(ex)
                dpos: 0 < d = L.conjD1
                dall: all(implies(-1 <= t, implies(t <= 1, implies(abs(t - x) < d, abs(asn(t) - asn(x)) < e))) for t in real) = L.conjD2
                for t in real:
                    if t in {r for r in real if abs(r) <= 1}:
                        ts: t in {r for r in real if abs(r) <= 1}
                        u: abs(t) <= 1 = by(L.member_collect, ts)
                        u1: -1 <= t = by(linarith, u)
                        u2: t <= 1 = by(linarith, u)
                        if abs(t - x) < d:
                            t2: abs(t - x) < d
                            near0: abs(asn(t) - asn(x)) < e = by(dall, u1, u2, t2)
                            at: acs(t) == pi / 2 - asn(t) = by(L.acs_asn, u1, u2)
                            ax: acs(x) == pi / 2 - asn(x) = by(L.acs_asn, h1, h2)
                            near: abs(acs(t) - acs(x)) < e = by(arith, near0, at, ax)
                tall: all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(acs(t) - acs(x)) < e)) for t in real)
                both: 0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(acs(t) - acs(x)) < e)) for t in real) = by(L.conjI, dpos, tall)
                fin: any(0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(acs(t) - acs(x)) < e)) for t in real) for d in real) = by(witness=d)
            else:
                h: ~(abs(x) <= 1)
                dpos: 0 < abs(x) - 1 = by(linarith, h)
                for t in real:
                    if t in {r for r in real if abs(r) <= 1}:
                        ts: t in {r for r in real if abs(r) <= 1}
                        u: abs(t) <= 1 = by(L.member_collect, ts)
                        if abs(t - x) < abs(x) - 1:
                            t2: abs(t - x) < abs(x) - 1
                            near: abs(acs(t) - acs(x)) < e = by(linarith, t2, u)
                tall: all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < abs(x) - 1, abs(acs(t) - acs(x)) < e)) for t in real)
                both: 0 < abs(x) - 1 and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < abs(x) - 1, abs(acs(t) - acs(x)) < e)) for t in real) = by(L.conjI, dpos, tall)
                fin: any(0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(acs(t) - acs(x)) < e)) for t in real) for d in real) = by(witness=abs(x) - 1)
    eps: all(implies(0 < e, any(0 < d and all(implies(t in {r for r in real if abs(r) <= 1}, implies(abs(t - x) < d, abs(acs(t) - acs(x)) < e)) for t in real) for d in real)) for e in real)
    return by(L.real_continuous_withinreal1, eps)


@theorem(theory="transcendentals")
def rpow_neg_cases(y: real):
    show(all(power(-x, y) == -power(x, y) for x in real) | all(power(-x, y) == power(x, y) for x in real))
    if any(any(odd(m) and (odd(n) and abs(y) == real(m) / real(n)) for n in nat) for m in nat):
        c: any(any(odd(m) and (odd(n) and abs(y) == real(m) / real(n)) for n in nat) for m in nat)
        for x in real:
            e: power(-x, y) == -power(x, y) = by((L.rpow_lneg, L.if_P))
        return L.disjI1
    else:
        c: ~any(any(odd(m) and (odd(n) and abs(y) == real(m) / real(n)) for n in nat) for m in nat)
        for x in real:
            e: power(-x, y) == power(x, y) = by((L.rpow_lneg, L.if_not_P))
        return L.disjI2


@theorem(theory="transcendentals")
def real_continuous_at_rpow(x: real, y: real):
    given(h=implies(x == 0, 0 <= y))
    show(real_continuous(lambda t: power(t, y), atreal(x)))
    id: tendsto_real(lambda t: t, x, atreal(x)) = L.reallim_atreal_id
    cy: tendsto_real(lambda t: y, y, atreal(x)) = L.reallim_const
    sg: all(power(-t, y) == -power(t, y) for t in real) | all(power(-t, y) == power(t, y) for t in real) = L.rpow_neg_cases
    if 0 < x:
        xp: 0 < x
        l: tendsto_real(lambda t: power(t, y), power(x, y), atreal(x)) = by(L.reallim_rpow_compose, id, cy, xp)
        fin: real_continuous(lambda t: power(t, y), atreal(x)) = by(L.real_continuous_atreal, l)
    else:
        np: ~(0 < x)
        if x == 0:
            z: x == 0
            y0: 0 <= y = by(h, z)
            if y == 0:
                yz: y == 0
                for t in real:
                    o: power(t, y) == power(t, real(0)) == 1 = by(yz, L.rpow_0)
                for e in real:
                    if 0 < e:
                        he: 0 < e
                        one: 0 < real(1) = L.real_lt_01
                        for t in real:
                            if abs(t - x) < 1:
                                o1: power(t, y) == 1 = o
                                o2: power(x, y) == 1 = o
                                near: abs(power(t, y) - power(x, y)) < e = by(arith, o1, o2, he)
                        tall: all(implies(abs(t - x) < 1, abs(power(t, y) - power(x, y)) < e) for t in real)
                        both: 0 < real(1) and all(implies(abs(t - x) < 1, abs(power(t, y) - power(x, y)) < e) for t in real) = by(L.conjI, one, tall)
                        g: any(0 < d and all(implies(abs(t - x) < d, abs(power(t, y) - power(x, y)) < e) for t in real) for d in real) = by(witness=1)
                eps: all(implies(0 < e, any(0 < d and all(implies(abs(t - x) < d, abs(power(t, y) - power(x, y)) < e) for t in real) for d in real)) for e in real)
                fin: real_continuous(lambda t: power(t, y), atreal(x)) = by(L.real_continuous_atreal1, eps)
            else:
                yn: ~(y == 0)
                yp: 0 < y = by(arith, y0, yn)
                xz: power(x, y) == power(real(0), y) == 0 = by(z, (L.rpow_zero, L.if_not_P))
                for e in real:
                    if 0 < e:
                        he: 0 < e
                        he0: 0 <= e = by(linarith, he)
                        dpos: 0 < power(e, 1 / y) = by(L.rpow_pos_lt, he)
                        u: 1 / y * y == 1 = by(L.real_div_rmul, yn)
                        back: power(power(e, 1 / y), y) == power(e, 1 / y * y) == power(e, real(1)) == e = by(L.rpow_rpow, u, L.rpow_1)
                        for t in real:
                            if abs(t - x) < power(e, 1 / y):
                                t1: abs(t - x) < power(e, 1 / y)
                                t2: abs(t) < power(e, 1 / y) = by(linarith, t1, z)
                                t3: 0 <= abs(t) = L.real_abs_pos
                                m: power(abs(t), y) < power(power(e, 1 / y), y) = by(L.rpow_lt2, t3, t2, yp)
                                m0: 0 <= power(abs(t), y) = by(L.rpow_pos_le, t3)
                                if 0 <= t:
                                    tp: 0 <= t
                                    ab: abs(t) == t = by(arith, tp)
                                    r: power(abs(t), y) == power(t, y) == power(t, y) = by(ab, L.eq_refl)
                                    near: abs(power(t, y) - power(x, y)) < e = by(arith, m, m0, back, r, xz)
                                else:
                                    tn: ~(0 <= t)
                                    ab: abs(t) == -t = by(arith, tn)
                                    r: power(abs(t), y) == power(-t, y) == power(-t, y) = by(ab, L.eq_refl)
                                    if all(power(-t, y) == -power(t, y) for t in real):
                                        c: all(power(-t, y) == -power(t, y) for t in real)
                                        r2: power(-t, y) == -power(t, y) = c
                                        near: abs(power(t, y) - power(x, y)) < e = by(arith, m, m0, back, r, r2, xz)
                                    elif all(power(-t, y) == power(t, y) for t in real):
                                        c: all(power(-t, y) == power(t, y) for t in real)
                                        r2: power(-t, y) == power(t, y) = c
                                        near: abs(power(t, y) - power(x, y)) < e = by(arith, m, m0, back, r, r2, xz)
                        tall: all(implies(abs(t - x) < power(e, 1 / y), abs(power(t, y) - power(x, y)) < e) for t in real)
                        both: 0 < power(e, 1 / y) and all(implies(abs(t - x) < power(e, 1 / y), abs(power(t, y) - power(x, y)) < e) for t in real) = by(L.conjI, dpos, tall)
                        g: any(0 < d and all(implies(abs(t - x) < d, abs(power(t, y) - power(x, y)) < e) for t in real) for d in real) = by(witness=power(e, 1 / y))
                eps: all(implies(0 < e, any(0 < d and all(implies(abs(t - x) < d, abs(power(t, y) - power(x, y)) < e) for t in real) for d in real)) for e in real)
                fin: real_continuous(lambda t: power(t, y), atreal(x)) = by(L.real_continuous_atreal1, eps)
        else:
            nz: ~(x == 0)
            xn: 0 < -x = by(arith, np, nz)
            for e in real:
                if 0 < e:
                    he: 0 < e
                    for t in real:
                        if 0 < abs(t - x):
                            if abs(t - x) < e:
                                t1: abs(t - x) < e
                                near: abs(-t - -x) < e = by(arith, t1)
                    tall: all(implies(0 < abs(t - x), implies(abs(t - x) < e, abs(-t - -x) < e)) for t in real)
                    both: 0 < e and all(implies(0 < abs(t - x), implies(abs(t - x) < e, abs(-t - -x) < e)) for t in real) = by(L.conjI, he, tall)
                    g: any(0 < d and all(implies(0 < abs(t - x), implies(abs(t - x) < d, abs(-t - -x) < e)) for t in real) for d in real) = by(witness=e)
            eps: all(implies(0 < e, any(0 < d and all(implies(0 < abs(t - x), implies(abs(t - x) < d, abs(-t - -x) < e)) for t in real) for d in real)) for e in real)
            idn: tendsto_real(uminus, -x, atreal(x)) = by(L.reallim_atreal, eps)
            l: tendsto_real(lambda t: power(-t, y), power(-x, y), atreal(x)) = by(L.reallim_rpow_compose, idn, cy, xn)
            if all(power(-t, y) == -power(t, y) for t in real):
                c: all(power(-t, y) == -power(t, y) for t in real)
                l2: tendsto_real(lambda t: -power(-t, y), -power(-x, y), atreal(x)) = by(L.reallim_neg_eq, l)
                for t in real:
                    q: power(-t, y) == -power(t, y) = c
                    q2: -power(-t, y) == power(t, y) = by(linarith, q)
                ev: eventually(lambda t: -power(-t, y) == power(t, y), atreal(x)) = L.always_eventually
                l3: tendsto_real(lambda t: power(t, y), -power(-x, y), atreal(x)) = by(L.reallim_transform_eventually, ev, l2)
                qx: -power(-x, y) == power(x, y) = q2
                l4: tendsto_real(lambda t: power(t, y), power(x, y), atreal(x)) = by(qx, l3)
                fin: real_continuous(lambda t: power(t, y), atreal(x)) = by(L.real_continuous_atreal, l4)
            elif all(power(-t, y) == power(t, y) for t in real):
                c: all(power(-t, y) == power(t, y) for t in real)
                ev: eventually(lambda t: power(-t, y) == power(t, y), atreal(x)) = L.always_eventually
                l3: tendsto_real(lambda t: power(t, y), power(-x, y), atreal(x)) = by(L.reallim_transform_eventually, ev, l)
                qx: power(-x, y) == power(x, y) = c
                l4: tendsto_real(lambda t: power(t, y), power(x, y), atreal(x)) = by(qx, l3)
                fin: real_continuous(lambda t: power(t, y), atreal(x)) = by(L.real_continuous_atreal, l4)


@theorem(theory="transcendentals")
def real_continuous_within_rpow(x: real, y: real, s: Set[real]):
    given(h=implies(x == 0, 0 <= y))
    show(real_continuous(lambda t: power(t, y), within(atreal(x), s)))
    c: real_continuous(lambda t: power(t, y), atreal(x)) = by(L.real_continuous_at_rpow, h)
    return by(L.real_continuous_atreal_withinreal, c)


@theorem(theory="transcendentals")
def real_continuous_on_rpow(y: real, s: Set[real]):
    given(h=implies(0 in s, 0 <= y))
    show(real_continuous_on(lambda x: power(x, y), s))
    for x in real:
        if x in s:
            hs: x in s
            if x == 0:
                z: x == 0
                zs: 0 in s = by(z, hs)
                y0: 0 <= y = by(h, zs)
            c: real_continuous(lambda t: power(t, y), within(atreal(x), s)) = by(L.real_continuous_within_rpow, y0)
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="transcendentals")
def real_continuous_at_rpow_right(a: real, x: real):
    given(h=0 < a)
    show(real_continuous(lambda t: power(a, t), atreal(x)))
    id: tendsto_real(lambda t: t, x, atreal(x)) = L.reallim_atreal_id
    ca: tendsto_real(lambda t: a, a, atreal(x)) = L.reallim_const
    l: tendsto_real(lambda t: power(a, t), power(a, x), atreal(x)) = by(L.reallim_rpow_compose, ca, id, h)
    return by(L.real_continuous_atreal, l)


@theorem(theory="transcendentals")
def reallim_rpow(f: Fn[a, real], l: real, n: real, net: "'a net"):
    given(hf=tendsto_real(f, l, net), h=implies(l == 0, 0 <= n))
    show(tendsto_real(lambda x: power(f(x), n), power(l, n), net))
    c: real_continuous(lambda t: power(t, n), atreal(l)) = by(L.real_continuous_at_rpow, h)
    eps: all(implies(0 < e, any(0 < d and all(implies(abs(t - l) < d, abs(power(t, n) - power(l, n)) < e) for t in real) for d in real)) for e in real) = by(L.real_continuous_atreal1, c)
    lim: all(implies(0 < e, eventually(lambda x: abs(f(x) - l) < e, net)) for e in real) = by(L.tendsto_real_def, hf)
    for e in real:
        if 0 < e:
            he: 0 < e
            ex: any(0 < d and all(implies(abs(t - l) < d, abs(power(t, n) - power(l, n)) < e) for t in real) for d in real) = by(eps, he)
            d = choose(ex)
            dpos: 0 < d = L.conjD1
            dall: all(implies(abs(t - l) < d, abs(power(t, n) - power(l, n)) < e) for t in real) = L.conjD2
            ev: eventually(lambda x: abs(f(x) - l) < d, net) = by(lim, dpos)
            for x in a:
                if abs(f(x) - l) < d:
                    near: abs(power(f(x), n) - power(l, n)) < e = dall
            ev2: eventually(lambda x: abs(power(f(x), n) - power(l, n)) < e, net) = L.eventually_mono
    return L.tendsto_real_def


@theorem(theory="transcendentals")
def real_cauchy_hadamard_radius_absconv_derivative(a: Fn[nat, real], b: real, k: Set[nat], x: real):
    given(hl=has_limsup(lambda n: root(n, abs(a(n))), b, within(sequentially, k)), hb=b * abs(x) < 1)
    show(real_summable(k, lambda n: abs(of_nat(n) * a(n) * power(x, n - 1))))
    if finite(k):
        fk: finite(k)
        fin: real_summable(k, lambda n: abs(of_nat(n) * a(n) * power(x, n - 1))) = by(L.real_summable_finite, fk)
    else:
        nk: ~finite(k)
        for n in nat:
            apos: 0 <= abs(a(n)) = L.real_abs_pos
            roots: 0 <= root(n, abs(a(n))) = by(L.root_pos_le, apos)
        b0: 0 <= b = by(L.has_limsup_sequentially_within_lbound_zero, hl, roots, nk)
        # a radius r with |x| < r that is still inside the radius of convergence
        bp: 0 < b + 1 = by(linarith, b0)
        gap: 0 < 1 - b * abs(x) = by(linarith, hb)
        qpos: 0 < (1 - b * abs(x)) / (b + 1) = by(L.real_lt_div, gap, bp)
        bn: ~(b + 1 == 0) = by(arith, bp)
        qe: (1 - b * abs(x)) / (b + 1) * (b + 1) == 1 - b * abs(x) = by(L.real_div_rmul, bn)
        xp: 0 <= abs(x) = L.real_abs_pos
        r1: 0 < abs(x) + (1 - b * abs(x)) / (b + 1) = by(linarith, qpos, xp)
        r2: abs(x) <= abs(x) + (1 - b * abs(x)) / (b + 1) = by(linarith, qpos)
        for q in real:
            if q * (b + 1) == 1 - b * abs(x):
                q1: q * (b + 1) == 1 - b * abs(x)
                q2: q * (b + 1) == b * q + q = ring
                q3: b * (abs(x) + q) == b * abs(x) + b * q = ring
                q4: b * (abs(x) + q) == 1 - q = by(linarith, q1, q2, q3)
        r3: b * (abs(x) + (1 - b * abs(x)) / (b + 1)) == 1 - (1 - b * abs(x)) / (b + 1) = by(q4, qe)
        r4: b * (abs(x) + (1 - b * abs(x)) / (b + 1)) < 1 = by(linarith, r3, qpos)
        r5: (0 < abs(x) + (1 - b * abs(x)) / (b + 1)) & ((abs(x) <= abs(x) + (1 - b * abs(x)) / (b + 1)) & (b * (abs(x) + (1 - b * abs(x)) / (b + 1)) < 1)) = by(taut, r1, r2, r4)
        some_r: any((0 < r) & ((abs(x) <= r) & (b * r < 1)) for r in real) = by(witness=abs(x) + (1 - b * abs(x)) / (b + 1))
        r = choose(some_r)
        rr: (0 < r) & ((abs(x) <= r) & (b * r < 1))
        rpos: 0 < r = by(L.conjD1, rr)
        rrest: (abs(x) <= r) & (b * r < 1) = by(L.conjD2, rr)
        xr: abs(x) <= r = by(L.conjD1, rrest)
        br: b * r < 1 = by(L.conjD2, rrest)
        rnn: 0 <= r = by(linarith, rpos)
        # n * |a n| * r ^ n is summable by the root test, since root n n tends to 1
        ev_root: eventually(lambda n: 0 <= root(n, abs(a(n))), within(sequentially, k)) = by(L.always_eventually, roots)
        for n in nat:
            again: 0 <= r = rnn
        ev_r: eventually(lambda n: 0 <= r, within(sequentially, k)) = by(L.always_eventually, again)
        const: tendsto_real(lambda n: r, r, within(sequentially, k)) = L.reallim_const
        lim: has_limsup(lambda n: root(n, abs(a(n))) * r, b * r, within(sequentially, k)) = by(L.has_limsup_mul_reallim_right, hl, const, ev_root, ev_r)
        refl0: tendsto_real(lambda n: root(n, of_nat(n)), 1, sequentially) = L.reallim_root_refl
        refl: tendsto_real(lambda n: root(n, of_nat(n)), 1, within(sequentially, k)) = by(L.reallim_sequentially_within, refl0)
        for n in nat:
            npa: abs(real(n)) == real(n) = L.real_abs_nat
            npb: 0 <= abs(real(n)) = L.real_abs_pos
            np: 0 <= real(n) = by(linarith, npa, npb)
            rn: 0 <= root(n, real(n)) = by(L.root_pos_le, np)
        ev_n: eventually(lambda n: 0 <= root(n, of_nat(n)), within(sequentially, k)) = by(L.always_eventually, rn)
        for n in nat:
            ra: 0 <= root(n, abs(a(n))) = roots
            rar: 0 <= root(n, abs(a(n))) * r = by(L.real_le_mul, ra, rnn)
        ev_ar: eventually(lambda n: 0 <= root(n, abs(a(n))) * r, within(sequentially, k)) = by(L.always_eventually, rar)
        lim2: has_limsup(lambda n: root(n, of_nat(n)) * (root(n, abs(a(n))) * r), 1 * (b * r), within(sequentially, k)) = by(L.has_limsup_mul_reallim_left, refl, lim, ev_n, ev_ar)
        for n in nat:
            if n in k:
                if 1 <= n:
                    npos: 0 < n = linarith
                    n0: ~(n == 0) = by(auto, L.less_lesseq, npos)
                    rootr: root(n, power(r, n)) == r = by(L.real_root_pow2, n0, rnn)
                    m1: root(n, abs(a(n)) * power(r, n)) == root(n, abs(a(n))) * root(n, power(r, n)) == root(n, abs(a(n))) * r = by(L.real_root_mul, rootr)
                    m2: root(n, of_nat(n)) * (root(n, abs(a(n))) * r) == root(n, of_nat(n)) * root(n, abs(a(n)) * power(r, n)) == root(n, of_nat(n) * (abs(a(n)) * power(r, n))) = by(m1, L.real_root_mul)
        late: any(all(implies(n in k, implies(N <= n, root(n, of_nat(n)) * (root(n, abs(a(n))) * r) == root(n, of_nat(n) * (abs(a(n)) * power(r, n))))) for n in nat) for N in nat) = by(witness=1)
        late2: finite(k) | any(all(implies(n in k, implies(N <= n, root(n, of_nat(n)) * (root(n, abs(a(n))) * r) == root(n, of_nat(n) * (abs(a(n)) * power(r, n))))) for n in nat) for N in nat) = by(L.disjI2, late)
        same: eventually(lambda n: root(n, of_nat(n)) * (root(n, abs(a(n))) * r) == root(n, of_nat(n) * (abs(a(n)) * power(r, n))), within(sequentially, k)) = by(L.eventually_sequentially_within, late2)
        lim3: has_limsup(lambda n: root(n, of_nat(n) * (abs(a(n)) * power(r, n))), 1 * (b * r), within(sequentially, k)) = by(L.has_limsup_transform, same, lim2)
        for n in nat:
            p0a: abs(real(n)) == real(n) = L.real_abs_nat
            p0b: 0 <= abs(real(n)) = L.real_abs_pos
            p0: 0 <= real(n) = by(linarith, p0a, p0b)
            p1: 0 <= abs(a(n)) = L.real_abs_pos
            p2: 0 <= power(r, n) = by(L.real_pow_le, rnn)
            p3: 0 <= abs(a(n)) * power(r, n) = by(L.real_le_mul, p1, p2)
            p4: 0 <= of_nat(n) * (abs(a(n)) * power(r, n)) = by(L.real_le_mul, p0, p3)
        for n in nat:
            if n in k:
                p5: 0 <= of_nat(n) * (abs(a(n)) * power(r, n)) = p4
        br1: 1 * (b * r) < 1 = by(linarith, br)
        sm: real_summable(k, lambda n: of_nat(n) * (abs(a(n)) * power(r, n))) = by(L.real_series_root_test, p5, br1, lim3)
        sm2: real_summable(k, lambda n: real_inverse(r) * (of_nat(n) * (abs(a(n)) * power(r, n)))) = by(L.real_summable_lmul, sm)
        # and it dominates the derived series up to the factor 1 / r
        ipos: 0 < real_inverse(r) = by(L.real_lt_inv, rpos)
        inn: 0 <= real_inverse(r) = by(linarith, ipos)
        rn0: ~(r == 0) = by(arith, rpos)
        inv: real_inverse(r) * r == 1 = by(L.real_mul_linv, rn0)
        for i in nat:
            if greater_eq(i, 0):
                if i in k:
                    if i == 0:
                        i0: i == 0
                        z: real(i) == real(nat(0)) == 0 = by(i0, L.real_zero_def)
                        w: of_nat(i) * a(i) * power(x, i - 1) == 0 * a(i) * power(x, i - 1) == 0 = by(z, (L.real_mul_lzero, L.real_mul_lzero))
                        w2: abs(abs(of_nat(i) * a(i) * power(x, i - 1))) == 0 = by(arith, w)
                        w3: 0 <= of_nat(i) * (abs(a(i)) * power(r, i)) = p4
                        w4: 0 <= real_inverse(r) * (of_nat(i) * (abs(a(i)) * power(r, i))) = by(L.real_le_mul, inn, w3)
                        dom: abs(abs(of_nat(i) * a(i) * power(x, i - 1))) <= real_inverse(r) * (of_nat(i) * (abs(a(i)) * power(r, i))) = by(linarith, w2, w4)
                    else:
                        i0: ~(i == 0)
                        u0a: abs(real(i)) == real(i) = L.real_abs_nat
                        u0b: 0 <= abs(real(i)) = L.real_abs_pos
                        u0: 0 <= real(i) = by(linarith, u0a, u0b)
                        u1: 0 <= abs(a(i)) = L.real_abs_pos
                        u2: 0 <= abs(x) = L.real_abs_pos
                        u3: power(abs(x), i - 1) <= power(r, i - 1) = by(L.real_pow_le2, u2, xr)
                        u4: 0 <= real(i) * abs(a(i)) = by(L.real_le_mul, u0, u1)
                        u5: real(i) * abs(a(i)) * power(abs(x), i - 1) <= real(i) * abs(a(i)) * power(r, i - 1) = by(L.real_le_lmul, u4, u3)
                        ua: abs(real(i)) == real(i) = L.real_abs_nat
                        u6: abs(of_nat(i) * a(i) * power(x, i - 1)) == abs(of_nat(i) * a(i)) * abs(power(x, i - 1)) == abs(real(i)) * abs(a(i)) * abs(power(x, i - 1)) == real(i) * abs(a(i)) * power(abs(x), i - 1) = by(L.real_abs_mul, L.real_abs_mul, (ua, L.real_abs_pow))
                        i1: 1 <= i = by(L.le_1_2, i0)
                        ps: power(r, i - 1) == power(r, i) / power(r, 1) == power(r, i) / r = by(L.real_pow_sub, ring)
                        dm: power(r, i) / r * r == power(r, i) = by(L.real_div_rmul, rn0)
                        rs: power(r, i) == power(r, i) / r * r == power(r, i - 1) * r == r * power(r, i - 1) = by(dm, ps, ring)
                        u7: real_inverse(r) * (of_nat(i) * (abs(a(i)) * power(r, i))) == real_inverse(r) * (of_nat(i) * (abs(a(i)) * (r * power(r, i - 1)))) == real_inverse(r) * r * (of_nat(i) * abs(a(i)) * power(r, i - 1)) == 1 * (of_nat(i) * abs(a(i)) * power(r, i - 1)) = by(rs, ring, inv)
                        u8: abs(abs(of_nat(i) * a(i) * power(x, i - 1))) == abs(of_nat(i) * a(i) * power(x, i - 1)) = L.real_abs_abs
                        dom: abs(abs(of_nat(i) * a(i) * power(x, i - 1))) <= real_inverse(r) * (of_nat(i) * (abs(a(i)) * power(r, i))) = by(linarith, u5, u6, u7, u8)
        dominated: any(all(implies(greater_eq(i, N), implies(i in k, abs(abs(of_nat(i) * a(i) * power(x, i - 1))) <= real_inverse(r) * (of_nat(i) * (abs(a(i)) * power(r, i))))) for i in nat) for N in nat) = by(witness=0)
        fin: real_summable(k, lambda n: abs(of_nat(n) * a(n) * power(x, n - 1))) = by(L.real_summable_comparison, sm2, dominated)


@theorem(theory="transcendentals")
def log_ge_zero(x: real):
    given(h=0 < x)
    show((log(x) >= 0) == (x >= 1))
    one: 0 < real(1) = linarith
    l: log(1) == 0 = L.log_1
    m: (log(1) <= log(x)) == (1 <= x) = L.log_mono_le
    chain: (0 <= log(x)) == (log(1) <= log(x)) == (1 <= x) = by(l, m)


@theorem(theory="transcendentals")
def log_gt_zero(x: real):
    given(h=0 < x)
    show((log(x) > 0) == (x > 1))
    one: 0 < real(1) = linarith
    l: log(1) == 0 = L.log_1
    m: (log(1) < log(x)) == (1 < x) = L.log_mono_lt
    chain: (0 < log(x)) == (log(1) < log(x)) == (1 < x) = by(l, m)


@theorem(theory="transcendentals")
def acs_asn_sqrt_neg(x: real):
    given(h1=-1 <= x, h2=x <= 0)
    show(acs(x) == pi - asn(sqrt(1 - power(x, 2))))
    g: x <= 1 = by(linarith, h2)
    a: 0 <= -x = by(linarith, h2)
    b: -x <= 1 = by(linarith, h1)
    e: acs(-x) == asn(sqrt(1 - power(-x, 2))) = by(L.acs_asn_sqrt_pos, a, b)
    q: power(-x, 2) == power(x, 2) = ring
    f: acs(-x) == asn(sqrt(1 - power(-x, 2))) == asn(sqrt(1 - power(x, 2))) = by(e, q)
    n: acs(-x) == pi - acs(x) = by(L.acs_neg, h1, g)
    return by(linarith, f, n)


@theorem(theory="transcendentals")
def real_log_convex_on(f: Fn[real, real], s: Set[real]):
    given(hs=is_realinterval(s), pos=all(0 < f(x) for x in s))
    show(real_log_convex_on(f, s) == real_convex_on(comp_fun(log, f), s))
    ivd: all(all(all(implies(p in s, implies(q in s, implies(p <= r, implies(r <= q, r in s)))) for r in real) for q in real) for p in real) = by(L.is_realinterval_def, hs)
    ld: real_log_convex_on(f, s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = L.real_log_convex_on_def
    cd: real_convex_on(comp_fun(log, f), s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)))))) for v in real) for u in real) for y in real) for x in real) = L.real_convex_on_def
    # at one choice of x, y, u, v the two inequalities are the same, by taking the logarithm
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xs: x in s
                                        ys: y in s
                                        u0: 0 <= u
                                        v0: 0 <= v
                                        uv: u + v == 1
                                        veq: v == 1 - u = by(linarith, uv)
                                        ueq: u == 1 - v = by(linarith, uv)
                                        if x <= y:
                                            d: 0 <= y - x = linarith
                                            d1: 0 <= u * (y - x) = by(L.real_le_mul, u0, d)
                                            d2: 0 <= v * (y - x) = by(L.real_le_mul, v0, d)
                                            r1: u * x + v * y == (1 - v) * x + v * y == x + v * (y - x) = by(ueq, ring)
                                            r2: u * x + v * y == u * x + (1 - u) * y == y - u * (y - x) = by(veq, ring)
                                            lo: x <= u * x + v * y = by(linarith, r1, d2)
                                            hi: u * x + v * y <= y = by(linarith, r2, d1)
                                            zs: u * x + v * y in s = by(ivd, xs, ys, lo, hi)
                                        else:
                                            d: 0 <= x - y = linarith
                                            d1: 0 <= u * (x - y) = by(L.real_le_mul, u0, d)
                                            d2: 0 <= v * (x - y) = by(L.real_le_mul, v0, d)
                                            r1: u * x + v * y == (1 - v) * x + v * y == x - v * (x - y) = by(ueq, ring)
                                            r2: u * x + v * y == u * x + (1 - u) * y == y + u * (x - y) = by(veq, ring)
                                            lo: y <= u * x + v * y = by(linarith, r2, d1)
                                            hi: u * x + v * y <= x = by(linarith, r1, d2)
                                            zs: u * x + v * y in s = by(ivd, ys, xs, lo, hi)
                                        fz: 0 < f(u * x + v * y) = pos
                                        fx: 0 < f(x) = pos
                                        fy: 0 < f(y) = pos
                                        pex: 0 < power(f(x), u) = by(L.rpow_pos_lt, fx)
                                        eex: exp(log(power(f(x), u))) == power(f(x), u) = by(L.exp_log, pex)
                                        lex: log(power(f(x), u)) == u * log(f(x)) = by(L.log_rpow, fx)
                                        ex: power(f(x), u) == exp(log(power(f(x), u))) == exp(u * log(f(x))) = by(eex, lex)
                                        pey: 0 < power(f(y), v) = by(L.rpow_pos_lt, fy)
                                        eey: exp(log(power(f(y), v))) == power(f(y), v) = by(L.exp_log, pey)
                                        ley: log(power(f(y), v)) == v * log(f(y)) = by(L.log_rpow, fy)
                                        ey: power(f(y), v) == exp(log(power(f(y), v))) == exp(v * log(f(y))) = by(eey, ley)
                                        prod: power(f(x), u) * power(f(y), v) == exp(u * log(f(x))) * power(f(y), v) == exp(u * log(f(x))) * exp(v * log(f(y))) == exp(u * log(f(x)) + v * log(f(y))) = by(ex, ey, L.real_exp_add)
                                        ez: exp(log(f(u * x + v * y))) == f(u * x + v * y) = by(L.exp_log, fz)
                                        same: (f(u * x + v * y) <= power(f(x), u) * power(f(y), v)) == (exp(log(f(u * x + v * y))) <= power(f(x), u) * power(f(y), v)) == (exp(log(f(u * x + v * y))) <= exp(u * log(f(x)) + v * log(f(y)))) == (log(f(u * x + v * y)) <= u * log(f(x)) + v * log(f(y))) = by(ez, prod, L.real_exp_mono_le)
                                        cz: comp_fun(log, f)(u * x + v * y) == log(f(u * x + v * y)) = L.comp_fun_eval
                                        cx: comp_fun(log, f)(x) == log(f(x)) = L.comp_fun_eval
                                        cy: comp_fun(log, f)(y) == log(f(y)) = L.comp_fun_eval
                                        co: (comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)) == (log(f(u * x + v * y)) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)) == (log(f(u * x + v * y)) <= u * log(f(x)) + v * comp_fun(log, f)(y)) == (log(f(u * x + v * y)) <= u * log(f(x)) + v * log(f(y))) = by(cz, cx, cy)
                                        z0: 0 <= f(u * x + v * y) = by(linarith, fz)
                                        if 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v):
                                            a3: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)
                                            a4: f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(L.conjD2, a3)
                                            a5: log(f(u * x + v * y)) <= u * log(f(x)) + v * log(f(y)) = by(same, a4)
                                            a6: comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y) = by(co, a5)
                                        if comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y):
                                            b3: comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)
                                            b4: log(f(u * x + v * y)) <= u * log(f(x)) + v * log(f(y)) = by(co, b3)
                                            b5: f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(same, b4)
                                            b6: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(L.conjI, z0, b5)
                                        point: (0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)) == (comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)) = by(L.iffI, a6, b6)
    points: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, (0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)) == (comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y))))))) for v in real) for u in real) for y in real) for x in real) = auto
    if real_log_convex_on(f, s):
        p0: real_log_convex_on(f, s)
        p1: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(ld, p0)
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            pxs: x in s
                            if y in s:
                                pys: y in s
                                if 0 <= u:
                                    pu0: 0 <= u
                                    if 0 <= v:
                                        pv0: 0 <= v
                                        if u + v == 1:
                                            puv: u + v == 1
                                            p2: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(p1, pxs, pys, pu0, pv0, puv)
                                            p3: (0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)) == (comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)) = by(points, pxs, pys, pu0, pv0, puv)
                                            p4: comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y) = by(p3, p2)
        p5: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)))))) for v in real) for u in real) for y in real) for x in real) = auto
        p6: real_convex_on(comp_fun(log, f), s) = by(cd, p5)
    if real_convex_on(comp_fun(log, f), s):
        q0: real_convex_on(comp_fun(log, f), s)
        q1: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)))))) for v in real) for u in real) for y in real) for x in real) = by(cd, q0)
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            qxs: x in s
                            if y in s:
                                qys: y in s
                                if 0 <= u:
                                    qu0: 0 <= u
                                    if 0 <= v:
                                        qv0: 0 <= v
                                        if u + v == 1:
                                            quv: u + v == 1
                                            q2: comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y) = by(q1, qxs, qys, qu0, qv0, quv)
                                            q3: (0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)) == (comp_fun(log, f)(u * x + v * y) <= u * comp_fun(log, f)(x) + v * comp_fun(log, f)(y)) = by(points, qxs, qys, qu0, qv0, quv)
                                            q4: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(q3, q2)
        q5: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = auto
        q6: real_log_convex_on(f, s) = by(ld, q5)
    return by(L.iffI, p6, q6)


# Three statements with a real exponent, stored after ``rpow_sqrt``: the real power is
# defined later than the places where they stood.


@theorem(theory="transcendentals")
def pow_2_sqrt_abs_alt(x: real):
    show(power(power(x, 2), real(1) / 2) == abs(x))
    p: 0 <= power(x, 2) = L.real_le_pow_2
    s: sqrt(power(x, 2)) == power(power(x, 2), real(1) / 2) = L.rpow_sqrt
    return_: power(power(x, 2), real(1) / 2) == sqrt(power(x, 2)) == abs(x) = by(s, L.pow_2_sqrt_abs)


@theorem(theory="transcendentals")
def atn_sqrt_3():
    show(atn(power(real(3), real(1) / 2)) == pi / 3)
    pp: 0 < pi = L.pi_pos
    three: 0 <= real(3) = linarith
    s: sqrt(3) == power(real(3), real(1) / 2) = L.rpow_sqrt
    t: tan(pi / 3) == sqrt(3) = L.tan_pi3
    lo: -(pi / 2) < pi / 3 = by(linarith, pp)
    hi: pi / 3 < pi / 2 = by(linarith, pp)
    return_: atn(power(real(3), real(1) / 2)) == atn(sqrt(3)) == atn(tan(pi / 3)) == pi / 3 = by(s, t, L.tan_atn)


@theorem(theory="transcendentals")
def atn_inv_sqrt_3():
    show(atn(real(1) / 3 * power(real(3), real(1) / 2)) == pi / 6)
    pp: 0 < pi = L.pi_pos
    three: 0 <= real(3) = linarith
    three_pos: 0 < real(3) = linarith
    s: sqrt(3) == power(real(3), real(1) / 2) = L.rpow_sqrt
    q2: power(sqrt(3), 2) == 3 = L.sqrt_pow_2
    qq: sqrt(3) * sqrt(3) == 3 = by(L.real_pow_2, q2)
    root: 0 < sqrt(3) = L.sqrt_pos_lt
    half: 0 < sqrt(3) / 2 = by(linarith, root)
    nb: ~(sqrt(3) / 2 == 0) = by(auto, half)
    nd: ~(real(3) == 0) = by(auto, three_pos)
    c1: sqrt(3) / 2 * sqrt(3) == sqrt(3) * sqrt(3) / 2 = arith
    cross: real(1) / 2 * 3 == sqrt(3) / 2 * sqrt(3) = by(linarith, c1, qq)
    dv: real(1) / 2 / (sqrt(3) / 2) == sqrt(3) / 3 = L.real_divide_eq(nb, nd, cross)
    e6: pi / 6 == 1 / 6 * pi = by(arith, pp)
    sn: sin(pi / 6) == sin(1 / 6 * pi) == real(1) / 2 = by(e6, L.real_sin_pi6)
    cs: cos(pi / 6) == cos(1 / 6 * pi) == sqrt(3) / 2 = by(e6, L.real_cos_pi6)
    r3: sqrt(3) / 3 == real(1) / 3 * sqrt(3) = arith
    t: tan(pi / 6) == sin(pi / 6) / cos(pi / 6) == real(1) / 2 / (sqrt(3) / 2) == sqrt(3) / 3 == real(1) / 3 * sqrt(3) == real(1) / 3 * power(real(3), real(1) / 2) = by(L.tan_def, (sn, cs), dv, r3, s)
    lo: -(pi / 2) < pi / 6 = by(linarith, pp)
    hi: pi / 6 < pi / 2 = by(linarith, pp)
    return_: atn(real(1) / 3 * power(real(3), real(1) / 2)) == atn(tan(pi / 6)) == pi / 6 = by(t, L.tan_atn)


# What the HOL Light map reads exp, sin, cos and pi as rests on these: the facts used as
# their obligations (derivative and value at 0; least positive zero of sin) leave no choice.

@theorem(theory="transcendentals")
def exp_unique_derivative(f: Fn[real, real], x: real):
    given(h=all(has_real_derivative(f, f(t), atreal(t)) for t in real), h0=f(0) == 1)
    show(f(x) == exp(x))
    for t in real:
        i: has_real_derivative(lambda t: t, 1, atreal(t)) = L.has_real_derivative_id
        m0: has_real_derivative(lambda t: -t, -1, atreal(t)) = by(L.has_real_derivative_neg, i)
        m: has_real_derivative(uminus, -1, atreal(t)) = by(m0)
        e2: has_real_derivative(exp, exp(-t), atreal(-t)) = L.has_real_derivative_exp
        c2: has_real_derivative(lambda t: exp(-t), exp(-t) * -1, atreal(t)) = by(L.real_diff_chain_atreal, m, e2)
        ft: has_real_derivative(f, f(t), atreal(t)) = by(h)
        p: has_real_derivative(lambda t: f(t) * exp(-t), f(t) * (exp(-t) * -1) + f(t) * exp(-t), atreal(t)) = by(L.has_real_derivative_mul_atreal, ft, c2)
        z: f(t) * (exp(-t) * -1) + f(t) * exp(-t) == 0 = by(ring)
        assert has_real_derivative(lambda t: f(t) * exp(-t), 0, atreal(t)), by(z, p)
    ex: any(all(f(t) * exp(-t) == c for t in real) for c in real) = L.real_derivative_zero_const
    c0 = choose(ex)
    hc: all(f(t) * exp(-t) == c0 for t in real)
    q1: f(x) * exp(-x) == c0 = by(hc)
    q2: f(0) * exp(-0) == c0 = by(hc)
    n0: -real(0) == 0 = by(linarith)
    e00: exp(-0) == exp(0) == 1 = by(n0, L.real_exp_0)
    q3: c0 == f(0) * exp(-0) == 1 * exp(-0) == 1 * 1 == 1 = by(q2, h0, e00, L.real_mul_lid)
    a: exp(x + -x) == exp(x) * exp(-x) = L.real_exp_add
    b: x + -x == 0 = by(linarith)
    xx: exp(x) * exp(-x) == exp(x + -x) == exp(0) == 1 = by(a, b, L.real_exp_0)
    assert f(x) == f(x) * 1 == f(x) * (exp(x) * exp(-x)) == exp(x) * (f(x) * exp(-x)) == exp(x) * c0 == exp(x) * 1 == exp(x), by(L.real_mul_rid, xx, L.real_mul_swap3, q1, q3, L.real_mul_rid)


@theorem(theory="transcendentals")
def pi_unique(p: real):
    given(hp=0 < p, hs=sin(p) == 0, hm=all(implies(0 < x, implies(x < p, ~(sin(x) == 0))) for x in real))
    show(p == pi)
    w: 0 < pi and (sin(pi) == 0 and all(implies(0 < z, implies(z < pi, ~(sin(z) == 0))) for z in real)) = L.pi_works
    w1: 0 < pi = L.conjD1
    w0: sin(pi) == 0 and all(implies(0 < z, implies(z < pi, ~(sin(z) == 0))) for z in real) = L.conjD2
    w2: sin(pi) == 0 = L.conjD1
    w3: all(implies(0 < z, implies(z < pi, ~(sin(z) == 0))) for z in real) = L.conjD2
    if pi < p:
        n1: ~(sin(pi) == 0) = by(hm, w1)
        assert False, by(auto, n1, w2)
    if p < pi:
        n2: ~(sin(p) == 0) = by(w3, hp)
        assert False, by(auto, n2, hs)
    a: ~(pi < p) = auto
    b: ~(p < pi) = auto
    assert p == pi, by(linarith, a, b)


@theorem(theory="transcendentals")
def sin_cos_unique_derivative(s: Fn[real, real], c: Fn[real, real], x: real):
    given(hs=all(has_real_derivative(s, c(t), atreal(t)) for t in real),
          hc=all(has_real_derivative(c, -s(t), atreal(t)) for t in real),
          s0=s(0) == 0, c0=c(0) == 1)
    show((s(x) == sin(x)) & (c(x) == cos(x)))
    for t in real:
        ds: has_real_derivative(s, c(t), atreal(t)) = by(hs)
        dc: has_real_derivative(c, -s(t), atreal(t)) = by(hc)
        dsin: has_real_derivative(sin, cos(t), atreal(t)) = L.has_real_derivative_sin
        dcos: has_real_derivative(cos, -sin(t), atreal(t)) = L.has_real_derivative_cos
        u: has_real_derivative(lambda t: s(t) - sin(t), c(t) - cos(t), atreal(t)) = by(L.has_real_derivative_sub, ds, dsin)
        v: has_real_derivative(lambda t: c(t) - cos(t), -s(t) - -sin(t), atreal(t)) = by(L.has_real_derivative_sub, dc, dcos)
        uu: has_real_derivative(lambda t: (s(t) - sin(t)) * (s(t) - sin(t)), (s(t) - sin(t)) * (c(t) - cos(t)) + (c(t) - cos(t)) * (s(t) - sin(t)), atreal(t)) = by(L.has_real_derivative_mul_atreal, u, u)
        vv: has_real_derivative(lambda t: (c(t) - cos(t)) * (c(t) - cos(t)), (c(t) - cos(t)) * (-s(t) - -sin(t)) + (-s(t) - -sin(t)) * (c(t) - cos(t)), atreal(t)) = by(L.has_real_derivative_mul_atreal, v, v)
        w: has_real_derivative(lambda t: (s(t) - sin(t)) * (s(t) - sin(t)) + (c(t) - cos(t)) * (c(t) - cos(t)), (s(t) - sin(t)) * (c(t) - cos(t)) + (c(t) - cos(t)) * (s(t) - sin(t)) + ((c(t) - cos(t)) * (-s(t) - -sin(t)) + (-s(t) - -sin(t)) * (c(t) - cos(t))), atreal(t)) = by(L.has_real_derivative_add, uu, vv)
        z: (s(t) - sin(t)) * (c(t) - cos(t)) + (c(t) - cos(t)) * (s(t) - sin(t)) + ((c(t) - cos(t)) * (-s(t) - -sin(t)) + (-s(t) - -sin(t)) * (c(t) - cos(t))) == 0 = by(ring)
        assert has_real_derivative(lambda t: (s(t) - sin(t)) * (s(t) - sin(t)) + (c(t) - cos(t)) * (c(t) - cos(t)), 0, atreal(t)), by(z, w)
    ex: any(all((s(t) - sin(t)) * (s(t) - sin(t)) + (c(t) - cos(t)) * (c(t) - cos(t)) == k for t in real) for k in real) = L.real_derivative_zero_const
    k0 = choose(ex)
    hk: all((s(t) - sin(t)) * (s(t) - sin(t)) + (c(t) - cos(t)) * (c(t) - cos(t)) == k0 for t in real)
    q1: (s(x) - sin(x)) * (s(x) - sin(x)) + (c(x) - cos(x)) * (c(x) - cos(x)) == k0 = by(hk)
    q2: (s(0) - sin(0)) * (s(0) - sin(0)) + (c(0) - cos(0)) * (c(0) - cos(0)) == k0 = by(hk)
    sn0: sin(0) == 0 = L.real_sin_0
    cs0: cos(0) == 1 = L.real_cos_0
    d1: s(0) - sin(0) == 0 = by(linarith, s0, sn0)
    d2: c(0) - cos(0) == 0 = by(linarith, c0, cs0)
    q3: (s(0) - sin(0)) * (s(0) - sin(0)) + (c(0) - cos(0)) * (c(0) - cos(0)) == real(0) * 0 + (c(0) - cos(0)) * (c(0) - cos(0)) == real(0) * 0 + real(0) * 0 = by(d1, d2)
    q4: real(0) * 0 + real(0) * 0 == 0 = by(ring)
    k: k0 == (s(0) - sin(0)) * (s(0) - sin(0)) + (c(0) - cos(0)) * (c(0) - cos(0)) == real(0) * 0 + real(0) * 0 == 0 = by(q2, q3, q4)
    sq: power(s(x) - sin(x), nat(2)) + power(c(x) - cos(x), nat(2)) == 0 = by(arith, q1, k)
    both: (s(x) - sin(x) == 0) & (c(x) - cos(x) == 0) = by(L.real_sos_eq_0, sq)
    b1: s(x) - sin(x) == 0 = L.conjD1
    b2: c(x) - cos(x) == 0 = by(L.conjD2, both)
    r1: s(x) == sin(x) = by(linarith, b1)
    r2: c(x) == cos(x) = by(linarith, b2)
    assert (s(x) == sin(x)) & (c(x) == cos(x)), by(auto, r1, r2)


# The derivative, differentiability and continuity rules that the integral checker applies.


NEW += [
    ("has_real_derivative_tan", {
        "name": "has_real_derivative_cot", "ty": "thm", "vars": {"x": "real"},
        "prop": "¬(sin x = 0) ⟶ has_real_derivative cot (-(csc x ^ (2::nat))) (atreal x)"}),
    ("has_real_derivative_cot", {
        "name": "has_real_derivative_sec", "ty": "thm", "vars": {"x": "real"},
        "prop": "¬(cos x = 0) ⟶ has_real_derivative sec (tan x * sec x) (atreal x)"}),
    ("has_real_derivative_sec", {
        "name": "has_real_derivative_csc", "ty": "thm", "vars": {"x": "real"},
        "prop": "¬(sin x = 0) ⟶ has_real_derivative csc (-(cot x) * csc x) (atreal x)"}),
]


@theorem(theory="transcendentals")
def has_real_derivative_cot(x: real):
    given(hc=~(sin(x) == 0))
    show(has_real_derivative(cot, -power(csc(x), 2), atreal(x)))
    for x1 in real:
        assert cos(x1) / sin(x1) == cot(x1), by(L.cot_def)
    one: 0 < real(1) = L.real_lt_01
    same: all(implies(abs(x1 - x) < 1, cos(x1) / sin(x1) == cot(x1)) for x1 in real) = auto
    ds: has_real_derivative(sin, cos(x), atreal(x)) = L.has_real_derivative_sin
    dc: has_real_derivative(cos, -sin(x), atreal(x)) = L.has_real_derivative_cos
    d: has_real_derivative(lambda x2: cos(x2) / sin(x2), (-sin(x) * sin(x) - cos(x) * cos(x)) / power(sin(x), 2), atreal(x)) = L.has_real_derivative_div_atreal(dc, ds, hc)
    circle: power(sin(x), 2) + power(cos(x), 2) == 1 = L.sin_circle
    num: -sin(x) * sin(x) - cos(x) * cos(x) == -1 = by(auto, circle)
    d2: has_real_derivative(lambda x2: cos(x2) / sin(x2), -1 / power(sin(x), 2), atreal(x)) = by(num, d)
    s1: csc(x) * sin(x) == 1 / sin(x) * sin(x) == 1 = by(L.csc_def, (L.real_div_rmul, hc))
    prod: -power(csc(x), 2) * power(sin(x), 2) == -1 = by(auto, s1)
    pos: 0 < power(sin(x), 2) = by(auto, hc)
    q: -power(csc(x), 2) == -1 / power(sin(x), 2) = by(L.real_eq_rdiv_eq, pos, prod)
    d3: has_real_derivative(lambda x2: cos(x2) / sin(x2), -power(csc(x), 2), atreal(x)) = by(q, d2)
    return by(L.has_real_derivative_transform_atreal, one, same, d3)


@theorem(theory="transcendentals")
def has_real_derivative_sec(x: real):
    given(hc=~(cos(x) == 0))
    show(has_real_derivative(sec, tan(x) * sec(x), atreal(x)))
    for x1 in real:
        assert 1 / cos(x1) == sec(x1), by(L.sec_def)
    one: 0 < real(1) = L.real_lt_01
    same: all(implies(abs(x1 - x) < 1, 1 / cos(x1) == sec(x1)) for x1 in real) = auto
    k: has_real_derivative(lambda x2: real(1), 0, atreal(x)) = L.has_real_derivative_const
    dc: has_real_derivative(cos, -sin(x), atreal(x)) = L.has_real_derivative_cos
    d: has_real_derivative(lambda x2: 1 / cos(x2), (0 * cos(x) - 1 * -sin(x)) / power(cos(x), 2), atreal(x)) = L.has_real_derivative_div_atreal(k, dc, hc)
    num: 0 * cos(x) - 1 * -sin(x) == sin(x) = ring
    d2: has_real_derivative(lambda x2: 1 / cos(x2), sin(x) / power(cos(x), 2), atreal(x)) = by(num, d)
    s1: sec(x) * cos(x) == 1 / cos(x) * cos(x) == 1 = by(L.sec_def, (L.real_div_rmul, hc))
    t1: tan(x) * cos(x) == sin(x) / cos(x) * cos(x) == sin(x) = by(L.tan_def, (L.real_div_rmul, hc))
    prod: tan(x) * sec(x) * power(cos(x), 2) == (tan(x) * cos(x)) * (sec(x) * cos(x)) == sin(x) * 1 == sin(x) = by(ring, (t1, s1), ring)
    pos: 0 < power(cos(x), 2) = by(auto, hc)
    q: tan(x) * sec(x) == sin(x) / power(cos(x), 2) = by(L.real_eq_rdiv_eq, pos, prod)
    d3: has_real_derivative(lambda x2: 1 / cos(x2), tan(x) * sec(x), atreal(x)) = by(q, d2)
    return by(L.has_real_derivative_transform_atreal, one, same, d3)


@theorem(theory="transcendentals")
def has_real_derivative_csc(x: real):
    given(hc=~(sin(x) == 0))
    show(has_real_derivative(csc, -cot(x) * csc(x), atreal(x)))
    for x1 in real:
        assert 1 / sin(x1) == csc(x1), by(L.csc_def)
    one: 0 < real(1) = L.real_lt_01
    same: all(implies(abs(x1 - x) < 1, 1 / sin(x1) == csc(x1)) for x1 in real) = auto
    k: has_real_derivative(lambda x2: real(1), 0, atreal(x)) = L.has_real_derivative_const
    ds: has_real_derivative(sin, cos(x), atreal(x)) = L.has_real_derivative_sin
    d: has_real_derivative(lambda x2: 1 / sin(x2), (0 * sin(x) - 1 * cos(x)) / power(sin(x), 2), atreal(x)) = L.has_real_derivative_div_atreal(k, ds, hc)
    num: 0 * sin(x) - 1 * cos(x) == -cos(x) = ring
    d2: has_real_derivative(lambda x2: 1 / sin(x2), -cos(x) / power(sin(x), 2), atreal(x)) = by(num, d)
    s1: csc(x) * sin(x) == 1 / sin(x) * sin(x) == 1 = by(L.csc_def, (L.real_div_rmul, hc))
    t1: cot(x) * sin(x) == cos(x) / sin(x) * sin(x) == cos(x) = by(L.cot_def, (L.real_div_rmul, hc))
    prod: -cot(x) * csc(x) * power(sin(x), 2) == -((cot(x) * sin(x)) * (csc(x) * sin(x))) == -(cos(x) * 1) == -cos(x) = by(ring, (t1, s1), ring)
    pos: 0 < power(sin(x), 2) = by(auto, hc)
    q: -cot(x) * csc(x) == -cos(x) / power(sin(x), 2) = by(L.real_eq_rdiv_eq, pos, prod)
    d3: has_real_derivative(lambda x2: 1 / sin(x2), -cot(x) * csc(x), atreal(x)) = by(q, d2)
    return by(L.has_real_derivative_transform_atreal, one, same, d3)


@theorem(theory="transcendentals")
def real_derivative_exp(x: real):
    show(real_derivative(exp, x) == exp(x))
    d: has_real_derivative(exp, exp(x), atreal(x)) = L.has_real_derivative_exp
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_sin(x: real):
    show(real_derivative(sin, x) == cos(x))
    d: has_real_derivative(sin, cos(x), atreal(x)) = L.has_real_derivative_sin
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_tan(x: real):
    given(h=~(cos(x) == 0))
    show(real_derivative(tan, x) == power(sec(x), 2))
    d: has_real_derivative(tan, power(sec(x), 2), atreal(x)) = L.has_real_derivative_tan(h)
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_cot(x: real):
    given(h=~(sin(x) == 0))
    show(real_derivative(cot, x) == -power(csc(x), 2))
    d: has_real_derivative(cot, -power(csc(x), 2), atreal(x)) = L.has_real_derivative_cot(h)
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_sec(x: real):
    given(h=~(cos(x) == 0))
    show(real_derivative(sec, x) == tan(x) * sec(x))
    d: has_real_derivative(sec, tan(x) * sec(x), atreal(x)) = L.has_real_derivative_sec(h)
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_csc(x: real):
    given(h=~(sin(x) == 0))
    show(real_derivative(csc, x) == -cot(x) * csc(x))
    d: has_real_derivative(csc, -cot(x) * csc(x), atreal(x)) = L.has_real_derivative_csc(h)
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_atn(x: real):
    show(real_derivative(atn, x) == real_inverse(1 + power(x, 2)))
    d: has_real_derivative(atn, real_inverse(1 + power(x, 2)), atreal(x)) = L.has_real_derivative_atn
    return L.has_real_derivative_derivative(d)


@theorem(theory="transcendentals")
def real_derivative_log(x: real):
    given(h=x > 0)
    show(real_derivative(log, x) == 1 / x)
    d: has_real_derivative(log, real_inverse(x), atreal(x)) = L.has_real_derivative_log(h)
    e: real_derivative(log, x) == real_inverse(x) = L.has_real_derivative_derivative(d)
    q: real_inverse(x) == 1 * real_inverse(x) == 1 / x = by(L.real_mul_lid, L.real_divide_def)
    return by(e, q)


@theorem(theory="transcendentals")
def real_derivative_exp_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_derivative(lambda x1: exp(f(x1)), x) == exp(f(x)) * real_derivative(f, x))
    d: has_real_derivative(exp, exp(f(x)), atreal(f(x))) = L.has_real_derivative_exp
    return L.real_derivative_compose_atreal(hf, d)


@theorem(theory="transcendentals")
def real_derivative_tan_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(cos(f(x)) == 0))
    show(real_derivative(lambda x1: tan(f(x1)), x) == power(sec(f(x)), 2) * real_derivative(f, x))
    d: has_real_derivative(tan, power(sec(f(x)), 2), atreal(f(x))) = L.has_real_derivative_tan(h0)
    return L.real_derivative_compose_atreal(hf, d)


@theorem(theory="transcendentals")
def real_derivative_cot_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(sin(f(x)) == 0))
    show(real_derivative(lambda x1: cot(f(x1)), x) == -power(csc(f(x)), 2) * real_derivative(f, x))
    d: has_real_derivative(cot, -power(csc(f(x)), 2), atreal(f(x))) = L.has_real_derivative_cot(h0)
    return L.real_derivative_compose_atreal(hf, d)


@theorem(theory="transcendentals")
def real_derivative_sec_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(cos(f(x)) == 0))
    show(real_derivative(lambda x1: sec(f(x1)), x) == tan(f(x)) * sec(f(x)) * real_derivative(f, x))
    d: has_real_derivative(sec, tan(f(x)) * sec(f(x)), atreal(f(x))) = L.has_real_derivative_sec(h0)
    return L.real_derivative_compose_atreal(hf, d)


@theorem(theory="transcendentals")
def real_derivative_csc_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(sin(f(x)) == 0))
    show(real_derivative(lambda x1: csc(f(x1)), x) == -cot(f(x)) * csc(f(x)) * real_derivative(f, x))
    d: has_real_derivative(csc, -cot(f(x)) * csc(f(x)), atreal(f(x))) = L.has_real_derivative_csc(h0)
    return L.real_derivative_compose_atreal(hf, d)


@theorem(theory="transcendentals")
def real_derivative_atn_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_derivative(lambda x1: atn(f(x1)), x) == real_inverse(1 + power(f(x), 2)) * real_derivative(f, x))
    d: has_real_derivative(atn, real_inverse(1 + power(f(x), 2)), atreal(f(x))) = L.has_real_derivative_atn
    return L.real_derivative_compose_atreal(hf, d)


@theorem(theory="transcendentals")
def real_derivative_log_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=0 < f(x))
    show(real_derivative(lambda x1: log(f(x1)), x) == real_derivative(f, x) / f(x))
    d: has_real_derivative(log, real_inverse(f(x)), atreal(f(x))) = L.has_real_derivative_log(h0)
    e: real_derivative(lambda x1: log(f(x1)), x) == real_inverse(f(x)) * real_derivative(f, x) = L.real_derivative_compose_atreal(hf, d)
    q: (real_inverse(f(x)) * real_derivative(f, x) == real_derivative(f, x) * real_inverse(f(x))
        == real_derivative(f, x) / f(x)) = by(ring, L.real_divide_def)
    return by(e, q)


@theorem(theory="transcendentals")
def real_differentiable_at_cot(x: real):
    given(h=~(sin(x) == 0))
    show(real_differentiable(cot, atreal(x)))
    d: has_real_derivative(cot, -power(csc(x), 2), atreal(x)) = L.has_real_derivative_cot(h)
    e: any(has_real_derivative(cot, f1, atreal(x)) for f1 in real) = by(witness=-power(csc(x), 2))
    return by(L.real_differentiable_def, e)


@theorem(theory="transcendentals")
def real_differentiable_at_sec(x: real):
    given(h=~(cos(x) == 0))
    show(real_differentiable(sec, atreal(x)))
    d: has_real_derivative(sec, tan(x) * sec(x), atreal(x)) = L.has_real_derivative_sec(h)
    e: any(has_real_derivative(sec, f1, atreal(x)) for f1 in real) = by(witness=tan(x) * sec(x))
    return by(L.real_differentiable_def, e)


@theorem(theory="transcendentals")
def real_differentiable_at_csc(x: real):
    given(h=~(sin(x) == 0))
    show(real_differentiable(csc, atreal(x)))
    d: has_real_derivative(csc, -cot(x) * csc(x), atreal(x)) = L.has_real_derivative_csc(h)
    e: any(has_real_derivative(csc, f1, atreal(x)) for f1 in real) = by(witness=-cot(x) * csc(x))
    return by(L.real_differentiable_def, e)


@theorem(theory="transcendentals")
def real_differentiable_at_exp_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_differentiable(lambda x1: exp(f(x1)), atreal(x)))
    d: has_real_derivative(exp, exp(f(x)), atreal(f(x))) = L.has_real_derivative_exp
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_sin_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_differentiable(lambda x1: sin(f(x1)), atreal(x)))
    d: has_real_derivative(sin, cos(f(x)), atreal(f(x))) = L.has_real_derivative_sin
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_cos_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_differentiable(lambda x1: cos(f(x1)), atreal(x)))
    d: has_real_derivative(cos, -sin(f(x)), atreal(f(x))) = L.has_real_derivative_cos
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_tan_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(cos(f(x)) == 0))
    show(real_differentiable(lambda x1: tan(f(x1)), atreal(x)))
    d: has_real_derivative(tan, power(sec(f(x)), 2), atreal(f(x))) = L.has_real_derivative_tan(h0)
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_cot_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(sin(f(x)) == 0))
    show(real_differentiable(lambda x1: cot(f(x1)), atreal(x)))
    d: has_real_derivative(cot, -power(csc(f(x)), 2), atreal(f(x))) = L.has_real_derivative_cot(h0)
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_sec_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(cos(f(x)) == 0))
    show(real_differentiable(lambda x1: sec(f(x1)), atreal(x)))
    d: has_real_derivative(sec, tan(f(x)) * sec(f(x)), atreal(f(x))) = L.has_real_derivative_sec(h0)
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_csc_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=~(sin(f(x)) == 0))
    show(real_differentiable(lambda x1: csc(f(x1)), atreal(x)))
    d: has_real_derivative(csc, -cot(f(x)) * csc(f(x)), atreal(f(x))) = L.has_real_derivative_csc(h0)
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_log_compose(f: Fn[real, real], x: real):
    given(h0=0 < f(x), hf=real_differentiable(f, atreal(x)))
    show(real_differentiable(lambda x1: log(f(x1)), atreal(x)))
    d: has_real_derivative(log, real_inverse(f(x)), atreal(f(x))) = L.has_real_derivative_log(h0)
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_differentiable_at_atn_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_differentiable(lambda x1: atn(f(x1)), atreal(x)))
    d: has_real_derivative(atn, real_inverse(1 + power(f(x), 2)), atreal(f(x))) = L.has_real_derivative_atn
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="transcendentals")
def real_continuous_on_log_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, 0 < f(x)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: log(f(x)), s))
    for y in real:
        if y in image(f, s):
            ex: any(y == f(x) and x in s for x in real) = L.in_image
            x = choose(ex)
            xs: x in s = auto
            e: y == f(x) = auto
            fx: 0 < f(x) = h
            pos: 0 < y = by(linarith, e, fx)
    g: real_continuous_on(log, image(f, s)) = L.real_continuous_on_log
    return L.real_continuous_on_compose(hf, g)


@theorem(theory="transcendentals")
def real_continuous_on_atn_compose(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: atn(f(x)), s))
    g: real_continuous_on(atn, image(f, s)) = L.real_continuous_on_atn
    return L.real_continuous_on_compose(hf, g)


@theorem(theory="transcendentals")
def real_continuous_on_tan_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, ~(cos(f(x)) == 0)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: tan(f(x)), s))
    cn: real_continuous_on(lambda x: sin(f(x)), s) = L.real_continuous_on_sin_compose(hf)
    cd: real_continuous_on(lambda x: cos(f(x)), s) = L.real_continuous_on_cos_compose(hf)
    c: real_continuous_on(lambda x: sin(f(x)) / cos(f(x)), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: sin(f(x)) / cos(f(x)) == tan(f(x)) = by(L.tan_def)
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def real_continuous_on_cot(s: Set[real]):
    given(h=all(implies(x in s, ~(sin(x) == 0)) for x in real))
    show(real_continuous_on(cot, s))
    cn: real_continuous_on(cos, s) = L.real_continuous_on_cos
    cd: real_continuous_on(sin, s) = L.real_continuous_on_sin
    c: real_continuous_on(lambda x: cos(x) / sin(x), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: cos(x) / sin(x) == cot(x) = by(L.cot_def)
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def real_continuous_on_cot_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, ~(sin(f(x)) == 0)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: cot(f(x)), s))
    cn: real_continuous_on(lambda x: cos(f(x)), s) = L.real_continuous_on_cos_compose(hf)
    cd: real_continuous_on(lambda x: sin(f(x)), s) = L.real_continuous_on_sin_compose(hf)
    c: real_continuous_on(lambda x: cos(f(x)) / sin(f(x)), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: cos(f(x)) / sin(f(x)) == cot(f(x)) = by(L.cot_def)
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def real_continuous_on_sec(s: Set[real]):
    given(h=all(implies(x in s, ~(cos(x) == 0)) for x in real))
    show(real_continuous_on(sec, s))
    cn: real_continuous_on(lambda x: real(1), s) = L.real_continuous_on_const
    cd: real_continuous_on(cos, s) = L.real_continuous_on_cos
    c: real_continuous_on(lambda x: 1 / cos(x), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: 1 / cos(x) == sec(x) = by(L.sec_def)
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def real_continuous_on_sec_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, ~(cos(f(x)) == 0)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: sec(f(x)), s))
    cn: real_continuous_on(lambda x: real(1), s) = L.real_continuous_on_const
    cd: real_continuous_on(lambda x: cos(f(x)), s) = L.real_continuous_on_cos_compose(hf)
    c: real_continuous_on(lambda x: 1 / cos(f(x)), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: 1 / cos(f(x)) == sec(f(x)) = by(L.sec_def)
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def real_continuous_on_csc(s: Set[real]):
    given(h=all(implies(x in s, ~(sin(x) == 0)) for x in real))
    show(real_continuous_on(csc, s))
    cn: real_continuous_on(lambda x: real(1), s) = L.real_continuous_on_const
    cd: real_continuous_on(sin, s) = L.real_continuous_on_sin
    c: real_continuous_on(lambda x: 1 / sin(x), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: 1 / sin(x) == csc(x) = by(L.csc_def)
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def real_continuous_on_csc_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, ~(sin(f(x)) == 0)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: csc(f(x)), s))
    cn: real_continuous_on(lambda x: real(1), s) = L.real_continuous_on_const
    cd: real_continuous_on(lambda x: sin(f(x)), s) = L.real_continuous_on_sin_compose(hf)
    c: real_continuous_on(lambda x: 1 / sin(f(x)), s) = L.real_continuous_on_div(cn, cd, h)
    for x in real:
        if x in s:
            e: 1 / sin(f(x)) == csc(f(x)) = by(L.csc_def)
    return L.real_continuous_on_eq


# Real powers.


@theorem(theory="transcendentals")
def has_real_derivative_rpow(x: real, y: real):
    given(hx=0 < x)
    show(has_real_derivative(lambda x1: power(x1, y), y * power(x, y - 1), atreal(x)))
    for x1 in real:
        if abs(x1 - x) < x:
            near: abs(x1 - x) < x
            p: 0 < x1 = by(arith, near)
            e1: exp(log(x1)) == x1 = L.exp_log
            r: power(exp(log(x1)), y) == exp(log(x1) * y) = L.rpow_exp
            comm: y * log(x1) == log(x1) * y = ring
            eq: exp(y * log(x1)) == power(x1, y) = by((comm, r, e1))
    same: all(implies(abs(x1 - x) < x, exp(y * log(x1)) == power(x1, y)) for x1 in real) = auto
    dl: has_real_derivative(log, real_inverse(x), atreal(x)) = L.has_real_derivative_log(hx)
    dm: has_real_derivative(lambda x1: y * log(x1), y * real_inverse(x), atreal(x)) = L.has_real_derivative_lmul_atreal(dl)
    de: has_real_derivative(exp, exp(y * log(x)), atreal(y * log(x))) = L.has_real_derivative_exp
    d: has_real_derivative(lambda x1: exp(y * log(x1)), exp(y * log(x)) * (y * real_inverse(x)), atreal(x)) = L.real_diff_chain_atreal(dm, de)
    ex: exp(log(x)) == x = L.exp_log
    rx: power(exp(log(x)), y) == exp(log(x) * y) = L.rpow_exp
    comx: y * log(x) == log(x) * y = ring
    px: exp(y * log(x)) == power(x, y) = by((comx, rx, ex))
    s: power(x, y - 1) == power(x, y) / power(x, real(1)) = L.rpow_sub(hx)
    one: power(x, real(1)) == x = L.rpow_1
    s2: (power(x, y - 1) == power(x, y) / x == power(x, y) * real_inverse(x)) = by((s, one), L.real_divide_def)
    num: (exp(y * log(x)) * (y * real_inverse(x)) == power(x, y) * (y * real_inverse(x)) == y * (power(x, y) * real_inverse(x))
          == y * power(x, y - 1)) = by(px, ring, s2)
    d2: has_real_derivative(lambda x1: exp(y * log(x1)), y * power(x, y - 1), atreal(x)) = by(num, d)
    return by(L.has_real_derivative_transform_atreal, hx, same, d2)


@theorem(theory="transcendentals")
def has_real_derivative_rpow_right(a: real, x: real):
    given(ha=0 < a)
    show(has_real_derivative(lambda x1: power(a, x1), log(a) * power(a, x), atreal(x)))
    e1: exp(log(a)) == a = L.exp_log
    for t in real:
        r: power(exp(log(a)), t) == exp(log(a) * t) = L.rpow_exp
        eq: exp(log(a) * t) == power(exp(log(a)), t) == power(a, t) = by(r, e1)
    one: 0 < real(1) = L.real_lt_01
    same: all(implies(abs(x1 - x) < 1, exp(log(a) * x1) == power(a, x1)) for x1 in real) = auto
    di: has_real_derivative(lambda x1: x1, 1, atreal(x)) = L.has_real_derivative_id
    dm: has_real_derivative(lambda x1: log(a) * x1, log(a) * 1, atreal(x)) = L.has_real_derivative_lmul_atreal(di)
    de: has_real_derivative(exp, exp(log(a) * x), atreal(log(a) * x)) = L.has_real_derivative_exp
    d: has_real_derivative(lambda x1: exp(log(a) * x1), exp(log(a) * x) * (log(a) * 1), atreal(x)) = L.real_diff_chain_atreal(dm, de)
    px: exp(log(a) * x) == power(a, x) = eq
    num: exp(log(a) * x) * (log(a) * 1) == power(a, x) * (log(a) * 1) == log(a) * power(a, x) = by(px, ring)
    d2: has_real_derivative(lambda x1: exp(log(a) * x1), log(a) * power(a, x), atreal(x)) = by(num, d)
    return by(L.has_real_derivative_transform_atreal, one, same, d2)


@theorem(theory="transcendentals")
def real_differentiable_at_rpow(x: real, y: real):
    given(hx=0 < x)
    show(real_differentiable(lambda x1: power(x1, y), atreal(x)))
    d: has_real_derivative(lambda x1: power(x1, y), y * power(x, y - 1), atreal(x)) = L.has_real_derivative_rpow(hx)
    e: any(has_real_derivative(lambda x1: power(x1, y), f1, atreal(x)) for f1 in real) = by(witness=y * power(x, y - 1))
    return by(L.real_differentiable_def, e)


@theorem(theory="transcendentals")
def real_differentiable_at_rpow_right(a: real, x: real):
    given(ha=0 < a)
    show(real_differentiable(lambda x1: power(a, x1), atreal(x)))
    d: has_real_derivative(lambda x1: power(a, x1), log(a) * power(a, x), atreal(x)) = L.has_real_derivative_rpow_right(ha)
    e: any(has_real_derivative(lambda x1: power(a, x1), f1, atreal(x)) for f1 in real) = by(witness=log(a) * power(a, x))
    return by(L.real_differentiable_def, e)


@theorem(theory="transcendentals")
def real_derivative_rpow(f: Fn[real, real], x: real, y: real):
    given(hf=real_differentiable(f, atreal(x)), h0=0 < f(x))
    show(real_derivative(lambda x1: power(f(x1), y), x) == y * power(f(x), y - 1) * real_derivative(f, x))
    # a name for the outer function, which the chain rule can match
    ex: any(all(g(t) == power(t, y) for t in real) for g in type(f)) = by(witness=lambda t: power(t, y))
    g = choose(ex)
    gd: all(g(t) == power(t, y) for t in real) = auto
    eq: g == (lambda t: power(t, y)) = L.extension
    d0: has_real_derivative(lambda t: power(t, y), y * power(f(x), y - 1), atreal(f(x))) = L.has_real_derivative_rpow(h0)
    d: has_real_derivative(g, y * power(f(x), y - 1), atreal(f(x))) = by(eq, d0)
    df: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    c: has_real_derivative(lambda x1: g(f(x1)), y * power(f(x), y - 1) * real_derivative(f, x), atreal(x)) = L.real_diff_chain_atreal(df, d)
    for x1 in real:
        ev: g(f(x1)) == power(f(x1), y) = gd
    eq2: (lambda x1: g(f(x1))) == (lambda x1: power(f(x1), y)) = L.extension
    c2: has_real_derivative(lambda x1: power(f(x1), y), y * power(f(x), y - 1) * real_derivative(f, x), atreal(x)) = by(eq2, c)
    return L.has_real_derivative_derivative(c2)


@theorem(theory="transcendentals")
def real_derivative_rpow_right(f: Fn[real, real], a: real, x: real):
    given(hf=real_differentiable(f, atreal(x)), ha=0 < a)
    show(real_derivative(lambda x1: power(a, f(x1)), x) == log(a) * power(a, f(x)) * real_derivative(f, x))
    # a name for the outer function, which the chain rule can match
    ex: any(all(g(t) == power(a, t) for t in real) for g in type(f)) = by(witness=lambda t: power(a, t))
    g = choose(ex)
    gd: all(g(t) == power(a, t) for t in real) = auto
    eq: g == (lambda t: power(a, t)) = L.extension
    d0: has_real_derivative(lambda t: power(a, t), log(a) * power(a, f(x)), atreal(f(x))) = L.has_real_derivative_rpow_right(ha)
    d: has_real_derivative(g, log(a) * power(a, f(x)), atreal(f(x))) = by(eq, d0)
    df: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    c: has_real_derivative(lambda x1: g(f(x1)), log(a) * power(a, f(x)) * real_derivative(f, x), atreal(x)) = L.real_diff_chain_atreal(df, d)
    for x1 in real:
        ev: g(f(x1)) == power(a, f(x1)) = gd
    eq2: (lambda x1: g(f(x1))) == (lambda x1: power(a, f(x1))) = L.extension
    c2: has_real_derivative(lambda x1: power(a, f(x1)), log(a) * power(a, f(x)) * real_derivative(f, x), atreal(x)) = by(eq2, c)
    return L.has_real_derivative_derivative(c2)


@theorem(theory="transcendentals")
def real_differentiable_real_pow_atreal(f: Fn[real, real], p: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), hp=real_differentiable(p, atreal(x)), h0=f(x) > 0)
    show(real_differentiable(lambda x1: power(f(x1), p(x1)), atreal(x)))
    pos: 0 < f(x) = by(linarith, h0)
    c: real_continuous(f, atreal(x)) = L.real_differentiable_imp_continuous_atreal(hf)
    eps: all(implies(0 < e, any(0 < d and all(implies(abs(t - x) < d, abs(f(t) - f(x)) < e) for t in real) for d in real)) for e in real) = by(L.real_continuous_atreal1, c)
    ex: any(0 < d and all(implies(abs(t - x) < d, abs(f(t) - f(x)) < f(x)) for t in real) for d in real) = by(eps, pos)
    d0 = choose(ex)
    dpos: 0 < d0 = L.conjD1
    dall: all(implies(abs(t - x) < d0, abs(f(t) - f(x)) < f(x)) for t in real) = L.conjD2
    for t in real:
        if abs(t - x) < d0:
            near: abs(f(t) - f(x)) < f(x) = dall
            ft: 0 < f(t) = by(arith, near)
            e1: exp(log(f(t))) == f(t) = L.exp_log
            r: power(exp(log(f(t))), p(t)) == exp(log(f(t)) * p(t)) = L.rpow_exp
            comm: p(t) * log(f(t)) == log(f(t)) * p(t) = ring
            eq: exp(p(t) * log(f(t))) == power(f(t), p(t)) = by((comm, r, e1))
    same: all(implies(abs(t - x) < d0, exp(p(t) * log(f(t))) == power(f(t), p(t))) for t in real) = auto
    lf: real_differentiable(lambda t: log(f(t)), atreal(x)) = L.real_differentiable_at_log_compose(pos, hf)
    m: real_differentiable(lambda t: p(t) * log(f(t)), atreal(x)) = L.real_differentiable_mul_atreal(hp, lf)
    e: real_differentiable(lambda t: exp(p(t) * log(f(t))), atreal(x)) = L.real_differentiable_at_exp_compose(m)
    return by(L.real_differentiable_transform_atreal, dpos, same, e)


NEW += [
    ("reallim_rpow", {
        "name": "reallim_rpow_at_zero", "ty": "thm",
        "vars": {"f": "real ⇒ real", "p": "real ⇒ real", "s": "real set", "x": "real"},
        "prop": "real_continuous f (within (atreal x) s) ⟶ real_continuous p (within (atreal x) s) ⟶ (∀t. t ∈ s ⟶ 0 ≤ f t) ⟶ x ∈ s ⟶ f x = 0 ⟶ 0 < p x ⟶ real_continuous (λt. f t ^ p t) (within (atreal x) s)"}),
]


@theorem(theory="transcendentals")
def reallim_rpow_at_zero(f: Fn[real, real], p: Fn[real, real], s: Set[real], x: real):
    given(cf=real_continuous(f, within(atreal(x), s)), cp=real_continuous(p, within(atreal(x), s)),
          hf=all(implies(t in s, 0 <= f(t)) for t in real), hx=x in s, z=f(x) == 0, hp=0 < p(x))
    show(real_continuous(lambda t: power(f(t), p(t)), within(atreal(x), s)))
    q: any(q == p(x) / 2 for q in real) = by(witness=p(x) / 2)
    q = choose(q)
    qd: q == p(x) / 2 = auto
    qpos: 0 < q = by(arith, hp, qd)
    ef: all(implies(0 < e, any(0 < d and all(implies(t in s, implies(abs(t - x) < d, abs(f(t) - f(x)) < e)) for t in real) for d in real)) for e in real) = by(L.real_continuous_withinreal1, cf)
    ep: all(implies(0 < e, any(0 < d and all(implies(t in s, implies(abs(t - x) < d, abs(p(t) - p(x)) < e)) for t in real) for d in real)) for e in real) = by(L.real_continuous_withinreal1, cp)
    zx: power(f(x), p(x)) == power(real(0), p(x)) == 0 = by(z, (L.rpow_zero, L.if_not_P))
    for e in real:
        if 0 < e:
            he: 0 < e
            # u = e ^ (1 / q), so that u ^ q = e
            dpos: 0 < power(e, 1 / q) = by(L.rpow_pos_lt, he)
            qn: ~(q == 0) = by(arith, qpos)
            uq: 1 / q * q == 1 = by(L.real_div_rmul, qn)
            he0: 0 <= e = by(linarith, he)
            back: power(power(e, 1 / q), q) == power(e, 1 / q * q) == power(e, real(1)) == e = by(L.rpow_rpow, uq, L.rpow_1)
            if power(e, 1 / q) <= 1:
                c1: power(e, 1 / q) <= 1
                c2: power(e, 1 / q) <= power(e, 1 / q) = L.real_le_refl
                cc: 0 < power(e, 1 / q) and power(e, 1 / q) <= 1 and power(e, 1 / q) <= power(e, 1 / q) = by(auto, dpos, c1, c2)
                ew: any(0 < w and w <= 1 and w <= power(e, 1 / q) for w in real) = by(witness=power(e, 1 / q))
            else:
                n1: ~(power(e, 1 / q) <= 1)
                c3: 1 <= power(e, 1 / q) = by(linarith, n1)
                cc2: 0 < real(1) and real(1) <= 1 and 1 <= power(e, 1 / q) = by(auto, c3)
                ew: any(0 < w and w <= 1 and w <= power(e, 1 / q) for w in real) = by(witness=real(1))
            w = choose(ew)
            wpos: 0 < w = auto
            w1: w <= 1 = auto
            wu: w <= power(e, 1 / q) = auto
            x1: any(0 < d and all(implies(t in s, implies(abs(t - x) < d, abs(f(t) - f(x)) < w)) for t in real) for d in real) = by(ef, wpos)
            d1 = choose(x1)
            d1pos: 0 < d1 = L.conjD1
            d1all: all(implies(t in s, implies(abs(t - x) < d1, abs(f(t) - f(x)) < w)) for t in real) = L.conjD2
            x2: any(0 < d and all(implies(t in s, implies(abs(t - x) < d, abs(p(t) - p(x)) < q)) for t in real) for d in real) = by(ep, qpos)
            d2 = choose(x2)
            d2pos: 0 < d2 = L.conjD1
            d2all: all(implies(t in s, implies(abs(t - x) < d2, abs(p(t) - p(x)) < q)) for t in real) = L.conjD2
            if d1 <= d2:
                k1: d1 <= d2
                k2: d1 <= d1 = L.real_le_refl
                cc3: 0 < d1 and d1 <= d1 and d1 <= d2 = by(auto, d1pos, k1, k2)
                md: any(0 < d and d <= d1 and d <= d2 for d in real) = by(witness=d1)
            else:
                n2: ~(d1 <= d2)
                k3: d2 <= d1 = by(linarith, n2)
                k4: d2 <= d2 = L.real_le_refl
                cc4: 0 < d2 and d2 <= d1 and d2 <= d2 = by(auto, d2pos, k3, k4)
                md: any(0 < d and d <= d1 and d <= d2 for d in real) = by(witness=d2)
            d = choose(md)
            mpos: 0 < d = auto
            m1: d <= d1 = auto
            m2: d <= d2 = auto
            for t in real:
                if t in s:
                    ts: t in s
                    if abs(t - x) < d:
                        td: abs(t - x) < d
                        a1: abs(t - x) < d1 = by(linarith, td, m1)
                        a2: abs(t - x) < d2 = by(linarith, td, m2)
                        near: abs(f(t) - f(x)) < w = d1all
                        pn: abs(p(t) - p(x)) < q = d2all
                        t0: 0 <= f(t) = hf
                        tw: f(t) < w = by(arith, near, z, t0)
                        t1: f(t) <= 1 = by(linarith, tw, w1)
                        pq: q <= p(t) = by(arith, pn, qd)
                        pt0: 0 < p(t) = by(linarith, pq, qpos)
                        tu: f(t) < power(e, 1 / q) = by(linarith, tw, wu)
                        v1: power(f(t), q) < power(power(e, 1 / q), q) = by(L.rpow_lt2, t0, tu, qpos)
                        v2: power(f(t), q) < e = by(back, v1)
                        v0: 0 <= power(f(t), p(t)) = by(L.rpow_pos_le, t0)
                        if f(t) == 0:
                            zt: f(t) == 0
                            pn0: ~(p(t) == 0) = by(arith, pt0)
                            val: power(f(t), p(t)) == power(real(0), p(t)) == 0 = by(zt, (L.rpow_zero, L.if_not_P))
                            res: abs(power(f(t), p(t)) - power(f(x), p(x))) < e = by(arith, val, zx, he)
                        else:
                            nz: ~(f(t) == 0)
                            tpos: 0 < f(t) = by(arith, nz, t0)
                            mono: power(f(t), p(t)) <= power(f(t), q) = by(L.rpow_mono_inv, tpos, t1, pq)
                            res: abs(power(f(t), p(t)) - power(f(x), p(x))) < e = by(arith, mono, v2, v0, zx)
            tall: all(implies(t in s, implies(abs(t - x) < d, abs(power(f(t), p(t)) - power(f(x), p(x))) < e)) for t in real)
            both: 0 < d and all(implies(t in s, implies(abs(t - x) < d, abs(power(f(t), p(t)) - power(f(x), p(x))) < e)) for t in real) = by(L.conjI, mpos, tall)
            g: any(0 < d0 and all(implies(t in s, implies(abs(t - x) < d0, abs(power(f(t), p(t)) - power(f(x), p(x))) < e)) for t in real) for d0 in real) = by(witness=d)
    return L.real_continuous_withinreal1


@theorem(theory="transcendentals")
def real_continuous_on_real_pow2(f: Fn[real, real], p: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), hp=real_continuous_on(p, s), h=all(implies(x in s, f(x) > 0) for x in real))
    show(real_continuous_on(lambda x: power(f(x), p(x)), s))
    hf1: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    hp1: all(implies(x in s, real_continuous(p, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hp)
    for x in real:
        if x in s:
            cf: real_continuous(f, within(atreal(x), s)) = hf1
            cp: real_continuous(p, within(atreal(x), s)) = hp1
            fx: f(x) > 0 = h
            pos: 0 < f(x) = by(linarith, fx)
            tf: tendsto_real(f, f(x), within(atreal(x), s)) = by(L.real_continuous_withinreal, cf)
            tp: tendsto_real(p, p(x), within(atreal(x), s)) = by(L.real_continuous_withinreal, cp)
            l: tendsto_real(lambda t: power(f(t), p(t)), power(f(x), p(x)), within(atreal(x), s)) = L.reallim_rpow_compose(tf, tp, pos)
            c: real_continuous(lambda t: power(f(t), p(t)), within(atreal(x), s)) = by(L.real_continuous_withinreal, l)
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="transcendentals")
def real_continuous_on_real_pow(p: Fn[real, real], f: Fn[real, real], s: Set[real]):
    given(hp=real_continuous_on(p, s), hf=real_continuous_on(f, s), h=all(implies(x in s, p(x) > 0) for x in real),
          h0=all(implies(x in s, f(x) >= 0) for x in real))
    show(real_continuous_on(lambda x: power(f(x), p(x)), s))
    hf1: all(implies(x in s, real_continuous(f, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hf)
    hp1: all(implies(x in s, real_continuous(p, within(atreal(x), s))) for x in real) = by(L.real_continuous_on_eq_continuous_within, hp)
    for t in real:
        if t in s:
            a: f(t) >= 0 = h0
            b: 0 <= f(t) = by(linarith, a)
    nonneg: all(implies(t in s, 0 <= f(t)) for t in real)
    for x in real:
        if x in s:
            xs: x in s
            cf: real_continuous(f, within(atreal(x), s)) = hf1
            cp: real_continuous(p, within(atreal(x), s)) = hp1
            px: p(x) > 0 = h
            ppos: 0 < p(x) = by(linarith, px)
            fx: 0 <= f(x) = nonneg
            if f(x) == 0:
                z: f(x) == 0
                c: real_continuous(lambda t: power(f(t), p(t)), within(atreal(x), s)) = L.reallim_rpow_at_zero(cf, cp, nonneg, xs, z, ppos)
            else:
                nz: ~(f(x) == 0)
                pos: 0 < f(x) = by(arith, nz, fx)
                tf: tendsto_real(f, f(x), within(atreal(x), s)) = by(L.real_continuous_withinreal, cf)
                tp: tendsto_real(p, p(x), within(atreal(x), s)) = by(L.real_continuous_withinreal, cp)
                l: tendsto_real(lambda t: power(f(t), p(t)), power(f(x), p(x)), within(atreal(x), s)) = L.reallim_rpow_compose(tf, tp, pos)
                c: real_continuous(lambda t: power(f(t), p(t)), within(atreal(x), s)) = by(L.real_continuous_withinreal, l)
    return L.real_continuous_on_eq_continuous_within


@theorem(theory="transcendentals")
def real_continuous_on_real_neg1_pow(f: Fn[real, real], s: Set[real]):
    given(hf=real_continuous_on(f, s), h=all(implies(x in s, f(x) < 0) for x in real))
    show(real_continuous_on(lambda x: power(f(x), -real(1)), s))
    for x in real:
        if x in s:
            a: f(x) < 0 = h
            b: ~(f(x) == 0) = by(arith, a)
    nz: all(implies(x in s, ~(f(x) == 0)) for x in real)
    c: real_continuous_on(lambda x: real_inverse(f(x)), s) = L.real_continuous_on_inv(hf, nz)
    for x in real:
        if x in s:
            e: real_inverse(f(x)) == power(f(x), -real(1)) = L.rpow_neg_one
    return L.real_continuous_on_eq


@theorem(theory="transcendentals")
def exp_log_inv(c: nat, x: real):
    given(h=0 < x)
    show(exp(-(real(c)) * log(x)) == 1 / power(x, c))
    k1: exp(log(x)) == x = by(L.exp_log, h)
    k2: exp(real(c) * log(x)) == power(exp(log(x)), c) = by(L.real_exp_n)
    k3: -(real(c)) * log(x) == -(real(c) * log(x)) = by(ring)
    k4: exp(-(real(c) * log(x))) == real_inverse(exp(real(c) * log(x))) = by(L.real_exp_neg)
    k6: 1 / power(x, c) == 1 * real_inverse(power(x, c)) = by(L.real_divide_def)
    k7: 1 * real_inverse(power(x, c)) == real_inverse(power(x, c)) = by(L.real_mul_lid)
    k5: 1 / power(x, c) == real_inverse(power(x, c)) = by(k6, k7)
    assert exp(-(real(c)) * log(x)) == 1 / power(x, c), by(k1, k2, k3, k4, k5)


@theorem(theory="transcendentals")
def exp_log_inv2(x: real):
    given(h=0 < x)
    show(exp(-1 * log(x)) == 1 / x)
    k1: exp(log(x)) == x = by(L.exp_log, h)
    k3: -1 * log(x) == -(log(x)) = by(ring)
    k4: exp(-(log(x))) == real_inverse(exp(log(x))) = by(L.real_exp_neg)
    k6: 1 / x == 1 * real_inverse(x) = by(L.real_divide_def)
    k7: 1 * real_inverse(x) == real_inverse(x) = by(L.real_mul_lid)
    k5: 1 / x == real_inverse(x) = by(k6, k7)
    assert exp(-1 * log(x)) == 1 / x, by(k1, k3, k4, k5)


@theorem(theory="transcendentals")
def exp_log_pow(n: nat, x: real):
    given(h=0 < x)
    show(exp(real(n) * log(x)) == power(x, n))
    k1: exp(log(x)) == x = by(L.exp_log, h)
    k2: exp(real(n) * log(x)) == power(exp(log(x)), n) = by(L.real_exp_n)
    assert exp(real(n) * log(x)) == power(x, n), by(k1, k2)


@theorem(theory="transcendentals")
def log_pow_real(p: real, x: real):
    given(h=0 < x, hp=0 < p)
    show(log(power(x, p)) == p * log(x))
    hl: exp(log(x)) == x = by(L.exp_log, h)
    hr: power(exp(log(x)), p) == exp(log(x) * p) = by(L.rpow_exp)
    hc: log(x) * p == p * log(x) = by(ring)
    k1: power(x, p) == exp(p * log(x)) = by(hl, hr, hc)
    k2: log(exp(p * log(x))) == p * log(x) = by(L.log_exp)
    assert log(power(x, p)) == p * log(x), by(k1, k2)


@theorem(theory="transcendentals")
def real_exp_bound_lemma(x: real):
    given(h0=0 <= x, h1=x <= real_inverse(2))
    show(exp(x) <= 1 + 2 * x)
    half: real_inverse(2) == 1 / 2 = by(compute)
    hx: x <= 1 / 2 = by(h1, half)
    a: 1 + -x <= exp(-x) = by(L.real_exp_le_x)
    b: exp(x) * exp(-x) == 1 = by(L.real_exp_neg_mul)
    p: 0 < exp(x) = by(L.real_exp_pos_lt)
    c: exp(x) * (1 + -x) <= exp(x) * exp(-x) = by(L.real_le_lmul, p, a)
    d: 0 <= x * (1 - 2 * x) = by(L.real_le_mul, h0, hx)
    e: (1 + 2 * x) * (1 + -x) == 1 + x * (1 - 2 * x) = by(ring)
    f: exp(x) * (1 + -x) <= (1 + 2 * x) * (1 + -x) = by(linarith, b, c, d, e)
    g: 0 < 1 + -x = by(linarith, hx)
    assert exp(x) <= 1 + 2 * x, by(L.real_le_rcancel_imp, g, f)


@theorem(theory="transcendentals")
def has_real_derivative_sin_within(x: real, s: Set[real]):
    show(has_real_derivative(sin, cos(x), within(atreal(x), s)))
    d: has_real_derivative(sin, cos(x), atreal(x)) = L.has_real_derivative_sin
    assert has_real_derivative(sin, cos(x), within(atreal(x), s)), by(L.has_real_derivative_atreal_within, d)


@theorem(theory="transcendentals")
def real_differentiable_on_log(s: Set[real]):
    given(h=all(implies(x in s, 0 < x) for x in real))
    show(real_differentiable_on(log, s))
    for x in real:
        if x in s:
            p: 0 < x = by(h)
            d: has_real_derivative(log, real_inverse(x), atreal(x)) = by(L.has_real_derivative_log, p)
            w: has_real_derivative(log, real_inverse(x), within(atreal(x), s)) = by(L.has_real_derivative_atreal_within, d)
            assert any(has_real_derivative(log, f1, within(atreal(x), s)) for f1 in real), by(witness=real_inverse(x))
    a: all(implies(x in s, any(has_real_derivative(log, f1, within(atreal(x), s)) for f1 in real)) for x in real) = by(auto)
    assert real_differentiable_on(log, s), by(L.real_differentiable_on_def, a)


@theorem(theory="transcendentals")
def real_differentiable_on_log_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, 0 < f(x)) for x in real), hf=real_differentiable_on(f, s))
    show(real_differentiable_on(lambda x: log(f(x)), s))
    for y in real:
        if y in image(f, s):
            ex: any(y == f(x) and x in s for x in real) = by(L.in_image)
            x = choose(ex)
            eq: y == f(x) = by(auto)
            xs: x in s = by(auto)
            p: 0 < f(x) = by(h, xs)
            assert 0 < y, by(p, eq)
    pos: all(implies(y in image(f, s), 0 < y) for y in real) = by(auto)
    lg: real_differentiable_on(log, image(f, s)) = by(L.real_differentiable_on_log, pos)
    assert real_differentiable_on(lambda x: log(f(x)), s), by(L.real_differentiable_on_compose, hf, lg)


@theorem(theory="transcendentals")
def real_differentiable_on_real_pow(f: Fn[real, real], p: Fn[real, real], s: Set[real]):
    given(hf=real_differentiable_on(f, s), hp=real_differentiable_on(p, s), h=all(implies(x in s, f(x) > 0) for x in real))
    show(real_differentiable_on(lambda x: power(f(x), p(x)), s))
    for x in real:
        if x in s:
            q: f(x) > 0 = by(h)
            assert 0 < f(x), by(linarith, q)
    pos: all(implies(x in s, 0 < f(x)) for x in real) = by(auto)
    lf: real_differentiable_on(lambda x: log(f(x)), s) = by(L.real_differentiable_on_log_compose, pos, hf)
    pl: real_differentiable_on(lambda x: p(x) * log(f(x)), s) = by(L.real_differentiable_on_mul, hp, lf)
    ep: real_differentiable_on(lambda x: exp(p(x) * log(f(x))), s) = by(L.real_differentiable_on_exp_compose, pl)
    ed: all(implies(x in s, any(has_real_derivative(lambda x: exp(p(x) * log(f(x))), f1, within(atreal(x), s)) for f1 in real)) for x in real) = by(L.real_differentiable_on_def, ep)
    for x in real:
        if x in s:
            ex: any(has_real_derivative(lambda x: exp(p(x) * log(f(x))), f1, within(atreal(x), s)) for f1 in real) = by(ed)
            f1 = choose(ex)
            for y in real:
                if y in s:
                    q: 0 < f(y) = by(pos)
                    if abs(y - x) < 1:
                        v: power(f(y), p(y)) == exp(p(y) * log(f(y))) = by((L.real_real_power_def, L.if_P))
                        assert exp(p(y) * log(f(y))) == power(f(y), p(y)), by(v)
            eq: all(implies(y in s, implies(abs(y - x) < 1, exp(p(y) * log(f(y))) == power(f(y), p(y)))) for y in real) = by(auto)
            d0: real(0) < 1 = by(linarith)
            g: has_real_derivative(lambda x: power(f(x), p(x)), f1, within(atreal(x), s)) = by(L.has_real_derivative_transform_within, d0, eq)
            assert any(has_real_derivative(lambda x: power(f(x), p(x)), f2, within(atreal(x), s)) for f2 in real), by(witness=f1)
    a: all(implies(x in s, any(has_real_derivative(lambda x: power(f(x), p(x)), f2, within(atreal(x), s)) for f2 in real)) for x in real) = by(auto)
    assert real_differentiable_on(lambda x: power(f(x), p(x)), s), by(L.real_differentiable_on_def, a)


@theorem(theory="transcendentals")
def real_continuous_rpow_compose_within(f: Fn[real, real], g: Fn[real, real], x: real, s: Set[real]):
    given(hf=real_continuous(f, within(atreal(x), s)), hg=real_continuous(g, within(atreal(x), s)), h=0 < f(x))
    show(real_continuous(lambda x1: power(f(x1), g(x1)), within(atreal(x), s)))
    lf: tendsto_real(f, f(x), within(atreal(x), s)) = by(L.real_continuous_withinreal, hf)
    lg: tendsto_real(g, g(x), within(atreal(x), s)) = by(L.real_continuous_withinreal, hg)
    lp: tendsto_real(lambda x1: power(f(x1), g(x1)), power(f(x), g(x)), within(atreal(x), s)) = by(L.reallim_rpow_compose, lf, lg, h)
    assert real_continuous(lambda x1: power(f(x1), g(x1)), within(atreal(x), s)), by(L.real_continuous_withinreal, lp)


@theorem(theory="transcendentals")
def reallim_1_over_log():
    show(tendsto_real(lambda n: real_inverse(log(of_nat(n))), 0, sequentially))
    for e in real:
        if 0 < e:
            ex: any(exp(real_inverse(e)) < real(n) for n in nat) = by(L.real_arch_lt)
            N = choose(ex)
            hN: exp(real_inverse(e)) < real(N)
            for n in nat:
                if N <= n:
                    le: real(N) <= real(n) = by(L.real_of_nat_le)
                    l: exp(real_inverse(e)) < real(n) = by(linarith, le, hN)
                    ie: 0 < real_inverse(e) = by(L.real_lt_inv)
                    one: 1 < exp(real_inverse(e)) = by(L.real_exp_lt_1, ie)
                    xp: 0 < exp(real_inverse(e)) = by(L.real_exp_pos_lt)
                    np: 0 < real(n) = by(linarith, l, xp)
                    m: log(exp(real_inverse(e))) < log(real(n)) = by(L.log_mono_lt, l, xp, np)
                    le2: log(exp(real_inverse(e))) == real_inverse(e) = by(L.log_exp)
                    m2: real_inverse(e) < log(real(n)) = by(m, le2)
                    lp: 0 < log(real(n)) = by(linarith, m2, ie)
                    i: real_inverse(log(real(n))) < real_inverse(real_inverse(e)) = by(L.real_lt_inv2, ie, m2)
                    ii: real_inverse(real_inverse(e)) == e = by(L.real_inv_inv)
                    j: real_inverse(log(real(n))) < e = by(i, ii)
                    k: 0 < real_inverse(log(real(n))) = by(L.real_lt_inv, lp)
                    ab: abs(real_inverse(log(real(n))) - 0) == real_inverse(log(real(n))) = by(arith, k)
                    assert abs(real_inverse(log(real(n))) - 0) < e, by(ab, j)
            assert any(all(implies(N <= n, abs(real_inverse(log(of_nat(n))) - 0) < e) for n in nat) for N in nat), by(witness=N)
    a: all(implies(0 < e, any(all(implies(N <= n, abs(real_inverse(log(of_nat(n))) - 0) < e) for n in nat) for N in nat)) for e in real) = by(auto)
    assert tendsto_real(lambda n: real_inverse(log(of_nat(n))), 0, sequentially), by(L.reallim_sequentially, a)


@theorem(theory="transcendentals")
def reallim_x_times_log():
    show(tendsto_real(lambda x: x * log(x), 0, within(atreal(0), {x for x in real if 0 <= x})))
    for e in real:
        if 0 < e:
            ie: 0 < 4 / e = by(L.real_lt_div)
            d = exp(-(4 / e))
            dp: 0 < d = by(L.real_exp_pos_lt)
            for x in real:
                if x in {x for x in real if 0 <= x}:
                    if 0 < abs(x - 0):
                        if abs(x - 0) < d:
                            xm: x in {x for x in real if 0 <= x} = by(auto)
                            x0: 0 <= x = by(L.member_collect, xm)
                            ab: abs(x - 0) == x = by(arith, x0)
                            ap: 0 < abs(x - 0) = auto
                            xp: 0 < x = by(ab, ap)
                            au: abs(x - 0) < d = auto
                            xd: x < d = by(ab, au)
                            lm: log(x) < log(d) = by(L.log_mono_lt, xp, dp, xd)
                            ld: log(d) == -(4 / e) = by(L.log_exp)
                            t = -(log(x))
                            tl: 4 / e < t = by(linarith, lm, ld)
                            tp: 0 < t = by(linarith, tl, ie)
                            et: exp(t) == real_inverse(exp(log(x))) = by(L.real_exp_neg)
                            el: exp(log(x)) == x = by(L.exp_log, xp)
                            tt: exp(t) == real_inverse(x) = by(et, el)
                            nz: not (x == 0) = by(linarith, xp)
                            il: real_inverse(x) * x == 1 = by(L.real_mul_linv, nz)
                            ic: x * real_inverse(x) == real_inverse(x) * x = by(ring)
                            ix: x * real_inverse(x) == 1 = by(il, ic)
                            xe: x * exp(t) == 1 = by(ix, tt)
                            h2: 1 + t / 2 <= exp(t / 2) = by(L.real_exp_le_x)
                            h3: t / 2 <= exp(t / 2) = by(linarith, h2)
                            h4: 0 <= t / 2 = by(linarith, tp)
                            h5: (t / 2) * (t / 2) <= exp(t / 2) * exp(t / 2) = by(L.real_le_mul2, h4, h3)
                            h6: exp(t / 2 + t / 2) == exp(t / 2) * exp(t / 2) = by(L.real_exp_add)
                            h7: t / 2 + t / 2 == t = by(arith)
                            h8: (t / 2) * (t / 2) <= exp(t) = by(h5, h6, h7)
                            h9: (t / 2) * (t / 2) == (t * t) / 4 = by(ring)
                            h10: t * t <= 4 * exp(t) = by(linarith, h8, h9)
                            x0l: 0 <= x = by(linarith, xp)
                            h11: x * (t * t) <= x * (4 * exp(t)) = by(L.real_le_lmul, x0l, h10)
                            h12: x * (4 * exp(t)) == 4 * (x * exp(t)) = by(ring)
                            h13: (t * x) * t <= 4 = by(nlinarith, h11, h12, xe)
                            te: 4 < t * e = by(L.real_lt_ldiv_eq, tl)
                            h14: (t * x) * t < e * t = by(linarith, h13, te)
                            h15: t * x < e = by(nlinarith, h14, tp)
                            h16: x * log(x) == -(t * x) = by(ring)
                            h17: 0 <= t * x = by(L.real_le_mul, tp, x0l)
                            assert abs(x * log(x) - 0) < e, by(arith, h15, h16, h17)
            al: all(implies(x in {x for x in real if 0 <= x}, implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(x * log(x) - 0) < e))) for x in real) = by(auto)
            assert any(0 < d and all(implies(x in {x for x in real if 0 <= x}, implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(x * log(x) - 0) < e))) for x in real) for d in real), by(witness=d)
    a: all(implies(0 < e, any(0 < d and all(implies(x in {x for x in real if 0 <= x}, implies(0 < abs(x - 0), implies(abs(x - 0) < d, abs(x * log(x) - 0) < e))) for x in real) for d in real)) for e in real) = by(auto)
    assert tendsto_real(lambda x: x * log(x), 0, within(atreal(0), {x for x in real if 0 <= x})), by(L.reallim_withinreal, a)


@theorem(theory="transcendentals")
def mathin():
    show(4 * atn(1 / 5) - atn(1 / 239) == pi / 4)
    h1: abs((1 / 5) * (1 / 5)) < 1 = by(compute)
    s1: atn(1 / 5) + atn(1 / 5) == atn(((1 / 5) + (1 / 5)) / (1 - (1 / 5) * (1 / 5))) = by(L.atn_add_small, h1)
    e1: ((1 / 5) + (1 / 5)) / (1 - (1 / 5) * (1 / 5)) == 5 / 12 = by(compute)
    k1: atn(1 / 5) + atn(1 / 5) == atn(5 / 12) = by(s1, e1)
    m1: 2 * atn(1 / 5) == atn(5 / 12) = by(linarith, k1)
    h2: abs((5 / 12) * (5 / 12)) < 1 = by(compute)
    s2: atn(5 / 12) + atn(5 / 12) == atn(((5 / 12) + (5 / 12)) / (1 - (5 / 12) * (5 / 12))) = by(L.atn_add_small, h2)
    e2: ((5 / 12) + (5 / 12)) / (1 - (5 / 12) * (5 / 12)) == 120 / 119 = by(compute)
    k2: atn(5 / 12) + atn(5 / 12) == atn(120 / 119) = by(s2, e2)
    m2: 4 * atn(1 / 5) == atn(120 / 119) = by(linarith, k2, m1)
    g3: atn(-(1 / 239)) == -(atn(1 / 239)) = by(L.atn_neg)
    h4: abs((120 / 119) * (-(1 / 239))) < 1 = by(compute)
    s4: atn(120 / 119) + atn(-(1 / 239)) == atn(((120 / 119) + (-(1 / 239))) / (1 - (120 / 119) * (-(1 / 239)))) = by(L.atn_add_small, h4)
    e4: ((120 / 119) + (-(1 / 239))) / (1 - (120 / 119) * (-(1 / 239))) == 1 = by(compute)
    k4: atn(120 / 119) + atn(-(1 / 239)) == atn(1) = by(s4, e4)
    one: atn(1) == pi / 4 = L.atn_1
    assert 4 * atn(1 / 5) - atn(1 / 239) == pi / 4, by(linarith, m2, g3, k4, one)


@theorem(theory="transcendentals")
def mathin_euler():
    show(5 * atn(1 / 7) + 2 * atn(3 / 79) == pi / 4)
    h1: abs((1 / 7) * (1 / 7)) < 1 = by(compute)
    s1: atn(1 / 7) + atn(1 / 7) == atn(((1 / 7) + (1 / 7)) / (1 - (1 / 7) * (1 / 7))) = by(L.atn_add_small, h1)
    e1: ((1 / 7) + (1 / 7)) / (1 - (1 / 7) * (1 / 7)) == 7 / 24 = by(compute)
    k1: atn(1 / 7) + atn(1 / 7) == atn(7 / 24) = by(s1, e1)
    m1: 2 * atn(1 / 7) == atn(7 / 24) = by(linarith, k1)
    h2: abs((7 / 24) * (7 / 24)) < 1 = by(compute)
    s2: atn(7 / 24) + atn(7 / 24) == atn(((7 / 24) + (7 / 24)) / (1 - (7 / 24) * (7 / 24))) = by(L.atn_add_small, h2)
    e2: ((7 / 24) + (7 / 24)) / (1 - (7 / 24) * (7 / 24)) == 336 / 527 = by(compute)
    k2: atn(7 / 24) + atn(7 / 24) == atn(336 / 527) = by(s2, e2)
    m2: 4 * atn(1 / 7) == atn(336 / 527) = by(linarith, k2, m1)
    h3: abs((336 / 527) * (1 / 7)) < 1 = by(compute)
    s3: atn(336 / 527) + atn(1 / 7) == atn(((336 / 527) + (1 / 7)) / (1 - (336 / 527) * (1 / 7))) = by(L.atn_add_small, h3)
    e3: ((336 / 527) + (1 / 7)) / (1 - (336 / 527) * (1 / 7)) == 2879 / 3353 = by(compute)
    k3: atn(336 / 527) + atn(1 / 7) == atn(2879 / 3353) = by(s3, e3)
    m3: 5 * atn(1 / 7) == atn(2879 / 3353) = by(linarith, k3, m2)
    h4: abs((3 / 79) * (3 / 79)) < 1 = by(compute)
    s4: atn(3 / 79) + atn(3 / 79) == atn(((3 / 79) + (3 / 79)) / (1 - (3 / 79) * (3 / 79))) = by(L.atn_add_small, h4)
    e4: ((3 / 79) + (3 / 79)) / (1 - (3 / 79) * (3 / 79)) == 237 / 3116 = by(compute)
    k4: atn(3 / 79) + atn(3 / 79) == atn(237 / 3116) = by(s4, e4)
    m4: 2 * atn(3 / 79) == atn(237 / 3116) = by(linarith, k4)
    h5: abs((2879 / 3353) * (237 / 3116)) < 1 = by(compute)
    s5: atn(2879 / 3353) + atn(237 / 3116) == atn(((2879 / 3353) + (237 / 3116)) / (1 - (2879 / 3353) * (237 / 3116))) = by(L.atn_add_small, h5)
    e5: ((2879 / 3353) + (237 / 3116)) / (1 - (2879 / 3353) * (237 / 3116)) == 1 = by(compute)
    k5: atn(2879 / 3353) + atn(237 / 3116) == atn(1) = by(s5, e5)
    one: atn(1) == pi / 4 = L.atn_1
    assert 5 * atn(1 / 7) + 2 * atn(3 / 79) == pi / 4, by(linarith, m3, m4, k5, one)


@theorem(theory="transcendentals")
def mathin_gauss():
    show(12 * atn(1 / 18) + 8 * atn(1 / 57) - 5 * atn(1 / 239) == pi / 4)
    h1: abs((1 / 18) * (1 / 18)) < 1 = by(compute)
    s1: atn(1 / 18) + atn(1 / 18) == atn(((1 / 18) + (1 / 18)) / (1 - (1 / 18) * (1 / 18))) = by(L.atn_add_small, h1)
    e1: ((1 / 18) + (1 / 18)) / (1 - (1 / 18) * (1 / 18)) == 36 / 323 = by(compute)
    k1: atn(1 / 18) + atn(1 / 18) == atn(36 / 323) = by(s1, e1)
    m1: 2 * atn(1 / 18) == atn(36 / 323) = by(linarith, k1)
    h2: abs((36 / 323) * (1 / 18)) < 1 = by(compute)
    s2: atn(36 / 323) + atn(1 / 18) == atn(((36 / 323) + (1 / 18)) / (1 - (36 / 323) * (1 / 18))) = by(L.atn_add_small, h2)
    e2: ((36 / 323) + (1 / 18)) / (1 - (36 / 323) * (1 / 18)) == 971 / 5778 = by(compute)
    k2: atn(36 / 323) + atn(1 / 18) == atn(971 / 5778) = by(s2, e2)
    m2: 3 * atn(1 / 18) == atn(971 / 5778) = by(linarith, k2, m1)
    h3: abs((1 / 57) * (1 / 57)) < 1 = by(compute)
    s3: atn(1 / 57) + atn(1 / 57) == atn(((1 / 57) + (1 / 57)) / (1 - (1 / 57) * (1 / 57))) = by(L.atn_add_small, h3)
    e3: ((1 / 57) + (1 / 57)) / (1 - (1 / 57) * (1 / 57)) == 57 / 1624 = by(compute)
    k3: atn(1 / 57) + atn(1 / 57) == atn(57 / 1624) = by(s3, e3)
    m3: 2 * atn(1 / 57) == atn(57 / 1624) = by(linarith, k3)
    h4: abs((971 / 5778) * (57 / 1624)) < 1 = by(compute)
    s4: atn(971 / 5778) + atn(57 / 1624) == atn(((971 / 5778) + (57 / 1624)) / (1 - (971 / 5778) * (57 / 1624))) = by(L.atn_add_small, h4)
    e4: ((971 / 5778) + (57 / 1624)) / (1 - (971 / 5778) * (57 / 1624)) == 122 / 597 = by(compute)
    k4: atn(971 / 5778) + atn(57 / 1624) == atn(122 / 597) = by(s4, e4)
    h5: abs((122 / 597) * (-(1 / 239))) < 1 = by(compute)
    s5: atn(122 / 597) + atn(-(1 / 239)) == atn(((122 / 597) + (-(1 / 239))) / (1 - (122 / 597) * (-(1 / 239)))) = by(L.atn_add_small, h5)
    e5: ((122 / 597) + (-(1 / 239))) / (1 - (122 / 597) * (-(1 / 239))) == 1 / 5 = by(compute)
    k5: atn(122 / 597) + atn(-(1 / 239)) == atn(1 / 5) = by(s5, e5)
    g: atn(-(1 / 239)) == -(atn(1 / 239)) = by(L.atn_neg)
    base: 3 * atn(1 / 18) + 2 * atn(1 / 57) - atn(1 / 239) == atn(1 / 5) = by(linarith, m2, m3, k4, k5, g)
    m: 4 * atn(1 / 5) - atn(1 / 239) == pi / 4 = L.mathin
    assert 12 * atn(1 / 18) + 8 * atn(1 / 57) - 5 * atn(1 / 239) == pi / 4, by(linarith, base, m)


@theorem(theory="transcendentals")
def atn_add(x: real, y: real):
    given(h=abs(atn(x) + atn(y)) < pi / 2)
    show(atn(x) + atn(y) == atn((x + y) / (1 - x * y)))
    bx: abs(atn(x)) < pi / 2 = L.atn_bound
    bw: abs(atn(y)) < pi / 2 = L.atn_bound
    xl: -(pi / 2) < atn(x) = by(arith, bx)
    xu: atn(x) < pi / 2 = by(arith, bx)
    yl: -(pi / 2) < atn(y) = by(arith, bw)
    yu: atn(y) < pi / 2 = by(arith, bw)
    cl: -(pi / 2) < atn(x) + atn(y) = by(arith, h)
    cu: atn(x) + atn(y) < pi / 2 = by(arith, h)
    px: 0 < cos(atn(x)) = by(L.cos_pos_pi, xl, xu)
    py: 0 < cos(atn(y)) = by(L.cos_pos_pi, yl, yu)
    pc: 0 < cos(atn(x) + atn(y)) = by(L.cos_pos_pi, cl, cu)
    nx: not (cos(atn(x)) == 0) = by(linarith, px)
    ny: not (cos(atn(y)) == 0) = by(linarith, py)
    nc: not (cos(atn(x) + atn(y)) == 0) = by(linarith, pc)
    t: tan(atn(x) + atn(y)) == (tan(atn(x)) + tan(atn(y))) / (1 - tan(atn(x)) * tan(atn(y))) = by(L.tan_add, nx, ny, nc)
    tx: tan(atn(x)) == x = L.atn_tan
    ty: tan(atn(y)) == y = L.atn_tan
    t2: tan(atn(x) + atn(y)) == (x + y) / (1 - x * y) = by(t, tx, ty)
    r: atn(tan(atn(x) + atn(y))) == atn(x) + atn(y) = by(L.tan_atn, cl, cu)
    assert atn(x) + atn(y) == atn((x + y) / (1 - x * y)), by(r, t2)


@theorem(theory="transcendentals")
def sin_cos_eq(x: real, y: real):
    show((sin(y) == sin(x) and cos(y) == cos(x)) == any(integer(n) & (y == x + 2 * n * pi) for n in real))
    se: (sin(y) == sin(-x)) == any(integer(n) & ((y == -x + 2 * n * pi) | (y == -(-x) + (2 * n + 1) * pi)) for n in real) = L.sin_eq
    s2: (sin(y) == sin(x)) == any(integer(n) & ((y == x + 2 * n * pi) | (y == -x + (2 * n + 1) * pi)) for n in real) = L.sin_eq
    ce: (cos(y) == cos(x)) == any(integer(n) & ((y == x + 2 * n * pi) | (y == -x + 2 * n * pi)) for n in real) = L.cos_eq
    if sin(y) == sin(x) and cos(y) == cos(x):
        s1: sin(y) == sin(x) = auto
        c1: cos(y) == cos(x) = auto
        ex: any(integer(n) & ((y == x + 2 * n * pi) | (y == -x + 2 * n * pi)) for n in real) = by(auto, ce, c1)
        n = choose(ex)
        i: integer(n) = auto
        cases: (y == x + 2 * n * pi) | (y == -x + 2 * n * pi) = auto
        if y == x + 2 * n * pi:
            eq: y == x + 2 * n * pi
            both: integer(n) & (y == x + 2 * n * pi) = by(i, eq)
            assert any(integer(k) & (y == x + 2 * k * pi) for k in real), by(witness=n)
        if y == -x + 2 * n * pi:
            eq: y == -x + 2 * n * pi
            dj: (y == -x + 2 * n * pi) | (y == -(-x) + (2 * n + 1) * pi) = by(auto, eq)
            w: integer(n) & ((y == -x + 2 * n * pi) | (y == -(-x) + (2 * n + 1) * pi)) = by(auto, i, dj)
            ww: any(integer(m) & ((y == -x + 2 * m * pi) | (y == -(-x) + (2 * m + 1) * pi)) for m in real) = by(witness=n)
            sn: sin(y) == sin(-x) = by(auto, se, ww)
            ng: sin(-x) == -(sin(x)) = L.sin_neg
            sz: sin(x) == 0 = by(linarith, sn, ng, s1)
            zz: (sin(x) == 0) == any(integer(m) & (x == m * pi) for m in real) = L.sin_eq_0
            ex2: any(integer(m) & (x == m * pi) for m in real) = by(auto, zz, sz)
            m = choose(ex2)
            j: integer(m) = auto
            xm: x == m * pi = auto
            d: integer(n - m) = by(L.integer_sub, i, j)
            e2: y == x + 2 * (n - m) * pi = by(nlinarith, eq, xm)
            both: integer(n - m) & (y == x + 2 * (n - m) * pi) = by(d, e2)
            assert any(integer(k) & (y == x + 2 * k * pi) for k in real), by(witness=n - m)
        a1: implies(y == x + 2 * n * pi, any(integer(k) & (y == x + 2 * k * pi) for k in real)) = auto
        a2: implies(y == -x + 2 * n * pi, any(integer(k) & (y == x + 2 * k * pi) for k in real)) = auto
        assert any(integer(k) & (y == x + 2 * k * pi) for k in real), by(auto, cases, a1, a2)
    if any(integer(n) & (y == x + 2 * n * pi) for n in real):
        ex: any(integer(n) & (y == x + 2 * n * pi) for n in real)
        n = choose(ex)
        i: integer(n) = auto
        eq: y == x + 2 * n * pi = auto
        da: (y == x + 2 * n * pi) | (y == -x + (2 * n + 1) * pi) = by(auto, eq)
        a: integer(n) & ((y == x + 2 * n * pi) | (y == -x + (2 * n + 1) * pi)) = by(auto, i, da)
        aa: any(integer(m) & ((y == x + 2 * m * pi) | (y == -x + (2 * m + 1) * pi)) for m in real) = by(witness=n)
        db: (y == x + 2 * n * pi) | (y == -x + 2 * n * pi) = by(auto, eq)
        b: integer(n) & ((y == x + 2 * n * pi) | (y == -x + 2 * n * pi)) = by(auto, i, db)
        bb: any(integer(m) & ((y == x + 2 * m * pi) | (y == -x + 2 * m * pi)) for m in real) = by(witness=n)
        s1: sin(y) == sin(x) = by(auto, s2, aa)
        c1: cos(y) == cos(x) = by(auto, ce, bb)
        assert sin(y) == sin(x) and cos(y) == cos(x), by(s1, c1)
    return L.iffI


@theorem(theory="transcendentals")
def sin_cos_inj(x: real, y: real):
    given(hs=sin(x) == sin(y), hc=cos(x) == cos(y), h=abs(x - y) < 2 * pi)
    show(x == y)
    q: (sin(x) == sin(y) and cos(x) == cos(y)) == any(integer(n) & (x == y + 2 * n * pi) for n in real) = L.sin_cos_eq
    both: sin(x) == sin(y) and cos(x) == cos(y) = by(hs, hc)
    ex: any(integer(n) & (x == y + 2 * n * pi) for n in real) = by(q, both)
    n = choose(ex)
    i: integer(n) = auto
    eq: x == y + 2 * n * pi = auto
    pp: 0 < pi = L.pi_pos
    if not (n == 0):
        nz: not (n == 0)
        big: 1 <= abs(n) = by(L.real_abs_integer_lemma, i, nz)
        a1: 1 * (2 * pi) <= abs(n) * (2 * pi) = by(nlinarith, big, pp)
        a2: abs(n * (2 * pi)) == abs(n) * abs(2 * pi) = by(L.real_abs_mul)
        a3: abs(2 * pi) == 2 * pi = by(arith, pp)
        a4: n * (2 * pi) == x - y = by(nlinarith, eq)
        a5: abs(x - y) == abs(n) * (2 * pi) = by(a2, a3, a4)
        assert False, by(linarith, a1, a5, h)
    zz: n == 0 = auto
    assert x == y, by(nlinarith, eq, zz)


NEW += [
    ("real_cauchy_hadamard_radius_uniform_derivative", {
        "name": "exp_strict_tangent", "ty": "thm", "vars": {"z": "real"},
        "prop": "¬(z = 0) ⟶ 1 + z < exp z"}),
    ("exp_strict_tangent", {
        "name": "exp_convex_comb", "ty": "thm",
        "vars": {"x": "real", "y": "real", "u": "real", "v": "real"},
        "prop": "0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ exp (u * x + v * y) ≤ u * exp x + v * exp y"}),
    ("exp_convex_comb", {
        "name": "log_concave_comb", "ty": "thm",
        "vars": {"x": "real", "y": "real", "u": "real", "v": "real"},
        "prop": "0 < x ⟶ 0 < y ⟶ 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ "
                "0 < u * x + v * y ∧ u * log x + v * log y ≤ log (u * x + v * y)"}),
    ("log_concave_comb", {
        "name": "rpow_bernoulli", "ty": "thm", "vars": {"t": "real", "z": "real"},
        "prop": "1 ≤ t ⟶ 0 ≤ z ⟶ 1 + t * (z - 1) ≤ z ^ t"}),
    ("rpow_bernoulli", {
        "name": "rpow_le_exp_tangent", "ty": "thm",
        "vars": {"x": "real", "a": "real", "m": "real"},
        "prop": "0 ≤ x ⟶ 0 ≤ a ⟶ 0 < m ⟶ x ^ a ≤ exp (a * (log m + x / m - 1))"}),
    ("rpow_le_exp_tangent", {
        "name": "real_product_le_induct", "ty": "thm",
        "vars": {"f": "'a ⇒ real", "g": "'a ⇒ real", "s": "'a set"},
        "prop": "finite s ⟶ (∀x. x ∈ s ⟶ 0 ≤ f x ∧ f x ≤ g x) ⟶ "
                "0 ≤ product s f ∧ product s f ≤ product s g"}),
]


@theorem(theory="transcendentals")
def exp_strict_tangent(z: real):
    given(h=not (z == 0))
    show(1 + z < exp(z))
    if -2 < z:
        a: 1 + z / 2 <= exp(z / 2) = by(L.real_exp_le_x)
        nz: not (z / 2 == 0) = by(arith, h)
        sq: 0 < (z / 2) * (z / 2) = by(L.real_lt_square, nz)
        b0: 0 <= 1 + z / 2 = by(arith)
        c: (1 + z / 2) * (1 + z / 2) <= exp(z / 2) * exp(z / 2) = by(L.real_le_mul2, b0, a)
        d: exp(z / 2 + z / 2) == exp(z / 2) * exp(z / 2) = by(L.real_exp_add)
        e: z / 2 + z / 2 == z = by(arith)
        d2: exp(z) == exp(z / 2) * exp(z / 2) = by(d, e)
        f: (1 + z / 2) * (1 + z / 2) == 1 + z + (z / 2) * (z / 2) = by(ring)
        assert 1 + z < exp(z), by(linarith, c, d2, f, sq)
    if not (-2 < z):
        nl: not (-2 < z)
        p: 0 < exp(z) = by(L.real_exp_pos_lt)
        assert 1 + z < exp(z), by(linarith, p, nl)
    assert 1 + z < exp(z), by(auto)


@theorem(theory="transcendentals")
def exp_convex_comb(x: real, y: real, u: real, v: real):
    given(hu=0 <= u, hv=0 <= v, h=u + v == 1)
    show(exp(u * x + v * y) <= u * exp(x) + v * exp(y))
    w = u * x + v * y
    a: 1 + (x - w) <= exp(x - w) = by(L.real_exp_le_x)
    b: 1 + (y - w) <= exp(y - w) = by(L.real_exp_le_x)
    p: 0 <= exp(w) = by(L.real_exp_pos_le)
    a2: exp(w) * (1 + (x - w)) <= exp(w) * exp(x - w) = by(L.real_le_lmul, p, a)
    b2: exp(w) * (1 + (y - w)) <= exp(w) * exp(y - w) = by(L.real_le_lmul, p, b)
    a3: exp(w + (x - w)) == exp(w) * exp(x - w) = by(L.real_exp_add)
    b3: exp(w + (y - w)) == exp(w) * exp(y - w) = by(L.real_exp_add)
    a4: w + (x - w) == x = by(ring)
    b4: w + (y - w) == y = by(ring)
    a5: exp(w) * (1 + (x - w)) <= exp(x) = by(a2, a3, a4)
    b5: exp(w) * (1 + (y - w)) <= exp(y) = by(b2, b3, b4)
    a6: u * (exp(w) * (1 + (x - w))) <= u * exp(x) = by(L.real_le_lmul, hu, a5)
    b6: v * (exp(w) * (1 + (y - w))) <= v * exp(y) = by(L.real_le_lmul, hv, b5)
    s: u * (exp(w) * (1 + (x - w))) + v * (exp(w) * (1 + (y - w))) == exp(w) * ((u + v) * (1 - w) + (u * x + v * y)) = by(ring)
    t0: (u + v) * (1 - w) == 1 * (1 - w) = by(h)
    t1: 1 * (1 - w) + (u * x + v * y) == 1 = by(ring)
    t: (u + v) * (1 - w) + (u * x + v * y) == 1 = by(t0, t1)
    r: exp(w) * 1 == exp(w) = by(ring)
    s2: exp(w) * ((u + v) * (1 - w) + (u * x + v * y)) == exp(w) * 1 = by(t)
    assert exp(u * x + v * y) <= u * exp(x) + v * exp(y), by(linarith, a6, b6, s, s2, r)


@theorem(theory="transcendentals")
def log_concave_comb(x: real, y: real, u: real, v: real):
    given(hx=0 < x, hy=0 < y, hu=0 <= u, hv=0 <= v, h=u + v == 1)
    show(0 < u * x + v * y and u * log(x) + v * log(y) <= log(u * x + v * y))
    e1: exp(u * log(x) + v * log(y)) <= u * exp(log(x)) + v * exp(log(y)) = by(L.exp_convex_comb, hu, hv, h)
    lx: exp(log(x)) == x = by(L.exp_log, hx)
    ly: exp(log(y)) == y = by(L.exp_log, hy)
    e2: exp(u * log(x) + v * log(y)) <= u * x + v * y = by(e1, lx, ly)
    p: 0 < exp(u * log(x) + v * log(y)) = by(L.real_exp_pos_lt)
    w: 0 < u * x + v * y = by(linarith, e2, p)
    lw: exp(log(u * x + v * y)) == u * x + v * y = by(L.exp_log, w)
    e3: exp(u * log(x) + v * log(y)) <= exp(log(u * x + v * y)) = by(e2, lw)
    mo: (exp(u * log(x) + v * log(y)) <= exp(log(u * x + v * y))) == (u * log(x) + v * log(y) <= log(u * x + v * y)) = L.real_exp_mono_le
    r: u * log(x) + v * log(y) <= log(u * x + v * y) = by(auto, mo, e3)
    assert 0 < u * x + v * y and u * log(x) + v * log(y) <= log(u * x + v * y), by(w, r)


@theorem(theory="transcendentals")
def rpow_bernoulli(t: real, z: real):
    given(ht=1 <= t, hz=0 <= z)
    show(1 + t * (z - 1) <= power(z, t))
    Y = 1 + t * (z - 1)
    pos: 0 <= power(z, t) = by(L.rpow_pos_le, hz)
    if Y <= 0:
        yn: Y <= 0
        assert 1 + t * (z - 1) <= power(z, t), by(linarith, pos, yn)
    if not (Y <= 0):
        yp: 0 < Y = by(linarith)
        tp: 0 < t = by(linarith, ht)
        l = real_inverse(t)
        lp: 0 < l = by(L.real_lt_inv, tp)
        nz: not (t == 0) = by(linarith, tp)
        ti: real_inverse(t) * t == 1 = by(L.real_mul_linv, nz)
        l1: l <= 1 = by(nlinarith, ti, lp, ht)
        a: 0 <= l = by(linarith, lp)
        b: 0 <= 1 - l = by(linarith, l1)
        c: l + (1 - l) == 1 = by(ring)
        e1: exp(l * log(Y) + (1 - l) * 0) <= l * exp(log(Y)) + (1 - l) * exp(0) = by(L.exp_convex_comb, a, b, c)
        ly: exp(log(Y)) == Y = by(L.exp_log, yp)
        e0: exp(0) == 1 = L.real_exp_0
        a0: l * log(Y) + (1 - l) * 0 == l * log(Y) = by(ring)
        r0: (1 - l) * 1 == 1 - l = by(ring)
        e2: exp(l * log(Y)) <= l * Y + (1 - l) = by(e1, ly, e0, a0, r0)
        r1: l * Y + (1 - l) == (l * t) * (z - 1) + 1 = by(ring)
        lt: l * t == 1 = by(ti)
        r2: 1 * (z - 1) + 1 == z = by(ring)
        lz: l * Y + (1 - l) == z = by(r1, lt, r2)
        e3: exp(l * log(Y)) <= z = by(linarith, e2, lz)
        q: 0 <= exp(l * log(Y)) = by(L.real_exp_pos_le)
        t0: 0 <= t = by(linarith, ht)
        m: power(exp(l * log(Y)), t) <= power(z, t) = by(L.rpow_le2, q, e3, t0)
        n: power(exp(l * log(Y)), t) == exp(l * log(Y) * t) = by(L.rpow_exp)
        k0: l * log(Y) * t == (l * t) * log(Y) = by(ring)
        k1: 1 * log(Y) == log(Y) = by(ring)
        k: l * log(Y) * t == log(Y) = by(k0, lt, k1)
        o: exp(l * log(Y) * t) == Y = by(k, ly)
        assert 1 + t * (z - 1) <= power(z, t), by(m, n, o)
    assert 1 + t * (z - 1) <= power(z, t), by(auto)


@theorem(theory="transcendentals")
def rpow_le_exp_tangent(x: real, a: real, m: real):
    given(hx=0 <= x, ha=0 <= a, hm=0 < m)
    show(power(x, a) <= exp(a * (log(m) + x / m - 1)))
    p: 0 < exp(a * (log(m) + x / m - 1)) = by(L.real_exp_pos_lt)
    if x == 0:
        xz: x == 0
        if a == 0:
            az: a == 0
            r0: power(x, a) == power(x, real(0)) = by(az)
            r1: power(x, real(0)) == 1 = L.rpow_0
            r: power(x, a) == 1 = by(r0, r1)
            s: a * (log(m) + x / m - 1) == 0 = by(nlinarith, az)
            e0: exp(0) == 1 = L.real_exp_0
            s2: exp(a * (log(m) + x / m - 1)) == exp(0) = by(s)
            assert power(x, a) <= exp(a * (log(m) + x / m - 1)), by(linarith, r, s2, e0)
        if not (a == 0):
            az: not (a == 0)
            r: power(x, a) == 0 = by(L.rpow_eq_0, xz, az)
            assert power(x, a) <= exp(a * (log(m) + x / m - 1)), by(linarith, r, p)
        assert power(x, a) <= exp(a * (log(m) + x / m - 1)), by(auto)
    if not (x == 0):
        xn: not (x == 0)
        xp: 0 < x = by(arith, hx, xn)
        q: 0 < x / m = by(L.real_lt_div, xp, hm)
        l1: 1 + log(x / m) <= exp(log(x / m)) = by(L.real_exp_le_x)
        l2: exp(log(x / m)) == x / m = by(L.exp_log, q)
        l3: log(x / m) == log(x) - log(m) = by(L.log_div, xp, hm)
        l4: log(x) <= log(m) + x / m - 1 = by(linarith, l1, l2, l3)
        l5: a * log(x) <= a * (log(m) + x / m - 1) = by(L.real_le_lmul, ha, l4)
        mo: (exp(a * log(x)) <= exp(a * (log(m) + x / m - 1))) == (a * log(x) <= a * (log(m) + x / m - 1)) = L.real_exp_mono_le
        l6: exp(a * log(x)) <= exp(a * (log(m) + x / m - 1)) = by(auto, mo, l5)
        v: power(x, a) == exp(a * log(x)) = by((L.real_real_power_def, L.if_P))
        assert power(x, a) <= exp(a * (log(m) + x / m - 1)), by(v, l6)
    assert power(x, a) <= exp(a * (log(m) + x / m - 1)), by(auto)


@theorem(theory="transcendentals")
def real_product_le_induct(f: Fn[a, real], g: Fn[a, real], s: Set[a]):
    given(hs=finite(s), h=all(implies(x in s, 0 <= f(x) and f(x) <= g(x)) for x in a))
    show(0 <= product(s, f) and product(s, f) <= product(s, g))
    e1: product(Set[a](), f) == 1 = L.product_empty
    e2: product(Set[a](), g) == 1 = L.product_empty
    b1: 0 <= product(Set[a](), f) = by(arith, e1)
    b2: product(Set[a](), f) <= product(Set[a](), g) = by(arith, e1, e2)
    base: implies(all(implies(x in Set[a](), 0 <= f(x) and f(x) <= g(x)) for x in a), 0 <= product(Set[a](), f) and product(Set[a](), f) <= product(Set[a](), g)) = by(auto, b1, b2)
    for y in a:
        for r in type(s):
            if finite(r):
                if implies(all(implies(x in r, 0 <= f(x) and f(x) <= g(x)) for x in a), 0 <= product(r, f) and product(r, f) <= product(r, g)):
                    if all(implies(x in insert(y, r), 0 <= f(x) and f(x) <= g(x)) for x in a):
                        for x in a:
                            if x in r:
                                dj: x == y or x in r = auto
                                xi: x in insert(y, r) = by(L.member_insert, dj)
                                q: 0 <= f(x) and f(x) <= g(x) = auto
                        sub: all(implies(x in r, 0 <= f(x) and f(x) <= g(x)) for x in a) = by(auto)
                        ih: 0 <= product(r, f) and product(r, f) <= product(r, g) = auto
                        if y in r:
                            yr: y in r
                            j1: product(insert(y, r), f) == IF(y in r, product(r, f), f(y) * product(r, f)) = by(L.product_insert)
                            e1: IF(y in r, product(r, f), f(y) * product(r, f)) == product(r, f) = by(L.if_P, yr)
                            i1: product(insert(y, r), f) == product(r, f) = by(j1, e1)
                            j2: product(insert(y, r), g) == IF(y in r, product(r, g), g(y) * product(r, g)) = by(L.product_insert)
                            e2: IF(y in r, product(r, g), g(y) * product(r, g)) == product(r, g) = by(L.if_P, yr)
                            i2: product(insert(y, r), g) == product(r, g) = by(j2, e2)
                            assert 0 <= product(insert(y, r), f) and product(insert(y, r), f) <= product(insert(y, r), g), by(i1, i2, ih)
                        if not (y in r):
                            yn: not (y in r)
                            j1: product(insert(y, r), f) == IF(y in r, product(r, f), f(y) * product(r, f)) = by(L.product_insert)
                            e1: IF(y in r, product(r, f), f(y) * product(r, f)) == f(y) * product(r, f) = by(L.if_not_P, yn)
                            i1: product(insert(y, r), f) == f(y) * product(r, f) = by(j1, e1)
                            j2: product(insert(y, r), g) == IF(y in r, product(r, g), g(y) * product(r, g)) = by(L.product_insert)
                            e2: IF(y in r, product(r, g), g(y) * product(r, g)) == g(y) * product(r, g) = by(L.if_not_P, yn)
                            i2: product(insert(y, r), g) == g(y) * product(r, g) = by(j2, e2)
                            dj: y == y or y in r = auto
                            yi: y in insert(y, r) = by(L.member_insert, dj)
                            fy: 0 <= f(y) and f(y) <= g(y) = auto
                            f0: 0 <= f(y) = by(fy)
                            fg: f(y) <= g(y) = by(fy)
                            p0: 0 <= product(r, f) = by(ih)
                            pg: product(r, f) <= product(r, g) = by(ih)
                            m1: 0 <= f(y) * product(r, f) = by(L.real_le_mul, f0, p0)
                            m2: f(y) * product(r, f) <= g(y) * product(r, g) = by(L.real_le_mul2, f0, fg, p0, pg)
                            assert 0 <= product(insert(y, r), f) and product(insert(y, r), f) <= product(insert(y, r), g), by(i1, i2, m1, m2)
    all_: implies(all(implies(x in s, 0 <= f(x) and f(x) <= g(x)) for x in a), 0 <= product(s, f) and product(s, f) <= product(s, g)) = induct(L.finite_induct_strong, s)
    assert 0 <= product(s, f) and product(s, f) <= product(s, g), by(all_, h)


@theorem(theory="transcendentals")
def real_convex_on_exp(s: Set[real]):
    show(real_convex_on(exp, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        assert exp(u * x + v * y) <= u * exp(x) + v * exp(y), by(L.exp_convex_comb)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, exp(u * x + v * y) <= u * exp(x) + v * exp(y)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_convex_on(exp, s), by(L.real_convex_on_def, a)


@theorem(theory="transcendentals")
def real_convex_on_log(s: Set[real]):
    given(hs=s <= {x for x in real if 0 < x})
    show(real_convex_on(lambda x: -(log(x)), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xm: x in {x for x in real if 0 < x} = L.subsetE(hs)
                                        ym: y in {x for x in real if 0 < x} = L.subsetE(hs)
                                        xp: 0 < x = by(L.member_collect, xm)
                                        yp: 0 < y = by(L.member_collect, ym)
                                        c: 0 < u * x + v * y and u * log(x) + v * log(y) <= log(u * x + v * y) = by(L.log_concave_comb)
                                        c2: u * log(x) + v * log(y) <= log(u * x + v * y) = by(c)
                                        k: u * -(log(x)) + v * -(log(y)) == -(u * log(x) + v * log(y)) = by(ring)
                                        assert -(log(u * x + v * y)) <= u * -(log(x)) + v * -(log(y)), by(linarith, c2, k)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, -(log(u * x + v * y)) <= u * -(log(x)) + v * -(log(y))))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_convex_on(lambda x: -(log(x)), s), by(L.real_convex_on_def, a)


@theorem(theory="transcendentals")
def real_convex_on_rpow(s: Set[real], t: real):
    given(hs=s <= {x for x in real if 0 <= x}, ht=1 <= t)
    show(real_convex_on(lambda x: power(x, t), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xm: x in {x for x in real if 0 <= x} = L.subsetE(hs)
                                        ym: y in {x for x in real if 0 <= x} = L.subsetE(hs)
                                        xp: 0 <= x = by(L.member_collect, xm)
                                        yp: 0 <= y = by(L.member_collect, ym)
                                        w = u * x + v * y
                                        u0: 0 <= u
                                        v0: 0 <= v
                                        h: u + v == 1
                                        ux: 0 <= u * x = by(L.real_le_mul, u0, xp)
                                        vy: 0 <= v * y = by(L.real_le_mul, v0, yp)
                                        w0: 0 <= w = by(linarith, ux, vy)
                                        px: 0 <= power(x, t) = by(L.rpow_pos_le, xp)
                                        py: 0 <= power(y, t) = by(L.rpow_pos_le, yp)
                                        pux: 0 <= u * power(x, t) = by(L.real_le_mul, u0, px)
                                        pvy: 0 <= v * power(y, t) = by(L.real_le_mul, v0, py)
                                        if w == 0:
                                            wz: w == 0
                                            tz: not (t == 0) = by(linarith, ht)
                                            pz: power(w, t) == 0 = by(L.rpow_eq_0, wz, tz)
                                            assert power(w, t) <= u * power(x, t) + v * power(y, t), by(linarith, pz, pux, pvy)
                                        if not (w == 0):
                                            wn: not (w == 0)
                                            wp: 0 < w = by(arith, w0, wn)
                                            xq: x / w >= 0 = by(L.real_ge_divide, xp, wp)
                                            yq: y / w >= 0 = by(L.real_ge_divide, yp, wp)
                                            xq0: 0 <= x / w = by(linarith, xq)
                                            yq0: 0 <= y / w = by(linarith, yq)
                                            bx: 1 + t * (x / w - 1) <= power(x / w, t) = by(L.rpow_bernoulli, ht, xq0)
                                            by2: 1 + t * (y / w - 1) <= power(y / w, t) = by(L.rpow_bernoulli, ht, yq0)
                                            pw: 0 <= power(w, t) = by(L.rpow_pos_le, w0)
                                            mx: power(w, t) * (1 + t * (x / w - 1)) <= power(w, t) * power(x / w, t) = by(L.real_le_lmul, pw, bx)
                                            my: power(w, t) * (1 + t * (y / w - 1)) <= power(w, t) * power(y / w, t) = by(L.real_le_lmul, pw, by2)
                                            wne: not (w == 0) = by(linarith, wp)
                                            ex: w * (x / w) == x = by(L.real_div_lmul, wne)
                                            ey: w * (y / w) == y = by(L.real_div_lmul, wne)
                                            qx: power(w * (x / w), t) == power(w, t) * power(x / w, t) = by(L.rpow_mul)
                                            qy: power(w * (y / w), t) == power(w, t) * power(y / w, t) = by(L.rpow_mul)
                                            mx2: power(w, t) * (1 + t * (x / w - 1)) <= power(x, t) = by(mx, qx, ex)
                                            my2: power(w, t) * (1 + t * (y / w - 1)) <= power(y, t) = by(my, qy, ey)
                                            au: u * (power(w, t) * (1 + t * (x / w - 1))) <= u * power(x, t) = by(L.real_le_lmul, u0, mx2)
                                            av: v * (power(w, t) * (1 + t * (y / w - 1))) <= v * power(y, t) = by(L.real_le_lmul, v0, my2)
                                            sm: u * (power(w, t) * (1 + t * (x / w - 1))) + v * (power(w, t) * (1 + t * (y / w - 1))) == power(w, t) * ((u + v) * (1 - t) + t * ((u * (x / w)) + (v * (y / w)))) = by(ring)
                                            iw: real_inverse(w) * w == 1 = by(L.real_mul_linv, wne)
                                            dx: x / w == x * real_inverse(w) = by(L.real_divide_def)
                                            dy: y / w == y * real_inverse(w) = by(L.real_divide_def)
                                            c1: u * (x * real_inverse(w)) + v * (y * real_inverse(w)) == real_inverse(w) * w = by(ring)
                                            one: u * (x / w) + v * (y / w) == 1 = by(dx, dy, c1, iw)
                                            fa: (u + v) * (1 - t) == 1 * (1 - t) = by(h)
                                            fb: t * ((u * (x / w)) + (v * (y / w))) == t * 1 = by(one)
                                            fc: 1 * (1 - t) + t * 1 == 1 = by(ring)
                                            fin: (u + v) * (1 - t) + t * ((u * (x / w)) + (v * (y / w))) == 1 = by(fa, fb, fc)
                                            f9: power(w, t) * ((u + v) * (1 - t) + t * ((u * (x / w)) + (v * (y / w)))) == power(w, t) * 1 = by(fin)
                                            r1: power(w, t) * 1 == power(w, t) = by(ring)
                                            assert power(w, t) <= u * power(x, t) + v * power(y, t), by(linarith, au, av, sm, f9, r1)
                                        assert power(u * x + v * y, t) <= u * power(x, t) + v * power(y, t), by(auto)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, power(u * x + v * y, t) <= u * power(x, t) + v * power(y, t)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_convex_on(lambda x: power(x, t), s), by(L.real_convex_on_def, a)


@theorem(theory="transcendentals")
def real_convex_on_rpow_neg(s: Set[real], t: real):
    given(hs=s <= {x for x in real if 0 < x}, ht=t <= 0)
    show(real_convex_on(lambda x: power(x, t), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        xm: x in {x for x in real if 0 < x} = L.subsetE(hs)
                                        ym: y in {x for x in real if 0 < x} = L.subsetE(hs)
                                        xp: 0 < x = by(L.member_collect, xm)
                                        yp: 0 < y = by(L.member_collect, ym)
                                        c: 0 < u * x + v * y and u * log(x) + v * log(y) <= log(u * x + v * y) = by(L.log_concave_comb)
                                        wp: 0 < u * x + v * y = by(c)
                                        cl: u * log(x) + v * log(y) <= log(u * x + v * y) = by(c)
                                        nt: 0 <= -t = by(linarith, ht)
                                        m: -t * (u * log(x) + v * log(y)) <= -t * log(u * x + v * y) = by(L.real_le_lmul, nt, cl)
                                        k: u * (t * log(x)) + v * (t * log(y)) == -(-t * (u * log(x) + v * log(y))) = by(ring)
                                        k2: t * log(u * x + v * y) == -(-t * log(u * x + v * y)) = by(ring)
                                        le: t * log(u * x + v * y) <= u * (t * log(x)) + v * (t * log(y)) = by(linarith, m, k, k2)
                                        mo: (exp(t * log(u * x + v * y)) <= exp(u * (t * log(x)) + v * (t * log(y)))) == (t * log(u * x + v * y) <= u * (t * log(x)) + v * (t * log(y))) = L.real_exp_mono_le
                                        e1: exp(t * log(u * x + v * y)) <= exp(u * (t * log(x)) + v * (t * log(y))) = by(auto, mo, le)
                                        e2: exp(u * (t * log(x)) + v * (t * log(y))) <= u * exp(t * log(x)) + v * exp(t * log(y)) = by(L.exp_convex_comb)
                                        vx: power(x, t) == exp(t * log(x)) = by((L.real_real_power_def, L.if_P))
                                        vy: power(y, t) == exp(t * log(y)) = by((L.real_real_power_def, L.if_P))
                                        vw: power(u * x + v * y, t) == exp(t * log(u * x + v * y)) = by((L.real_real_power_def, L.if_P))
                                        e3: u * exp(t * log(x)) + v * exp(t * log(y)) == u * power(x, t) + v * power(y, t) = by(vx, vy)
                                        assert power(u * x + v * y, t) <= u * power(x, t) + v * power(y, t), by(linarith, e1, e2, e3, vw)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, power(u * x + v * y, t) <= u * power(x, t) + v * power(y, t)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_convex_on(lambda x: power(x, t), s), by(L.real_convex_on_def, a)


@theorem(theory="transcendentals")
def real_convex_on_rpow_integer(s: Set[real], t: real):
    given(hs=s <= {x for x in real if 0 < x}, ht=integer(t))
    show(real_convex_on(lambda x: power(x, t), s))
    if t <= 0:
        a: t <= 0
        assert real_convex_on(lambda x: power(x, t), s), by(L.real_convex_on_rpow_neg, hs, a)
    if not (t <= 0):
        nz: not (t == 0) = by(linarith)
        big: 1 <= abs(t) = by(L.real_abs_integer_lemma, ht, nz)
        np: not (t <= 0)
        tp: 0 < t = by(linarith, np)
        t1: 1 <= t = by(arith, big, tp)
        for x in real:
            if x in s:
                xm: x in {x for x in real if 0 < x} = L.subsetE(hs)
                xp: 0 < x = by(L.member_collect, xm)
                xq: 0 <= x = by(linarith, xp)
                ym: x in {x for x in real if 0 <= x} = by(L.member_collect, xq)
        sb: all(implies(x in s, x in {x for x in real if 0 <= x}) for x in real) = by(auto)
        hs2: s <= {x for x in real if 0 <= x} = by(L.subsetI, sb)
        assert real_convex_on(lambda x: power(x, t), s), by(L.real_convex_on_rpow, hs2, t1)
    assert real_convex_on(lambda x: power(x, t), s), by(auto)


NEW += [
    ("real_product_le_induct", {
        "name": "real_product_factor_induct", "ty": "thm",
        "vars": {"f": "'a ⇒ real", "g": "'a ⇒ real", "h": "'a ⇒ real", "s": "'a set"},
        "prop": "finite s ⟶ (∀x. x ∈ s ⟶ h x = f x * g x) ⟶ "
                "product s h = product s f * product s g"}),
    ("real_product_factor_induct", {
        "name": "real_product_zero", "ty": "thm",
        "vars": {"f": "'a ⇒ real", "s": "'a set", "i": "'a"},
        "prop": "finite s ⟶ i ∈ s ⟶ f i = 0 ⟶ product s f = 0"}),
]


@theorem(theory="transcendentals")
def real_product_factor_induct(f: Fn[a, real], g: Fn[a, real], h: Fn[a, real], s: Set[a]):
    given(hs=finite(s), hh=all(implies(x in s, h(x) == f(x) * g(x)) for x in a))
    show(product(s, h) == product(s, f) * product(s, g))
    e1: product(Set[a](), f) == 1 = L.product_empty
    e2: product(Set[a](), g) == 1 = L.product_empty
    e3: product(Set[a](), h) == 1 = L.product_empty
    m1: real(1) * 1 == 1 = by(ring)
    b1: product(Set[a](), h) == product(Set[a](), f) * product(Set[a](), g) = by(e1, e2, e3, m1)
    base: implies(all(implies(x in Set[a](), h(x) == f(x) * g(x)) for x in a), product(Set[a](), h) == product(Set[a](), f) * product(Set[a](), g)) = by(auto, b1)
    for y in a:
        for r in type(s):
            if finite(r):
                if implies(all(implies(x in r, h(x) == f(x) * g(x)) for x in a), product(r, h) == product(r, f) * product(r, g)):
                    if all(implies(x in insert(y, r), h(x) == f(x) * g(x)) for x in a):
                        for x in a:
                            if x in r:
                                dj: x == y or x in r = auto
                                xi: x in insert(y, r) = by(L.member_insert, dj)
                                q: h(x) == f(x) * g(x) = auto
                        sub: all(implies(x in r, h(x) == f(x) * g(x)) for x in a) = by(auto)
                        ih: product(r, h) == product(r, f) * product(r, g) = auto
                        if y in r:
                            yr: y in r
                            jf: product(insert(y, r), f) == IF(y in r, product(r, f), f(y) * product(r, f)) = by(L.product_insert)
                            jg: product(insert(y, r), g) == IF(y in r, product(r, g), g(y) * product(r, g)) = by(L.product_insert)
                            jh: product(insert(y, r), h) == IF(y in r, product(r, h), h(y) * product(r, h)) = by(L.product_insert)
                            ef: IF(y in r, product(r, f), f(y) * product(r, f)) == product(r, f) = by(L.if_P, yr)
                            eg: IF(y in r, product(r, g), g(y) * product(r, g)) == product(r, g) = by(L.if_P, yr)
                            eh: IF(y in r, product(r, h), h(y) * product(r, h)) == product(r, h) = by(L.if_P, yr)
                            i1: product(insert(y, r), f) == product(r, f) = by(jf, ef)
                            i2: product(insert(y, r), g) == product(r, g) = by(jg, eg)
                            i3: product(insert(y, r), h) == product(r, h) = by(jh, eh)
                            assert product(insert(y, r), h) == product(insert(y, r), f) * product(insert(y, r), g), by(i1, i2, i3, ih)
                        if not (y in r):
                            yn: not (y in r)
                            jf: product(insert(y, r), f) == IF(y in r, product(r, f), f(y) * product(r, f)) = by(L.product_insert)
                            jg: product(insert(y, r), g) == IF(y in r, product(r, g), g(y) * product(r, g)) = by(L.product_insert)
                            jh: product(insert(y, r), h) == IF(y in r, product(r, h), h(y) * product(r, h)) = by(L.product_insert)
                            ef: IF(y in r, product(r, f), f(y) * product(r, f)) == f(y) * product(r, f) = by(L.if_not_P, yn)
                            eg: IF(y in r, product(r, g), g(y) * product(r, g)) == g(y) * product(r, g) = by(L.if_not_P, yn)
                            eh: IF(y in r, product(r, h), h(y) * product(r, h)) == h(y) * product(r, h) = by(L.if_not_P, yn)
                            i1: product(insert(y, r), f) == f(y) * product(r, f) = by(jf, ef)
                            i2: product(insert(y, r), g) == g(y) * product(r, g) = by(jg, eg)
                            i3: product(insert(y, r), h) == h(y) * product(r, h) = by(jh, eh)
                            dj: y == y or y in r = auto
                            yi: y in insert(y, r) = by(L.member_insert, dj)
                            hy: h(y) == f(y) * g(y) = auto
                            k: product(insert(y, r), h) == (f(y) * g(y)) * (product(r, f) * product(r, g)) = by(i3, hy, ih)
                            m: (f(y) * g(y)) * (product(r, f) * product(r, g)) == (f(y) * product(r, f)) * (g(y) * product(r, g)) = by(ring)
                            assert product(insert(y, r), h) == product(insert(y, r), f) * product(insert(y, r), g), by(k, m, i1, i2)
    all_: implies(all(implies(x in s, h(x) == f(x) * g(x)) for x in a), product(s, h) == product(s, f) * product(s, g)) = induct(L.finite_induct_strong, s)
    assert product(s, h) == product(s, f) * product(s, g), by(all_, hh)


@theorem(theory="transcendentals")
def real_product_zero(f: Fn[a, real], s: Set[a], i: a):
    given(hs=finite(s), hi=i in s, hz=f(i) == 0)
    show(product(s, f) == 0)
    r = delete(s, i)
    fr: finite(delete(s, i)) = by(L.finite_delete, hs)
    j: product(insert(i, delete(s, i)), f) == IF(i in delete(s, i), product(delete(s, i), f), f(i) * product(delete(s, i), f)) = by(L.product_insert, fr)
    md: (i in delete(s, i)) == (not (i == i) and i in s) = L.member_delete
    nin: not (i in delete(s, i)) = by(auto, md)
    e: IF(i in delete(s, i), product(delete(s, i), f), f(i) * product(delete(s, i), f)) == f(i) * product(delete(s, i), f) = by(L.if_not_P, nin)
    z9: f(i) * product(delete(s, i), f) == 0 * product(delete(s, i), f) = by(hz)
    z8: 0 * product(delete(s, i), f) == 0 = by(ring)
    z: f(i) * product(delete(s, i), f) == 0 = by(z9, z8)
    ins: insert(i, delete(s, i)) == s = by(L.insert_delete, hi)
    k: product(insert(i, delete(s, i)), f) == 0 = by(j, e, z)
    assert product(s, f) == 0, by(k, ins)


@theorem(theory="transcendentals")
def agm_gen(a: Fn[a, real], x: Fn[a, real], k: Set[a]):
    given(hk=finite(k), hs=sum(k, a) == 1, h=all(implies(i in k, 0 <= a(i) and 0 <= x(i)) for i in a))
    show(product(k, lambda i: power(x(i), a(i))) <= sum(k, lambda i: a(i) * x(i)))
    m = sum(k, lambda i: a(i) * x(i))
    for i in a:
        if i in k:
            q: 0 <= a(i) and 0 <= x(i) = by(h)
            ai: 0 <= a(i) = by(q)
            xi: 0 <= x(i) = by(q)
            assert 0 <= a(i) * x(i), by(L.real_le_mul, ai, xi)
    nn: all(implies(i in k, 0 <= a(i) * x(i)) for i in a) = by(auto)
    m0: 0 <= sum(k, lambda i: a(i) * x(i)) = by(L.sum_pos_le, nn)
    for i in a:
        if i in k:
            q: 0 <= a(i) and 0 <= x(i) = by(h)
            xi: 0 <= x(i) = by(q)
            assert 0 <= power(x(i), a(i)), by(L.rpow_pos_le, xi)
    pn: all(implies(i in k, 0 <= power(x(i), a(i))) for i in a) = by(auto)
    if m == 0:
        mz: sum(k, lambda i: a(i) * x(i)) == 0
        if all(implies(i in k, a(i) == 0) for i in a):
            az: all(implies(i in k, a(i) == 0) for i in a)
            sz: sum(k, a) == 0 = by(L.sum_eq_0, az)
            assert False, by(arith, sz, hs)
        if not any(i in k and not (a(i) == 0) for i in a):
            none: not any(i in k and not (a(i) == 0) for i in a)
            for i in a:
                if i in k:
                    if not (a(i) == 0):
                        w: i in k and not (a(i) == 0) = auto
                        e: any(j in k and not (a(j) == 0) for j in a) = by(witness=i)
                        assert False, by(auto, e, none)
                    assert a(i) == 0, by(auto)
            az: all(implies(i in k, a(i) == 0) for i in a) = by(auto)
            sz: sum(k, a) == 0 = by(L.sum_eq_0, az)
            assert False, by(arith, sz, hs)
        ex: any(i in k and not (a(i) == 0) for i in a) = by(auto)
        i = choose(ex)
        ik: i in k = auto
        ane: not (a(i) == 0) = auto
        each: all(implies(j in k, a(j) * x(j) == 0) for j in a) = by(L.sum_pos_eq_0, hk, nn, mz)
        z: a(i) * x(i) == 0 = by(each, ik)
        xz: x(i) == 0 = by(auto, z, ane, L.real_entire)
        pz: power(x(i), a(i)) == 0 = by(L.rpow_eq_0, xz, ane)
        prz: product(k, lambda j: power(x(j), a(j))) == 0 = by(L.real_product_zero, hk, ik, pz)
        assert product(k, lambda i: power(x(i), a(i))) <= sum(k, lambda i: a(i) * x(i)), by(linarith, prz, mz)
    if not (m == 0):
        mn: not (sum(k, lambda i: a(i) * x(i)) == 0)
        mp: 0 < m = by(arith, m0, mn)
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= x(i) = by(h)
                ai: 0 <= a(i) = by(q)
                xi: 0 <= x(i) = by(q)
                t: power(x(i), a(i)) <= exp(a(i) * (log(m) + x(i) / m - 1)) = by(L.rpow_le_exp_tangent, xi, ai, mp)
                p: 0 <= power(x(i), a(i)) = by(L.rpow_pos_le, xi)
                assert 0 <= power(x(i), a(i)) and power(x(i), a(i)) <= exp(a(i) * (log(m) + x(i) / m - 1)), by(p, t)
        both: all(implies(i in k, 0 <= power(x(i), a(i)) and power(x(i), a(i)) <= exp(a(i) * (log(m) + x(i) / m - 1))) for i in a) = by(auto)
        pr: 0 <= product(k, lambda i: power(x(i), a(i))) and product(k, lambda i: power(x(i), a(i))) <= product(k, lambda i: exp(a(i) * (log(m) + x(i) / m - 1))) = by(L.real_product_le_induct, hk, both)
        es: exp(sum(k, lambda i: a(i) * (log(m) + x(i) / m - 1))) == product(k, lambda i: exp(a(i) * (log(m) + x(i) / m - 1))) = by(L.real_exp_sum, hk)
        for i in a:
            if i in k:
                dm: x(i) / m == x(i) * real_inverse(m) = by(L.real_divide_def)
                e0: a(i) * (log(m) + x(i) * real_inverse(m) - 1) == (log(m) - 1) * a(i) + real_inverse(m) * (a(i) * x(i)) = by(ring)
                assert a(i) * (log(m) + x(i) / m - 1) == (log(m) - 1) * a(i) + real_inverse(m) * (a(i) * x(i)), by(dm, e0)
        cg: all(implies(i in k, a(i) * (log(m) + x(i) / m - 1) == (log(m) - 1) * a(i) + real_inverse(m) * (a(i) * x(i))) for i in a) = by(auto)
        s1: sum(k, lambda i: a(i) * (log(m) + x(i) / m - 1)) == sum(k, lambda i: (log(m) - 1) * a(i) + real_inverse(m) * (a(i) * x(i))) = by(L.sum_eq, cg)
        s2: sum(k, lambda i: (log(m) - 1) * a(i) + real_inverse(m) * (a(i) * x(i))) == sum(k, lambda i: (log(m) - 1) * a(i)) + sum(k, lambda i: real_inverse(m) * (a(i) * x(i))) = by(L.sum_add, hk)
        s3: sum(k, lambda i: (log(m) - 1) * a(i)) == (log(m) - 1) * sum(k, a) = by(L.sum_lmul)
        s4: sum(k, lambda i: real_inverse(m) * (a(i) * x(i))) == real_inverse(m) * sum(k, lambda i: a(i) * x(i)) = by(L.sum_lmul)
        mne: not (m == 0) = by(linarith, mp)
        inv: real_inverse(m) * m == 1 = by(L.real_mul_linv, mne)
        s5: (log(m) - 1) * sum(k, a) == (log(m) - 1) * 1 = by(hs)
        r: (log(m) - 1) * 1 == log(m) - 1 = by(ring)
        tot: sum(k, lambda i: a(i) * (log(m) + x(i) / m - 1)) == log(m) = by(linarith, s1, s2, s3, s4, s5, r, inv)
        el: exp(log(m)) == m = by(L.exp_log, mp)
        le: product(k, lambda i: power(x(i), a(i))) <= product(k, lambda i: exp(a(i) * (log(m) + x(i) / m - 1))) = by(pr)
        eq: product(k, lambda i: exp(a(i) * (log(m) + x(i) / m - 1))) == m = by(es, tot, el)
        assert product(k, lambda i: power(x(i), a(i))) <= sum(k, lambda i: a(i) * x(i)), by(linarith, le, eq)
    assert product(k, lambda i: power(x(i), a(i))) <= sum(k, lambda i: a(i) * x(i)), by(auto)


@theorem(theory="transcendentals")
def agm_rpow(x: Fn[a, real], k: Set[a], n: nat):
    given(hk=has_size(k, n), hn=not (n == 0), h=all(implies(i in k, 0 <= x(i)) for i in a))
    show(product(k, lambda i: power(x(i), 1 / real(n))) <= sum(k, lambda i: x(i) / real(n)))
    c: finite(k) and card(k) == n = by(L.has_size_def, hk)
    fk: finite(k) = by(c)
    ck: card(k) == n = by(c)
    nr: 0 < real(n) = by(auto, hn)
    ne: not (real(n) == 0) = by(linarith, nr)
    s0: sum(k, lambda i: 1 / real(n)) == real(card(k)) * (1 / real(n)) = by(L.sum_const, fk)
    s8: real(card(k)) * (1 / real(n)) == real(n) * (1 / real(n)) = by(ck)
    s9: real(n) * (1 / real(n)) == 1 = by(L.real_div_lmul, ne)
    s1: real(card(k)) * (1 / real(n)) == 1 = by(s8, s9)
    hs: sum(k, lambda i: 1 / real(n)) == 1 = by(s0, s1)
    d0: 0 <= 1 / real(n) = by(auto, nr)
    for i in a:
        if i in k:
            xi: 0 <= x(i) = by(h)
            assert 0 <= 1 / real(n) and 0 <= x(i), by(d0, xi)
    both: all(implies(i in k, 0 <= 1 / real(n) and 0 <= x(i)) for i in a) = by(auto)
    g: product(k, lambda i: power(x(i), 1 / real(n))) <= sum(k, lambda i: 1 / real(n) * x(i)) = by(L.agm_gen, fk, hs, both)
    for i in a:
        if i in k:
            d1: 1 / real(n) == 1 * real_inverse(real(n)) = by(L.real_divide_def)
            d2: x(i) / real(n) == x(i) * real_inverse(real(n)) = by(L.real_divide_def)
            d3: (1 * real_inverse(real(n))) * x(i) == x(i) * real_inverse(real(n)) = by(ring)
            assert 1 / real(n) * x(i) == x(i) / real(n), by(d1, d2, d3)
    cg: all(implies(i in k, 1 / real(n) * x(i) == x(i) / real(n)) for i in a) = by(auto)
    s2: sum(k, lambda i: 1 / real(n) * x(i)) == sum(k, lambda i: x(i) / real(n)) = by(L.sum_eq, cg)
    assert product(k, lambda i: power(x(i), 1 / real(n))) <= sum(k, lambda i: x(i) / real(n)), by(linarith, g, s2)


@theorem(theory="transcendentals")
def agm_boot(x: Fn[a, real], k: Set[a], n: nat):
    given(hk=has_size(k, n), hn=not (n == 0), h=all(implies(i in k, 0 <= x(i)) for i in a))
    show(root(n, product(k, x)) <= sum(k, x) / real(n))
    c: finite(k) and card(k) == n = by(L.has_size_def, hk)
    fk: finite(k) = by(c)
    nr: 0 < real(n) = by(auto, hn)
    ne: not (real(n) == 0) = by(linarith, nr)
    r1: root(n, product(k, x)) == product(k, lambda i: root(n, x(i))) = by(L.root_product, fk)
    for i in a:
        if i in k:
            xi: 0 <= x(i) = by(h)
            d: (0 <= x(i)) | odd(n) = by(auto, xi)
            rr: root(n, x(i)) == power(x(i), real_inverse(real(n))) = by(L.real_root_rpow, hn, d)
            i9: 1 / real(n) == 1 * real_inverse(real(n)) = by(L.real_divide_def)
            i8: 1 * real_inverse(real(n)) == real_inverse(real(n)) = by(ring)
            iv: real_inverse(real(n)) == 1 / real(n) = by(i9, i8)
            pp: 0 <= power(x(i), 1 / real(n)) = by(L.rpow_pos_le, xi)
            eqr: root(n, x(i)) == power(x(i), 1 / real(n)) = by(rr, iv)
            assert root(n, x(i)) == power(x(i), 1 / real(n)), by(eqr)
    cg: all(implies(i in k, root(n, x(i)) == power(x(i), 1 / real(n))) for i in a) = by(auto)
    for i in a:
        if i in k:
            q: root(n, x(i)) == power(x(i), 1 / real(n)) = by(cg)
            xi: 0 <= x(i) = by(h)
            pp: 0 <= power(x(i), 1 / real(n)) = by(L.rpow_pos_le, xi)
            assert 0 <= root(n, x(i)) and root(n, x(i)) <= power(x(i), 1 / real(n)), by(linarith, q, pp)
    b1: all(implies(i in k, 0 <= root(n, x(i)) and root(n, x(i)) <= power(x(i), 1 / real(n))) for i in a) = by(auto)
    pr: 0 <= product(k, lambda i: root(n, x(i))) and product(k, lambda i: root(n, x(i))) <= product(k, lambda i: power(x(i), 1 / real(n))) = by(L.real_product_le_induct, fk, b1)
    p1: product(k, lambda i: root(n, x(i))) <= product(k, lambda i: power(x(i), 1 / real(n))) = by(pr)
    ar: product(k, lambda i: power(x(i), 1 / real(n))) <= sum(k, lambda i: x(i) / real(n)) = by(L.agm_rpow, hk, hn, h)
    for i in a:
        if i in k:
            assert x(i) / real(n) == x(i) * real_inverse(real(n)), by(L.real_divide_def)
    dv: all(implies(i in k, x(i) / real(n) == x(i) * real_inverse(real(n))) for i in a) = by(auto)
    s1: sum(k, lambda i: x(i) / real(n)) == sum(k, lambda i: x(i) * real_inverse(real(n))) = by(L.sum_eq, dv)
    s2: sum(k, lambda i: x(i) * real_inverse(real(n))) == sum(k, x) * real_inverse(real(n)) = by(L.sum_rmul)
    s3: sum(k, x) / real(n) == sum(k, x) * real_inverse(real(n)) = by(L.real_divide_def)
    assert root(n, product(k, x)) <= sum(k, x) / real(n), by(linarith, r1, p1, ar, s1, s2, s3)


@theorem(theory="transcendentals")
def agm_2(x: real, y: real, u: real, v: real):
    given(hx=0 <= x, hy=0 <= y, hu=0 <= u, hv=0 <= v, h=u + v == 1)
    show(power(x, u) * power(y, v) <= u * x + v * y)
    m = u * x + v * y
    ux: 0 <= u * x = by(L.real_le_mul, hu, hx)
    vy: 0 <= v * y = by(L.real_le_mul, hv, hy)
    if m == 0:
        mz: u * x + v * y == 0
        a0: u * x == 0 = by(linarith, ux, vy, mz)
        b0: v * y == 0 = by(linarith, ux, vy, mz)
        e1: (u == 0) | (x == 0) = by(L.real_entire, a0)
        e2: (v == 0) | (y == 0) = by(L.real_entire, b0)
        nz: not (u == 0 and v == 0) = by(arith, h)
        r1: implies(x == 0 and not (u == 0), power(x, u) == 0) = by(auto, L.rpow_eq_0)
        r2: implies(y == 0 and not (v == 0), power(y, v) == 0) = by(auto, L.rpow_eq_0)
        pz: (power(x, u) == 0) | (power(y, v) == 0) = by(auto, e1, e2, nz, r1, r2)
        zz: power(x, u) * power(y, v) == 0 = by(auto, pz, L.real_entire)
        assert power(x, u) * power(y, v) <= u * x + v * y, by(linarith, zz, mz)
    if not (m == 0):
        mn: not (u * x + v * y == 0)
        mp: 0 < m = by(arith, ux, vy, mn)
        t1: power(x, u) <= exp(u * (log(m) + x / m - 1)) = by(L.rpow_le_exp_tangent, hx, hu, mp)
        t2: power(y, v) <= exp(v * (log(m) + y / m - 1)) = by(L.rpow_le_exp_tangent, hy, hv, mp)
        p1: 0 <= power(x, u) = by(L.rpow_pos_le, hx)
        p2: 0 <= power(y, v) = by(L.rpow_pos_le, hy)
        pr: power(x, u) * power(y, v) <= exp(u * (log(m) + x / m - 1)) * exp(v * (log(m) + y / m - 1)) = by(L.real_le_mul2, p1, t1, p2, t2)
        ad: exp(u * (log(m) + x / m - 1) + v * (log(m) + y / m - 1)) == exp(u * (log(m) + x / m - 1)) * exp(v * (log(m) + y / m - 1)) = by(L.real_exp_add)
        mne: not (m == 0) = by(linarith, mp)
        im: real_inverse(m) * m == 1 = by(L.real_mul_linv, mne)
        dx: x / m == x * real_inverse(m) = by(L.real_divide_def)
        dy: y / m == y * real_inverse(m) = by(L.real_divide_def)
        c1: u * (log(m) + x * real_inverse(m) - 1) + v * (log(m) + y * real_inverse(m) - 1) == (u + v) * (log(m) - 1) + real_inverse(m) * m = by(ring)
        c2: u * (log(m) + x / m - 1) + v * (log(m) + y / m - 1) == (u + v) * (log(m) - 1) + 1 = by(dx, dy, c1, im)
        c3: (u + v) * (log(m) - 1) == 1 * (log(m) - 1) = by(h)
        c4: 1 * (log(m) - 1) + 1 == log(m) = by(ring)
        ex: u * (log(m) + x / m - 1) + v * (log(m) + y / m - 1) == log(m) = by(linarith, c2, c3, c4)
        el: exp(log(m)) == m = by(L.exp_log, mp)
        fin: exp(u * (log(m) + x / m - 1)) * exp(v * (log(m) + y / m - 1)) == m = by(ad, ex, el)
        assert power(x, u) * power(y, v) <= u * x + v * y, by(linarith, pr, fin)
    assert power(x, u) * power(y, v) <= u * x + v * y, by(auto)


@theorem(theory="transcendentals")
def young_inequality(x: real, y: real, u: real, v: real):
    given(hx=0 <= x, hy=0 <= y, hu=0 < u, hv=0 < v, h=real_inverse(u) + real_inverse(v) == 1)
    show(x * y <= power(x, u) / u + power(y, v) / v)
    iu: 0 < real_inverse(u) = by(L.real_lt_inv, hu)
    iv: 0 < real_inverse(v) = by(L.real_lt_inv, hv)
    iu0: 0 <= real_inverse(u) = by(linarith, iu)
    iv0: 0 <= real_inverse(v) = by(linarith, iv)
    u0: 0 <= u = by(linarith, hu)
    v0: 0 <= v = by(linarith, hv)
    X0: 0 <= power(x, u) = by(L.rpow_pos_le, hx)
    Y0: 0 <= power(y, v) = by(L.rpow_pos_le, hy)
    g: power(power(x, u), real_inverse(u)) * power(power(y, v), real_inverse(v)) <= real_inverse(u) * power(x, u) + real_inverse(v) * power(y, v) = by(L.agm_2, X0, Y0, iu0, iv0, h)
    un: not (u == 0) = by(linarith, hu)
    vn: not (v == 0) = by(linarith, hv)
    a1: power(power(x, u), real_inverse(u)) == power(x, u * real_inverse(u)) = by(L.rpow_rpow, hx)
    a0: real_inverse(u) * u == 1 = by(L.real_mul_linv, un)
    a9: u * real_inverse(u) == real_inverse(u) * u = by(ring)
    a2: u * real_inverse(u) == 1 = by(a9, a0)
    a3: power(x, real(1)) == x = by(L.rpow_1)
    a4: power(power(x, u), real_inverse(u)) == x = by(a1, a2, a3)
    b1: power(power(y, v), real_inverse(v)) == power(y, v * real_inverse(v)) = by(L.rpow_rpow, hy)
    b0: real_inverse(v) * v == 1 = by(L.real_mul_linv, vn)
    b9: v * real_inverse(v) == real_inverse(v) * v = by(ring)
    b2: v * real_inverse(v) == 1 = by(b9, b0)
    b3: power(y, real(1)) == y = by(L.rpow_1)
    b4: power(power(y, v), real_inverse(v)) == y = by(b1, b2, b3)
    d1a: power(x, u) / u == power(x, u) * real_inverse(u) = by(L.real_divide_def)
    d1b: power(x, u) * real_inverse(u) == real_inverse(u) * power(x, u) = by(ring)
    d1: power(x, u) / u == real_inverse(u) * power(x, u) = by(d1a, d1b)
    d2a: power(y, v) / v == power(y, v) * real_inverse(v) = by(L.real_divide_def)
    d2b: power(y, v) * real_inverse(v) == real_inverse(v) * power(y, v) = by(ring)
    d2: power(y, v) / v == real_inverse(v) * power(y, v) = by(d2a, d2b)
    g2: x * y <= real_inverse(u) * power(x, u) + real_inverse(v) * power(y, v) = by(g, a4, b4)
    assert x * y <= power(x, u) / u + power(y, v) / v, by(linarith, g2, d1, d2)


@theorem(theory="transcendentals")
def hoelder(a: Fn[a, real], k: Set[a], x: Fn[a, real], y: Fn[a, real]):
    given(hk=finite(k), hs=sum(k, a) == 1, h=all(implies(i in k, 0 <= a(i) and 0 <= x(i) and 0 <= y(i)) for i in a))
    show(product(k, lambda i: power(x(i), a(i))) + product(k, lambda i: power(y(i), a(i))) <= product(k, lambda i: power(x(i) + y(i), a(i))))
    for i in a:
        if i in k:
            q: 0 <= a(i) and 0 <= x(i) and 0 <= y(i) = by(h)
            xi: 0 <= x(i) = by(q)
            yi: 0 <= y(i) = by(q)
            sm: 0 <= x(i) + y(i) = by(linarith, xi, yi)
            assert 0 <= power(x(i) + y(i), a(i)), by(L.rpow_pos_le, sm)
    pn: all(implies(i in k, 0 <= power(x(i) + y(i), a(i))) for i in a) = by(auto)
    P0: 0 <= product(k, lambda i: power(x(i) + y(i), a(i))) = by(L.product_pos_le, hk, pn)
    if any(i in k and x(i) + y(i) == 0 and not (a(i) == 0) for i in a):
        ex: any(i in k and x(i) + y(i) == 0 and not (a(i) == 0) for i in a)
        i = choose(ex)
        ik: i in k = auto
        sz: x(i) + y(i) == 0 = auto
        ane: not (a(i) == 0) = auto
        q: 0 <= a(i) and 0 <= x(i) and 0 <= y(i) = by(h, ik)
        xi: 0 <= x(i) = by(q)
        yi: 0 <= y(i) = by(q)
        xz: x(i) == 0 = by(linarith, sz, xi, yi)
        yz: y(i) == 0 = by(linarith, sz, xi, yi)
        px: power(x(i), a(i)) == 0 = by(L.rpow_eq_0, xz, ane)
        py: power(y(i), a(i)) == 0 = by(L.rpow_eq_0, yz, ane)
        zx: product(k, lambda j: power(x(j), a(j))) == 0 = by(L.real_product_zero, hk, ik, px)
        zy: product(k, lambda j: power(y(j), a(j))) == 0 = by(L.real_product_zero, hk, ik, py)
        assert product(k, lambda i: power(x(i), a(i))) + product(k, lambda i: power(y(i), a(i))) <= product(k, lambda i: power(x(i) + y(i), a(i))), by(linarith, zx, zy, P0)
    if not any(i in k and x(i) + y(i) == 0 and not (a(i) == 0) for i in a):
        none: not any(i in k and x(i) + y(i) == 0 and not (a(i) == 0) for i in a)
        X = lambda i: IF(x(i) + y(i) == 0, 0, x(i) / (x(i) + y(i)))
        Y = lambda i: IF(x(i) + y(i) == 0, 0, y(i) / (x(i) + y(i)))
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= x(i) and 0 <= y(i) = by(h)
                ai: 0 <= a(i) = by(q)
                xi: 0 <= x(i) = by(q)
                yi: 0 <= y(i) = by(q)
                if x(i) + y(i) == 0:
                    sz: x(i) + y(i) == 0
                    xz: x(i) == 0 = by(linarith, sz, xi, yi)
                    yz: y(i) == 0 = by(linarith, sz, xi, yi)
                    X1: IF(x(i) + y(i) == 0, 0, x(i) / (x(i) + y(i))) == 0 = by(L.if_P, sz)
                    Y1: IF(x(i) + y(i) == 0, 0, y(i) / (x(i) + y(i))) == 0 = by(L.if_P, sz)
                    if not (a(i) == 0):
                        both: i in k and x(i) + y(i) == 0 and not (a(i) == 0) = auto
                        e: any(j in k and x(j) + y(j) == 0 and not (a(j) == 0) for j in a) = by(witness=i)
                        assert False, by(auto, e, none)
                    az: a(i) == 0 = auto
                    w9: a(i) * X(i) == 0 * X(i) = by(az)
                    w8: a(i) * Y(i) == 0 * Y(i) = by(az)
                    r9: 0 * X(i) == 0 = by(ring)
                    r8: 0 * Y(i) == 0 = by(ring)
                    w1: a(i) * X(i) + a(i) * Y(i) == a(i) = by(linarith, w9, w8, r9, r8, az)
                    X0: 0 <= X(i) = by(linarith, X1)
                    Y0: 0 <= Y(i) = by(linarith, Y1)
                    sx9: (x(i) + y(i)) * X(i) == 0 * X(i) = by(sz)
                    sx8: 0 * X(i) == 0 = by(ring)
                    fx: x(i) == (x(i) + y(i)) * X(i) = by(linarith, xz, sx9, sx8)
                    sy9: (x(i) + y(i)) * Y(i) == 0 * Y(i) = by(sz)
                    sy8: 0 * Y(i) == 0 = by(ring)
                    fy: y(i) == (x(i) + y(i)) * Y(i) = by(linarith, yz, sy9, sy8)
                    assert 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and x(i) == (x(i) + y(i)) * X(i) and y(i) == (x(i) + y(i)) * Y(i), by(auto, X0, Y0, w1, fx, fy)
                if not (x(i) + y(i) == 0):
                    nz: not (x(i) + y(i) == 0)
                    sp: 0 < x(i) + y(i) = by(arith, xi, yi, nz)
                    X1: IF(x(i) + y(i) == 0, 0, x(i) / (x(i) + y(i))) == x(i) / (x(i) + y(i)) = by(L.if_not_P, nz)
                    Y1: IF(x(i) + y(i) == 0, 0, y(i) / (x(i) + y(i))) == y(i) / (x(i) + y(i)) = by(L.if_not_P, nz)
                    gx: x(i) / (x(i) + y(i)) >= 0 = by(L.real_ge_divide, xi, sp)
                    gy: y(i) / (x(i) + y(i)) >= 0 = by(L.real_ge_divide, yi, sp)
                    X0: 0 <= X(i) = by(linarith, X1, gx)
                    Y0: 0 <= Y(i) = by(linarith, Y1, gy)
                    il: real_inverse(x(i) + y(i)) * (x(i) + y(i)) == 1 = by(L.real_mul_linv, nz)
                    qx: x(i) / (x(i) + y(i)) == x(i) * real_inverse(x(i) + y(i)) = by(L.real_divide_def)
                    qy: y(i) / (x(i) + y(i)) == y(i) * real_inverse(x(i) + y(i)) = by(L.real_divide_def)
                    qc: x(i) * real_inverse(x(i) + y(i)) + y(i) * real_inverse(x(i) + y(i)) == real_inverse(x(i) + y(i)) * (x(i) + y(i)) = by(ring)
                    one: x(i) / (x(i) + y(i)) + y(i) / (x(i) + y(i)) == 1 = by(qx, qy, qc, il)
                    d0: a(i) * (x(i) / (x(i) + y(i))) + a(i) * (y(i) / (x(i) + y(i))) == a(i) * (x(i) / (x(i) + y(i)) + y(i) / (x(i) + y(i))) = by(ring)
                    d1: a(i) * (x(i) / (x(i) + y(i)) + y(i) / (x(i) + y(i))) == a(i) * 1 = by(one)
                    d2: a(i) * 1 == a(i) = by(ring)
                    w1: a(i) * X(i) + a(i) * Y(i) == a(i) = by(X1, Y1, d0, d1, d2)
                    cx: (x(i) + y(i)) * (x(i) / (x(i) + y(i))) == x(i) = by(L.real_div_lmul, nz)
                    cy: (x(i) + y(i)) * (y(i) / (x(i) + y(i))) == y(i) = by(L.real_div_lmul, nz)
                    fx: x(i) == (x(i) + y(i)) * X(i) = by(X1, cx)
                    fy: y(i) == (x(i) + y(i)) * Y(i) = by(Y1, cy)
                    assert 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and x(i) == (x(i) + y(i)) * X(i) and y(i) == (x(i) + y(i)) * Y(i), by(auto, X0, Y0, w1, fx, fy)
                assert 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and x(i) == (x(i) + y(i)) * X(i) and y(i) == (x(i) + y(i)) * Y(i), by(auto)
        allq: all(implies(i in k, 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and x(i) == (x(i) + y(i)) * X(i) and y(i) == (x(i) + y(i)) * Y(i)) for i in a) = by(auto)
        for i in a:
            if i in k:
                q: 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and x(i) == (x(i) + y(i)) * X(i) and y(i) == (x(i) + y(i)) * Y(i) = by(allq)
                hq: 0 <= a(i) and 0 <= x(i) and 0 <= y(i) = by(h)
                ai: 0 <= a(i) = by(hq)
                X0: 0 <= X(i) = by(q)
                Y0: 0 <= Y(i) = by(q)
                fx: x(i) == (x(i) + y(i)) * X(i) = by(q)
                fy: y(i) == (x(i) + y(i)) * Y(i) = by(q)
                gx: 0 <= a(i) and 0 <= X(i) = by(auto, ai, X0)
                gy: 0 <= a(i) and 0 <= Y(i) = by(auto, ai, Y0)
                m1: power((x(i) + y(i)) * X(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) = by(L.rpow_mul)
                m2: power((x(i) + y(i)) * Y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(L.rpow_mul)
                n1: power(x(i), a(i)) == power((x(i) + y(i)) * X(i), a(i)) = by(fx)
                n2: power(y(i), a(i)) == power((x(i) + y(i)) * Y(i), a(i)) = by(fy)
                px: power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) = by(n1, m1)
                py: power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(n2, m2)
                assert 0 <= a(i) and 0 <= X(i), by(gx)
                assert 0 <= a(i) and 0 <= Y(i), by(gy)
                assert power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)), by(px)
                assert power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)), by(py)
                wq: a(i) * X(i) + a(i) * Y(i) == a(i) = by(q)
                assert 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)), by(auto, ai, X0, Y0, wq, px, py)
        al2: all(implies(i in k, 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i))) for i in a) = by(auto)
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(al2)
                assert 0 <= a(i) and 0 <= X(i), by(auto, q)
        ax: all(implies(i in k, 0 <= a(i) and 0 <= X(i)) for i in a) = by(auto)
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(al2)
                assert 0 <= a(i) and 0 <= Y(i), by(auto, q)
        ay: all(implies(i in k, 0 <= a(i) and 0 <= Y(i)) for i in a) = by(auto)
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(al2)
                assert power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)), by(auto, q)
        ex_: all(implies(i in k, power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i))) for i in a) = by(auto)
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(al2)
                assert power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)), by(auto, q)
        ey_: all(implies(i in k, power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i))) for i in a) = by(auto)
        for i in a:
            if i in k:
                q: 0 <= a(i) and 0 <= X(i) and 0 <= Y(i) and a(i) * X(i) + a(i) * Y(i) == a(i) and power(x(i), a(i)) == power(x(i) + y(i), a(i)) * power(X(i), a(i)) and power(y(i), a(i)) == power(x(i) + y(i), a(i)) * power(Y(i), a(i)) = by(al2)
                assert a(i) * X(i) + a(i) * Y(i) == a(i), by(auto, q)
        ea: all(implies(i in k, a(i) * X(i) + a(i) * Y(i) == a(i)) for i in a) = by(auto)
        gX: product(k, lambda i: power(X(i), a(i))) <= sum(k, lambda i: a(i) * X(i)) = by(L.agm_gen, hk, hs, ax)
        gY: product(k, lambda i: power(Y(i), a(i))) <= sum(k, lambda i: a(i) * Y(i)) = by(L.agm_gen, hk, hs, ay)
        s1: sum(k, lambda i: a(i) * X(i) + a(i) * Y(i)) == sum(k, lambda i: a(i) * X(i)) + sum(k, lambda i: a(i) * Y(i)) = by(L.sum_add, hk)
        s2: sum(k, lambda i: a(i) * X(i) + a(i) * Y(i)) == sum(k, a) = by(L.sum_eq, ea)
        tot: product(k, lambda i: power(X(i), a(i))) + product(k, lambda i: power(Y(i), a(i))) <= 1 = by(linarith, gX, gY, s1, s2, hs)
        fx_: product(k, lambda i: power(x(i), a(i))) == product(k, lambda i: power(x(i) + y(i), a(i))) * product(k, lambda i: power(X(i), a(i))) = by(L.real_product_factor_induct, hk, ex_)
        fy_: product(k, lambda i: power(y(i), a(i))) == product(k, lambda i: power(x(i) + y(i), a(i))) * product(k, lambda i: power(Y(i), a(i))) = by(L.real_product_factor_induct, hk, ey_)
        le: product(k, lambda i: power(x(i) + y(i), a(i))) * (product(k, lambda i: power(X(i), a(i))) + product(k, lambda i: power(Y(i), a(i)))) <= product(k, lambda i: power(x(i) + y(i), a(i))) * 1 = by(L.real_le_lmul, P0, tot)
        d: product(k, lambda i: power(x(i) + y(i), a(i))) * (product(k, lambda i: power(X(i), a(i))) + product(k, lambda i: power(Y(i), a(i)))) == product(k, lambda i: power(x(i) + y(i), a(i))) * product(k, lambda i: power(X(i), a(i))) + product(k, lambda i: power(x(i) + y(i), a(i))) * product(k, lambda i: power(Y(i), a(i))) = by(ring)
        r: product(k, lambda i: power(x(i) + y(i), a(i))) * 1 == product(k, lambda i: power(x(i) + y(i), a(i))) = by(ring)
        assert product(k, lambda i: power(x(i), a(i))) + product(k, lambda i: power(y(i), a(i))) <= product(k, lambda i: power(x(i) + y(i), a(i))), by(linarith, le, d, r, fx_, fy_)
    assert product(k, lambda i: power(x(i), a(i))) + product(k, lambda i: power(y(i), a(i))) <= product(k, lambda i: power(x(i) + y(i), a(i))), by(auto)


@theorem(theory="transcendentals")
def rpow_minus1_quotient_lt(a: real, x: real, y: real):
    given(ha=0 < a, h1=not (a == 1), hx=0 < x, hxy=x < y)
    show((power(a, x) - 1) / x < (power(a, y) - 1) / y)
    yp: 0 < y = by(linarith, hx, hxy)
    
    
    if log(a) == 0:
        lz: log(a) == 0
        e1: exp(log(a)) == a = by(L.exp_log, ha)
        e2: exp(log(a)) == exp(0) = by(lz)
        e0: exp(0) == 1 = L.real_exp_0
        a1: a == 1 = by(e1, e2, e0)
        assert False, by(auto, a1, h1)
    ln: not (log(a) == 0) = by(auto)
    l = x / y
    lp: 0 < l = by(L.real_lt_div, hx, yp)
    yn: not (y == 0) = by(linarith, yp)
    xn: not (x == 0) = by(linarith, hx)
    ly: (x / y) * y == x = by(L.real_div_rmul, yn)
    l1: l < 1 = by(nlinarith, ly, hxy, yp)
    wn: not (x * log(a) == 0) = by(auto, L.real_entire, xn, ln)
    ywn: not ((y - x) * log(a) == 0) = by(auto, L.real_entire, hxy, ln)
    dd: (y - x) * log(a) == y * log(a) - x * log(a) = by(ring)
    d1: not (y * log(a) - x * log(a) == 0) = by(auto, ywn, dd)
    w1: not (-(x * log(a)) == 0) = by(arith, wn)
    t1: 1 + (y * log(a) - x * log(a)) < exp(y * log(a) - x * log(a)) = by(L.exp_strict_tangent, d1)
    t2: 1 + -(x * log(a)) < exp(-(x * log(a))) = by(L.exp_strict_tangent, w1)
    ew: 0 < exp(x * log(a)) = by(L.real_exp_pos_lt)
    u1a: 0 < (exp(y * log(a) - x * log(a))) - (1 + (y * log(a) - x * log(a))) = by(linarith, t1)
    u1b: 0 < (exp(x * log(a))) * ((exp(y * log(a) - x * log(a))) - (1 + (y * log(a) - x * log(a)))) = by(L.real_lt_mul, ew, u1a)
    u1c: (exp(x * log(a))) * ((exp(y * log(a) - x * log(a))) - (1 + (y * log(a) - x * log(a)))) == (exp(x * log(a))) * (exp(y * log(a) - x * log(a))) - (exp(x * log(a))) * (1 + (y * log(a) - x * log(a))) = by(ring)
    u1: (exp(x * log(a))) * (1 + (y * log(a) - x * log(a))) < (exp(x * log(a))) * (exp(y * log(a) - x * log(a))) = by(linarith, u1b, u1c)
    u2a: 0 < (exp(-(x * log(a)))) - (1 + -(x * log(a))) = by(linarith, t2)
    u2b: 0 < (exp(x * log(a))) * ((exp(-(x * log(a)))) - (1 + -(x * log(a)))) = by(L.real_lt_mul, ew, u2a)
    u2c: (exp(x * log(a))) * ((exp(-(x * log(a)))) - (1 + -(x * log(a)))) == (exp(x * log(a))) * (exp(-(x * log(a)))) - (exp(x * log(a))) * (1 + -(x * log(a))) = by(ring)
    u2: (exp(x * log(a))) * (1 + -(x * log(a))) < (exp(x * log(a))) * (exp(-(x * log(a)))) = by(linarith, u2b, u2c)
    a1: exp(x * log(a) + (y * log(a) - x * log(a))) == exp(x * log(a)) * exp(y * log(a) - x * log(a)) = by(L.real_exp_add)
    b1: x * log(a) + (y * log(a) - x * log(a)) == y * log(a) = by(ring)
    c1: exp(x * log(a)) * exp(y * log(a) - x * log(a)) == exp(y * log(a)) = by(a1, b1)
    c2: exp(x * log(a)) * exp(-(x * log(a))) == 1 = by(L.real_exp_neg_mul)
    v1: exp(x * log(a)) * (1 + (y * log(a) - x * log(a))) < exp(y * log(a)) = by(u1, c1)
    v2: exp(x * log(a)) * (1 + -(x * log(a))) < 1 = by(u2, c2)
    lp0: 0 <= l = by(linarith, lp)
    l10: 0 < 1 - l = by(linarith, l1)
    m1a: 0 < (exp(y * log(a))) - (exp(x * log(a)) * (1 + (y * log(a) - x * log(a)))) = by(linarith, v1)
    m1b: 0 < (l) * ((exp(y * log(a))) - (exp(x * log(a)) * (1 + (y * log(a) - x * log(a))))) = by(L.real_lt_mul, lp, m1a)
    m1c: (l) * ((exp(y * log(a))) - (exp(x * log(a)) * (1 + (y * log(a) - x * log(a))))) == (l) * (exp(y * log(a))) - (l) * (exp(x * log(a)) * (1 + (y * log(a) - x * log(a)))) = by(ring)
    m1: (l) * (exp(x * log(a)) * (1 + (y * log(a) - x * log(a)))) < (l) * (exp(y * log(a))) = by(linarith, m1b, m1c)
    m2a: 0 < (1) - (exp(x * log(a)) * (1 + -(x * log(a)))) = by(linarith, v2)
    m2b: 0 < (1 - l) * ((1) - (exp(x * log(a)) * (1 + -(x * log(a))))) = by(L.real_lt_mul, l10, m2a)
    m2c: (1 - l) * ((1) - (exp(x * log(a)) * (1 + -(x * log(a))))) == (1 - l) * (1) - (1 - l) * (exp(x * log(a)) * (1 + -(x * log(a)))) = by(ring)
    m2: (1 - l) * (exp(x * log(a)) * (1 + -(x * log(a)))) < (1 - l) * (1) = by(linarith, m2b, m2c)
    sm: l * (exp(x * log(a)) * (1 + (y * log(a) - x * log(a)))) + (1 - l) * (exp(x * log(a)) * (1 + -(x * log(a)))) == exp(x * log(a)) * (1 + ((x / y) * y - x) * log(a)) = by(ring)
    z: (x / y) * y - x == 0 = by(linarith, ly)
    z2: exp(x * log(a)) * (1 + ((x / y) * y - x) * log(a)) == exp(x * log(a)) * (1 + 0 * log(a)) = by(z)
    z3: exp(x * log(a)) * (1 + 0 * log(a)) == exp(x * log(a)) = by(ring)
    r: (1 - l) * 1 == 1 - l = by(ring)
    main: exp(x * log(a)) < l * exp(y * log(a)) + (1 - l) = by(linarith, m1, m2, sm, z2, z3, r)
    px: power(a, x) == exp(x * log(a)) = by((L.real_real_power_def, L.if_P))
    py: power(a, y) == exp(y * log(a)) = by((L.real_real_power_def, L.if_P))
    m9: (x / y) * power(a, y) == (x / y) * exp(y * log(a)) = by(py)
    m8: (x / y) * (power(a, y) - 1) == (x / y) * power(a, y) - x / y = by(ring)
    main2: power(a, x) - 1 < (x / y) * (power(a, y) - 1) = by(linarith, main, px, m9, m8)
    d5: x / y == x * real_inverse(y) = by(L.real_divide_def)
    d6: (power(a, y) - 1) / y == (power(a, y) - 1) * real_inverse(y) = by(L.real_divide_def)
    d7: (x * real_inverse(y)) * (power(a, y) - 1) == x * ((power(a, y) - 1) * real_inverse(y)) = by(ring)
    e: (x / y) * (power(a, y) - 1) == x * ((power(a, y) - 1) / y) = by(d5, d6, d7)
    main3: power(a, x) - 1 < x * ((power(a, y) - 1) / y) = by(main2, e)
    q0: x * ((power(a, x) - 1) / x) == power(a, x) - 1 = by(L.real_div_lmul, xn)
    q: (power(a, x) - 1) == x * ((power(a, x) - 1) / x) = by(q0)
    main4: x * ((power(a, x) - 1) / x) < x * ((power(a, y) - 1) / y) = by(linarith, main3, q)
    assert (power(a, x) - 1) / x < (power(a, y) - 1) / y, by(nlinarith, hx, main4)


@theorem(theory="transcendentals")
def rpow_minus1_quotient_le(a: real, x: real, y: real):
    given(ha=0 < a, h1=not (a == 1), hx=0 < x, hxy=x <= y)
    show((power(a, x) - 1) / x <= (power(a, y) - 1) / y)
    if x == y:
        e: x == y
        assert (power(a, x) - 1) / x <= (power(a, y) - 1) / y, by(auto, e)
    if not (x == y):
        ne: not (x == y)
        lt: x < y = by(arith, hxy, ne)
        s: (power(a, x) - 1) / x < (power(a, y) - 1) / y = by(L.rpow_minus1_quotient_lt, ha, h1, hx, lt)
        assert (power(a, x) - 1) / x <= (power(a, y) - 1) / y, by(linarith, s)
    assert (power(a, x) - 1) / x <= (power(a, y) - 1) / y, by(auto)


@theorem(theory="transcendentals")
def real_exp_limit_rpow_lt(r: real, s: real, x: real):
    given(hr=0 < r, hrs=r < s, hx=not (x == 0), hxr=x < r)
    show(power(1 - x / r, r) < power(1 - x / s, s))
    sp: 0 < s = by(linarith, hr, hrs)
    rn: not (r == 0) = by(linarith, hr)
    sn: not (s == 0) = by(linarith, sp)
    p = 1 - x / r
    q = 1 - x / s
    rx: (x / r) * r == x = by(L.real_div_rmul, rn)
    sx: (x / s) * s == x = by(L.real_div_rmul, sn)
    pp: 0 < p = by(nlinarith, rx, hxr, hr)
    xs: x < s = by(linarith, hxr, hrs)
    qp: 0 < q = by(nlinarith, sx, xs, sp)
    l = r / s
    lp: 0 < l = by(L.real_lt_div, hr, sp)
    ls: (r / s) * s == r = by(L.real_div_rmul, sn)
    l1: l < 1 = by(nlinarith, ls, hrs, sp)
    ir: real_inverse(r) * r == 1 = by(L.real_mul_linv, rn)
    z1: r / s == r * real_inverse(s) = by(L.real_divide_def)
    z2: x / r == x * real_inverse(r) = by(L.real_divide_def)
    z3: x / s == x * real_inverse(s) = by(L.real_divide_def)
    z4: (r * real_inverse(s)) * (1 - x * real_inverse(r)) + (1 - r * real_inverse(s)) == 1 - x * real_inverse(s) * (real_inverse(r) * r) = by(ring)
    z5: x * real_inverse(s) * 1 == x * real_inverse(s) = by(ring)
    comb: (r / s) * (1 - x / r) + (1 - r / s) == 1 - x / s = by(z1, z2, z3, z4, ir, z5)
    pq: 0 < p / q = by(L.real_lt_div, pp, qp)
    one0: real(0) < 1 = by(linarith)
    iq: 0 < 1 / q = by(L.real_lt_div, one0, qp)
    qn: not (q == 0) = by(linarith, qp)
    pqn: (p / q) * q == p = by(L.real_div_rmul, qn)
    iqn: (1 / q) * q == 1 = by(L.real_div_rmul, qn)
    if p / q == 1:
        e: p / q == 1
        e2: (p / q) * q == 1 * q = by(e)
        e3: 1 * q == q = by(ring)
        pqe: p == q = by(pqn, e2, e3)
        d: (1 - r / s) * (x / r) == 0 = by(nlinarith, pqe, comb)
        l0: not (1 - r / s == 0) = by(linarith, l1)
        xr: x / r == 0 = by(auto, d, l0, L.real_entire)
        z: (x / r) * r == 0 * r = by(xr)
        z0: 0 * r == 0 = by(ring)
        x0: x == 0 = by(rx, z, z0)
        assert False, by(auto, x0, hx)
    n1: not (p / q == 1) = by(auto)
    if 1 / q == 1:
        e: 1 / q == 1
        e2: (1 / q) * q == 1 * q = by(e)
        e3: 1 * q == q = by(ring)
        q1: q == 1 = by(iqn, e2, e3)
        xs0: x / s == 0 = by(linarith, q1)
        z: (x / s) * s == 0 * s = by(xs0)
        z0: 0 * s == 0 = by(ring)
        x0: x == 0 = by(sx, z, z0)
        assert False, by(auto, x0, hx)
    n2: not (1 / q == 1) = by(auto)
    t1: log(p / q) < p / q - 1 = by(L.log_strict_tangent, pq, n1)
    t2: log(1 / q) < 1 / q - 1 = by(L.log_strict_tangent, iq, n2)
    d1: log(p / q) == log(p) - log(q) = by(L.log_div, pp, qp)
    d2: log(1 / q) == log(1) - log(q) = by(L.log_div, one0, qp)
    l10: log(1) == 0 = L.log_1
    l10p: 0 < 1 - l = by(linarith, l1)
    a1: 0 < (p / q - 1) - (log(p) - log(q)) = by(linarith, t1, d1)
    a2: 0 < (1 / q - 1) - (0 - log(q)) = by(linarith, t2, d2, l10)
    b1: 0 < l * ((p / q - 1) - (log(p) - log(q))) = by(L.real_lt_mul, lp, a1)
    b2: 0 < (1 - l) * ((1 / q - 1) - (0 - log(q))) = by(L.real_lt_mul, l10p, a2)
    y1: p / q == p * real_inverse(q) = by(L.real_divide_def)
    y2: 1 / q == 1 * real_inverse(q) = by(L.real_divide_def)
    y3: (l * p + (1 - l)) / q == (l * p + (1 - l)) * real_inverse(q) = by(L.real_divide_def)
    y4: l * ((p * real_inverse(q) - 1) - (log(p) - log(q))) + (1 - l) * ((1 * real_inverse(q) - 1) - (0 - log(q))) == (l * p + (1 - l)) * real_inverse(q) - 1 - l * log(p) + log(q) = by(ring)
    sm: l * ((p / q - 1) - (log(p) - log(q))) + (1 - l) * ((1 / q - 1) - (0 - log(q))) == (l * p + (1 - l)) / q - 1 - l * log(p) + log(q) = by(y1, y2, y3, y4)
    c: l * p + (1 - l) == q = by(comb)
    cq: (l * p + (1 - l)) / q == q / q = by(c)
    qq: q / q == 1 = by(L.real_div_refl, qn)
    main: l * log(p) < log(q) = by(linarith, b1, b2, sm, cq, qq)
    m1: 0 < log(q) - l * log(p) = by(linarith, main)
    m2: 0 < s * (log(q) - l * log(p)) = by(L.real_lt_mul, sp, m1)
    m3: s * (log(q) - l * log(p)) == s * log(q) - ((r / s) * s) * log(p) = by(ring)
    m4: ((r / s) * s) * log(p) == r * log(p) = by(ls)
    m5: log(p) * r < log(q) * s = by(nlinarith, m2, m3, m4)
    mo: (exp(log(p) * r) < exp(log(q) * s)) == (log(p) * r < log(q) * s) = L.real_exp_mono_lt
    m6: exp(log(p) * r) < exp(log(q) * s) = by(auto, mo, m5)
    ep: exp(log(p)) == p = by(L.exp_log, pp)
    eq_: exp(log(q)) == q = by(L.exp_log, qp)
    w1: power(exp(log(p)), r) == exp(log(p) * r) = by(L.rpow_exp)
    w2: power(exp(log(q)), s) == exp(log(q) * s) = by(L.rpow_exp)
    k1: power(p, r) == exp(log(p) * r) = by(w1, ep)
    k2: power(q, s) == exp(log(q) * s) = by(w2, eq_)
    assert power(1 - x / r, r) < power(1 - x / s, s), by(linarith, m6, k1, k2)


@theorem(theory="transcendentals")
def real_exp_limit_rpow_le(r: real, s: real, x: real):
    given(hr=0 <= r, hrs=r <= s, hx=not (x == 0), hxr=x <= r)
    show(power(1 - x / r, r) <= power(1 - x / s, s))
    if r == s:
        e: r == s
        assert power(1 - x / r, r) <= power(1 - x / s, s), by(auto, e)
    if not (r == s):
        ne: not (r == s)
        lt: r < s = by(arith, hrs, ne)
        sp: 0 < s = by(linarith, hr, lt)
        sn: not (s == 0) = by(linarith, sp)
        sx: (x / s) * s == x = by(L.real_div_rmul, sn)
        xs: x < s = by(linarith, hxr, lt)
        qp: 0 < 1 - x / s = by(nlinarith, sx, xs, sp)
        if r == 0:
            rz: r == 0
            x0: x <= 0 = by(linarith, hxr, rz)
            xneg: x < 0 = by(arith, x0, hx)
            base: 1 <= 1 - x / s = by(nlinarith, sx, xneg, sp)
            s0: 0 <= s = by(linarith, sp)
            g: 1 <= power(1 - x / s, s) = by(L.rpow_le_1, base, s0)
            a1: power(1 - x / r, r) == power(1 - x / r, real(0)) = by(rz)
            a2: power(1 - x / r, real(0)) == 1 = by(L.rpow_0)
            assert power(1 - x / r, r) <= power(1 - x / s, s), by(linarith, g, a1, a2)
        if not (r == 0):
            rn: not (r == 0)
            rp: 0 < r = by(arith, hr, rn)
            if x == r:
                xr: x == r
                o1: x / r == r / r = by(xr)
                o2: r / r == 1 = by(L.real_div_refl, rn)
                one: x / r == 1 = by(o1, o2)
                z: 1 - x / r == 0 = by(linarith, one)
                pz: power(1 - x / r, r) == 0 = by(L.rpow_eq_0, z, rn)
                q0: 0 <= 1 - x / s = by(linarith, qp)
                g: 0 <= power(1 - x / s, s) = by(L.rpow_pos_le, q0)
                assert power(1 - x / r, r) <= power(1 - x / s, s), by(linarith, pz, g)
            if not (x == r):
                xn: not (x == r)
                xl: x < r = by(arith, hxr, xn)
                t: power(1 - x / r, r) < power(1 - x / s, s) = by(L.real_exp_limit_rpow_lt, rp, lt, hx, xl)
                assert power(1 - x / r, r) <= power(1 - x / s, s), by(linarith, t)
            assert power(1 - x / r, r) <= power(1 - x / s, s), by(auto)
        assert power(1 - x / r, r) <= power(1 - x / s, s), by(auto)
    assert power(1 - x / r, r) <= power(1 - x / s, s), by(auto)


@theorem(theory="transcendentals")
def real_le_x_sinh(x: real):
    given(h=0 <= x)
    show(x <= (exp(x) - real_inverse(exp(x))) / 2)
    I = {t for t in real if 0 <= t and t <= x}
    iv: is_realinterval({t for t in real if 0 <= t and t <= x}) = L.is_realinterval_clauses_8
    f = lambda t: exp(t) - real_inverse(exp(t)) - 2 * t
    f1 = lambda t: exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1
    for t in real:
        if t in {t for t in real if 0 <= t and t <= x}:
            de: has_real_derivative(exp, exp(t), atreal(t)) = L.has_real_derivative_exp
            ep: 0 < exp(t) = by(L.real_exp_pos_lt)
            en: not (exp(t) == 0) = by(linarith, ep)
            di: has_real_derivative(lambda w: real_inverse(exp(w)), -exp(t) / power(exp(t), 2), atreal(t)) = by(L.has_real_derivative_inv_atreal, de, en)
            dd: has_real_derivative(lambda w: exp(w) - real_inverse(exp(w)), exp(t) - -exp(t) / power(exp(t), 2), atreal(t)) = by(L.has_real_derivative_sub, de, di)
            did: has_real_derivative(lambda w: w, 1, atreal(t)) = L.has_real_derivative_id
            dl: has_real_derivative(lambda w: 2 * w, 2 * 1, atreal(t)) = by(L.has_real_derivative_lmul_atreal, did)
            dt: has_real_derivative(lambda w: exp(w) - real_inverse(exp(w)) - 2 * w, exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1, atreal(t)) = by(L.has_real_derivative_sub, dd, dl)
            assert has_real_derivative(lambda w: exp(w) - real_inverse(exp(w)) - 2 * w, exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1, within(atreal(t), {t for t in real if 0 <= t and t <= x})), by(L.has_real_derivative_atreal_within, dt)
    der: all(implies(t in {t for t in real if 0 <= t and t <= x}, has_real_derivative(lambda w: exp(w) - real_inverse(exp(w)) - 2 * w, exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1, within(atreal(t), {t for t in real if 0 <= t and t <= x}))) for t in real) = by(auto)
    for t in real:
        if t in {t for t in real if 0 <= t and t <= x}:
            ep: 0 < exp(t) = by(L.real_exp_pos_lt)
            en: not (exp(t) == 0) = by(linarith, ep)
            ie: real_inverse(exp(t)) * exp(t) == 1 = by(L.real_mul_linv, en)
            p2: power(exp(t), 2) == exp(t) * exp(t) = by(L.real_pow_2)
            im: real_inverse(exp(t) * exp(t)) == real_inverse(exp(t)) * real_inverse(exp(t)) = by(L.real_inv_mul)
            dv: -exp(t) / power(exp(t), 2) == -exp(t) * real_inverse(power(exp(t), 2)) = by(L.real_divide_def)
            ri: real_inverse(power(exp(t), 2)) == real_inverse(exp(t)) * real_inverse(exp(t)) = by(p2, im)
            r1: -exp(t) * (real_inverse(exp(t)) * real_inverse(exp(t))) == -((real_inverse(exp(t)) * exp(t)) * real_inverse(exp(t))) = by(ring)
            r2: -(1 * real_inverse(exp(t))) == -(real_inverse(exp(t))) = by(ring)
            mi: -exp(t) / power(exp(t), 2) == -(real_inverse(exp(t))) = by(dv, ri, r1, ie, r2)
            k1: (exp(t) - -(real_inverse(exp(t))) - 2 * 1) * exp(t) == exp(t) * exp(t) + real_inverse(exp(t)) * exp(t) - 2 * exp(t) = by(ring)
            k2: exp(t) * exp(t) + 1 - 2 * exp(t) == (exp(t) - 1) * (exp(t) - 1) = by(ring)
            k: (exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1) * exp(t) == (exp(t) - 1) * (exp(t) - 1) = by(mi, k1, ie, k2)
            sq: 0 <= (exp(t) - 1) * (exp(t) - 1) = by(L.real_le_square)
            assert 0 <= exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1, by(nlinarith, k, sq, ep)
    nn: all(implies(t in {t for t in real if 0 <= t and t <= x}, 0 <= exp(t) - -exp(t) / power(exp(t), 2) - 2 * 1) for t in real) = by(auto)
    z0: real(0) <= 0 and real(0) <= x = by(auto, h)
    m0: real(0) in {t for t in real if 0 <= t and t <= x} = by(L.member_collect, z0)
    z1: 0 <= x and x <= x = by(auto, h)
    m1: x in {t for t in real if 0 <= t and t <= x} = by(L.member_collect, z1)
    mono: exp(real(0)) - real_inverse(exp(real(0))) - 2 * real(0) <= exp(x) - real_inverse(exp(x)) - 2 * x = L.has_real_derivative_increasing_imp(f=lambda w: exp(w) - real_inverse(exp(w)) - 2 * w, f1=lambda w: exp(w) - -exp(w) / power(exp(w), 2) - 2 * 1, s={t for t in real if 0 <= t and t <= x}, a=real(0), b=x)
    e0: exp(0) == 1 = L.real_exp_0
    i1: real_inverse(1) == 1 = by(compute)
    ie: real_inverse(exp(0)) == 1 = by(e0, i1)
    r: (1 - 1) - 2 * 0 == real(0) = by(ring)
    assert x <= (exp(x) - real_inverse(exp(x))) / 2, by(linarith, mono, e0, ie, r)


@theorem(theory="transcendentals")
def real_le_abs_sinh(x: real):
    show(abs(x) <= abs((exp(x) - real_inverse(exp(x))) / 2))
    if 0 <= x:
        h: 0 <= x
        a: x <= (exp(x) - real_inverse(exp(x))) / 2 = by(L.real_le_x_sinh, h)
        assert abs(x) <= abs((exp(x) - real_inverse(exp(x))) / 2), by(arith, a, h)
    if not (0 <= x):
        n: not (0 <= x)
        h: 0 <= -x = by(linarith, n)
        a: -x <= (exp(-x) - real_inverse(exp(-x))) / 2 = by(L.real_le_x_sinh, h)
        e1: exp(-x) == real_inverse(exp(x)) = by(L.real_exp_neg)
        e2: real_inverse(exp(-x)) == real_inverse(real_inverse(exp(x))) = by(e1)
        e3: real_inverse(real_inverse(exp(x))) == exp(x) = by(L.real_inv_inv)
        b: -x <= (real_inverse(exp(x)) - exp(x)) / 2 = by(a, e1, e2, e3)
        assert abs(x) <= abs((exp(x) - real_inverse(exp(x))) / 2), by(arith, b, h)
    assert abs(x) <= abs((exp(x) - real_inverse(exp(x))) / 2), by(auto)


@theorem(theory="transcendentals")
def log_strict_tangent(z: real):
    given(hz=0 < z, h=not (z == 1))
    show(log(z) < z - 1)
    e: exp(log(z)) == z = by(L.exp_log, hz)
    if log(z) == 0:
        lz: log(z) == 0
        e2: exp(log(z)) == exp(0) = by(lz)
        e0: exp(0) == 1 = L.real_exp_0
        z1: z == 1 = by(e, e2, e0)
        assert False, by(auto, z1, h)
    ln: not (log(z) == 0) = by(auto)
    t: 1 + log(z) < exp(log(z)) = by(L.exp_strict_tangent, ln)
    assert log(z) < z - 1, by(linarith, t, e)


NEW += [
    ("real_product_zero", {
        "name": "log_strict_tangent", "ty": "thm", "vars": {"z": "real"},
        "prop": "0 < z ⟶ ¬(z = 1) ⟶ log z < z - 1"}),
]


NEW += [
    ("log_strict_tangent", {
        "name": "rpow_add_one", "ty": "thm", "vars": {"c": "real", "u": "real", "v": "real"},
        "prop": "0 ≤ c ⟶ u + v = 1 ⟶ c ^ u * c ^ v = c"}),
]


@theorem(theory="transcendentals")
def rpow_add_one(c: real, u: real, v: real):
    given(hc=0 <= c, h=u + v == 1)
    show(power(c, u) * power(c, v) == c)
    side: implies(c == 0, implies(u + v == 0, (u == 0) | (v == 0))) = by(arith, h)
    a: power(c, u + v) == power(c, u) * power(c, v) = by(L.rpow_add_alt, hc, side)
    b: power(c, u + v) == power(c, real(1)) = by(h)
    d: power(c, real(1)) == c = by(L.rpow_1)
    assert power(c, u) * power(c, v) == c, by(a, b, d)


@theorem(theory="transcendentals")
def real_log_convex_on_eq(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hi=is_realinterval(s), he=all(implies(x in s, f(x) == g(x)) for x in real), hf=real_log_convex_on(f, s))
    show(real_log_convex_on(g, s))
    d: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hf)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        w: u * x + v * y in s = by(L.real_convex_comb_in, hi)
                                        ex: f(x) == g(x) = by(he)
                                        ey: f(y) == g(y) = by(he)
                                        ew: f(u * x + v * y) == g(u * x + v * y) = by(he, w)
                                        c: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(d)
                                        assert 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v), by(auto, c, ex, ey, ew)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(g, s), by(L.real_log_convex_on_def, a)


@theorem(theory="transcendentals")
def real_log_convex_on_sing(f: Fn[real, real], a: real):
    show(real_log_convex_on(f, {a}) == (0 <= f(a)))
    if real_log_convex_on(f, {a}):
        hf: real_log_convex_on(f, {a})
        d: all(all(all(all(implies(x in {a}, implies(y in {a}, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hf)
        am: a in {a} = auto
        u0: real(0) <= 1 = by(linarith)
        u1: real(0) <= 0 = by(linarith)
        us: real(1) + 0 == 1 = by(ring)
        c: 0 <= f(1 * a + 0 * a) and f(1 * a + 0 * a) <= power(f(a), real(1)) * power(f(a), real(0)) = by(d, am, u0, u1, us)
        e: 1 * a + 0 * a == a = by(ring)
        fwd: 0 <= f(a) = by(auto, c, e)
    if 0 <= f(a):
        p: 0 <= f(a)
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in {a}:
                            if y in {a}:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            xm: x in {a} = auto
                                            ex: x == a = by(L.member_singleton, xm)
                                            ym: y in {a} = auto
                                            ey: y == a = by(L.member_singleton, ym)
                                            h: u + v == 1
                                            w1: u * x + v * y == (u + v) * a = by(auto, ex, ey, L.real_add_rdistrib)
                                            w2: (u + v) * a == 1 * a = by(h)
                                            w3: 1 * a == a = by(ring)
                                            w: u * x + v * y == a = by(w1, w2, w3)
                                            k: power(f(a), u) * power(f(a), v) == f(a) = by(L.rpow_add_one, p, h)
                                            k2: f(a) <= power(f(a), u) * power(f(a), v) = by(linarith, k)
                                            assert 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v), by(auto, w, ex, ey, p, k2)
        al: all(all(all(all(implies(x in {a}, implies(y in {a}, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
        bwd: real_log_convex_on(f, {a}) = by(L.real_log_convex_on_def, al)
    return L.iffI


@theorem(theory="transcendentals")
def real_log_convex_imp_pos(f: Fn[real, real], s: Set[real], x: real):
    given(hf=real_log_convex_on(f, s), hx=x in s)
    show(0 <= f(x))
    d: all(all(all(all(implies(x1 in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x1 + v * y) and f(u * x1 + v * y) <= power(f(x1), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x1 in real) = by(L.real_log_convex_on_def, hf)
    u0: real(0) <= 1 = by(linarith)
    u1: real(0) <= 0 = by(linarith)
    us: real(1) + 0 == 1 = by(ring)
    c: 0 <= f(1 * x + 0 * x) and f(1 * x + 0 * x) <= power(f(x), real(1)) * power(f(x), real(0)) = by(d, hx, u0, u1, us)
    e: 1 * x + 0 * x == x = by(ring)
    assert 0 <= f(x), by(auto, c, e)


@theorem(theory="transcendentals")
def real_log_convex_on_convex(f: Fn[real, real], s: Set[real]):
    given(hi=is_realinterval(s))
    show(real_log_convex_on(f, s) == (all(implies(x in s, 0 <= f(x)) for x in real) and all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real)))
    if real_log_convex_on(f, s):
        hf: real_log_convex_on(f, s)
        d: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hf)
        for x in real:
            if x in s:
                assert 0 <= f(x), by(L.real_log_convex_imp_pos, hf)
        p1: all(implies(x in s, 0 <= f(x)) for x in real) = by(auto)
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            c: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(d)
                                            assert f(u * x + v * y) <= power(f(x), u) * power(f(y), v), by(c)
        p2: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
        fwd: all(implies(x in s, 0 <= f(x)) for x in real) and all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(p1, p2)
    if all(implies(x in s, 0 <= f(x)) for x in real) and all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real):
        q1: all(implies(x in s, 0 <= f(x)) for x in real) = auto
        q2: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = auto
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            w: u * x + v * y in s = by(L.real_convex_comb_in, hi)
                                            a1: 0 <= f(u * x + v * y) = by(q1, w)
                                            a2: f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(q2)
                                            assert 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v), by(a1, a2)
        al: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
        bwd: real_log_convex_on(f, s) = by(L.real_log_convex_on_def, al)
    return L.iffI


@theorem(theory="transcendentals")
def real_log_convex_imp_convex(f: Fn[real, real], s: Set[real]):
    given(hf=real_log_convex_on(f, s))
    show(real_convex_on(f, s))
    d: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hf)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        px: 0 <= f(x) = by(L.real_log_convex_imp_pos, hf)
                                        py: 0 <= f(y) = by(L.real_log_convex_imp_pos, hf)
                                        c: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(d)
                                        g: power(f(x), u) * power(f(y), v) <= u * f(x) + v * f(y) = by(L.agm_2, px, py)
                                        c2: f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(c)
                                        assert f(u * x + v * y) <= u * f(x) + v * f(y), by(linarith, c2, g)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, f(u * x + v * y) <= u * f(x) + v * f(y)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_convex_on(f, s), by(L.real_convex_on_def, a)


@theorem(theory="transcendentals")
def real_log_convex_add(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_log_convex_on(f, s), hg=real_log_convex_on(g, s))
    show(real_log_convex_on(lambda x: f(x) + g(x), s))
    df: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hf)
    dg: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hg)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        hu: 0 <= u
                                        hv: 0 <= v
                                        h: u + v == 1
                                        fx: 0 <= f(x) = by(L.real_log_convex_imp_pos, hf)
                                        fy: 0 <= f(y) = by(L.real_log_convex_imp_pos, hf)
                                        gx: 0 <= g(x) = by(L.real_log_convex_imp_pos, hg)
                                        gy: 0 <= g(y) = by(L.real_log_convex_imp_pos, hg)
                                        cf: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(df)
                                        cg: 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v) = by(dg)
                                        f0: 0 <= f(u * x + v * y) = by(cf)
                                        g0: 0 <= g(u * x + v * y) = by(cg)
                                        f1: f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(cf)
                                        g1: g(u * x + v * y) <= power(g(x), u) * power(g(y), v) = by(cg)
                                        w0: 0 <= f(u * x + v * y) + g(u * x + v * y) = by(linarith, f0, g0)
                                        two: power(f(x), u) * power(f(y), v) + power(g(x), u) * power(g(y), v) <= power(f(x) + g(x), u) * power(f(y) + g(y), v) = by(L.rpow_hoelder2, fx, fy, gx, gy, hu, hv, h)
                                        assert 0 <= f(u * x + v * y) + g(u * x + v * y) and f(u * x + v * y) + g(u * x + v * y) <= power(f(x) + g(x), u) * power(f(y) + g(y), v), by(auto, w0, f1, g1, two)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) + g(u * x + v * y) and f(u * x + v * y) + g(u * x + v * y) <= power(f(x) + g(x), u) * power(f(y) + g(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(lambda x: f(x) + g(x), s), by(L.real_log_convex_on_def, a)


@theorem(theory="transcendentals")
def real_log_convex_mul(f: Fn[real, real], g: Fn[real, real], s: Set[real]):
    given(hf=real_log_convex_on(f, s), hg=real_log_convex_on(g, s))
    show(real_log_convex_on(lambda x: f(x) * g(x), s))
    df: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hf)
    dg: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_log_convex_on_def, hg)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        cf: 0 <= f(u * x + v * y) and f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(df)
                                        cg: 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v) = by(dg)
                                        f0: 0 <= f(u * x + v * y) = by(cf)
                                        g0: 0 <= g(u * x + v * y) = by(cg)
                                        f1: f(u * x + v * y) <= power(f(x), u) * power(f(y), v) = by(cf)
                                        g1: g(u * x + v * y) <= power(g(x), u) * power(g(y), v) = by(cg)
                                        w0: 0 <= f(u * x + v * y) * g(u * x + v * y) = by(L.real_le_mul, f0, g0)
                                        m: f(u * x + v * y) * g(u * x + v * y) <= (power(f(x), u) * power(f(y), v)) * (power(g(x), u) * power(g(y), v)) = by(L.real_le_mul2, f0, f1, g0, g1)
                                        px: power(f(x) * g(x), u) == power(f(x), u) * power(g(x), u) = by(L.rpow_mul)
                                        py: power(f(y) * g(y), v) == power(f(y), v) * power(g(y), v) = by(L.rpow_mul)
                                        r: (power(f(x), u) * power(f(y), v)) * (power(g(x), u) * power(g(y), v)) == (power(f(x), u) * power(g(x), u)) * (power(f(y), v) * power(g(y), v)) = by(ring)
                                        le: f(u * x + v * y) * g(u * x + v * y) <= power(f(x) * g(x), u) * power(f(y) * g(y), v) = by(m, r, px, py)
                                        assert 0 <= f(u * x + v * y) * g(u * x + v * y) and f(u * x + v * y) * g(u * x + v * y) <= power(f(x) * g(x), u) * power(f(y) * g(y), v), by(w0, le)
    a: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * x + v * y) * g(u * x + v * y) and f(u * x + v * y) * g(u * x + v * y) <= power(f(x) * g(x), u) * power(f(y) * g(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(lambda x: f(x) * g(x), s), by(L.real_log_convex_on_def, a)


@theorem(theory="transcendentals")
def real_log_convex_const(a: real, s: Set[real]):
    given(ha=0 <= a)
    show(real_log_convex_on(lambda x: a, s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        h: u + v == 1
                                        k: power(a, u) * power(a, v) == a = by(L.rpow_add_one, ha, h)
                                        k2: a <= power(a, u) * power(a, v) = by(linarith, k)
                                        assert 0 <= a and a <= power(a, u) * power(a, v), by(ha, k2)
    al: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= a and a <= power(a, u) * power(a, v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(lambda x: a, s), by(L.real_log_convex_on_def, al)


@theorem(theory="transcendentals")
def real_log_convex_rpow_right(a: real, s: Set[real]):
    given(ha=0 < a)
    show(real_log_convex_on(lambda x: power(a, x), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        a0: 0 <= a = by(linarith, ha)
                                        p: 0 <= power(a, u * x + v * y) = by(L.rpow_pos_le, a0)
                                        e1: power(a, u * x + v * y) == power(a, u * x) * power(a, v * y) = by(L.rpow_add, ha)
                                        e2: power(power(a, x), u) == power(a, x * u) = by(L.rpow_rpow, a0)
                                        e3: power(power(a, y), v) == power(a, y * v) = by(L.rpow_rpow, a0)
                                        c1: x * u == u * x = by(ring)
                                        c2: y * v == v * y = by(ring)
                                        e4: power(power(a, x), u) == power(a, u * x) = by(e2, c1)
                                        e5: power(power(a, y), v) == power(a, v * y) = by(e3, c2)
                                        e6: power(power(a, x), u) * power(power(a, y), v) == power(a, u * x) * power(a, v * y) = by(e4, e5)
                                        le: power(a, u * x + v * y) <= power(power(a, x), u) * power(power(a, y), v) = by(linarith, e1, e6)
                                        assert 0 <= power(a, u * x + v * y) and power(a, u * x + v * y) <= power(power(a, x), u) * power(power(a, y), v), by(p, le)
    al: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= power(a, u * x + v * y) and power(a, u * x + v * y) <= power(power(a, x), u) * power(power(a, y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(lambda x: power(a, x), s), by(L.real_log_convex_on_def, al)


@theorem(theory="transcendentals")
def real_log_convex_product(f: Fn[real, a, real], k: Set[a], s: Set[real]):
    given(hk=finite(k), h=all(implies(i in k, real_log_convex_on(lambda x: f(x, i), s)) for i in a))
    show(real_log_convex_on(lambda x: product(k, f(x)), s))
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        for i in a:
                                            if i in k:
                                                li: real_log_convex_on(lambda t: f(t, i), s) = by(h)
                                                d: all(all(all(all(implies(x1 in s, implies(y1 in s, implies(0 <= u1, implies(0 <= v1, implies(u1 + v1 == 1, 0 <= f(u1 * x1 + v1 * y1, i) and f(u1 * x1 + v1 * y1, i) <= power(f(x1, i), u1) * power(f(y1, i), v1)))))) for v1 in real) for u1 in real) for y1 in real) for x1 in real) = by(L.real_log_convex_on_def, li)
                                                c: 0 <= f(u * x + v * y, i) and f(u * x + v * y, i) <= power(f(x, i), u) * power(f(y, i), v) = by(d)
                                                assert 0 <= f(u * x + v * y, i) and f(u * x + v * y, i) <= power(f(x, i), u) * power(f(y, i), v), by(c)
                                        both: all(implies(i in k, 0 <= f(u * x + v * y, i) and f(u * x + v * y, i) <= power(f(x, i), u) * power(f(y, i), v)) for i in a) = by(auto)
                                        pr: 0 <= product(k, f(u * x + v * y)) and product(k, f(u * x + v * y)) <= product(k, lambda i: power(f(x, i), u) * power(f(y, i), v)) = by(L.real_product_le_induct, hk, both)
                                        for i in a:
                                            if i in k:
                                                assert power(f(x, i), u) * power(f(y, i), v) == power(f(x, i), u) * power(f(y, i), v), by(auto)
                                        fa: all(implies(i in k, power(f(x, i), u) * power(f(y, i), v) == power(f(x, i), u) * power(f(y, i), v)) for i in a) = by(auto)
                                        sp: product(k, lambda i: power(f(x, i), u) * power(f(y, i), v)) == product(k, lambda i: power(f(x, i), u)) * product(k, lambda i: power(f(y, i), v)) = by(L.real_product_factor_induct, hk, fa)
                                        px: power(product(k, f(x)), u) == product(k, lambda i: power(f(x, i), u)) = by(L.rpow_product, hk)
                                        py: power(product(k, f(y)), v) == product(k, lambda i: power(f(y, i), v)) = by(L.rpow_product, hk)
                                        p0: 0 <= product(k, f(u * x + v * y)) = by(pr)
                                        le: product(k, f(u * x + v * y)) <= power(product(k, f(x)), u) * power(product(k, f(y)), v) = by(pr, sp, px, py)
                                        assert 0 <= product(k, f(u * x + v * y)) and product(k, f(u * x + v * y)) <= power(product(k, f(x)), u) * power(product(k, f(y)), v), by(auto, p0, le)
    al: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= product(k, f(u * x + v * y)) and product(k, f(u * x + v * y)) <= power(product(k, f(x)), u) * power(product(k, f(y)), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(lambda x: product(k, f(x)), s), by(L.real_log_convex_on_def, al)


@theorem(theory="transcendentals")
def midpoint_real_log_convex(f: Fn[real, real], s: Set[real]):
    given(hc=real_continuous_on(f, s), hi=is_realinterval(s), hp=all(implies(x in s, 0 < f(x)) for x in real), hm=all(all(implies(x in s, implies(y in s, power(f((x + y) / 2), 2) <= f(x) * f(y))) for y in real) for x in real))
    show(real_log_convex_on(f, s))
    lc: real_continuous_on(lambda x: log(f(x)), s) = by(L.real_continuous_on_log_compose, hp, hc)
    for x in real:
        for y in real:
            if x in s:
                if y in s:
                    h2: real(1) / 2 + 1 / 2 == 1 = by(compute)
                    h0: real(0) <= 1 / 2 = by(compute)
                    m: 1 / 2 * x + 1 / 2 * y in s = by(L.real_convex_comb_in, hi, h0, h2)
                    d1: (x + y) / 2 == (x + y) * real_inverse(2) = by(L.real_divide_def)
                    d2: real_inverse(2) == 1 / 2 = by(compute)
                    d3: 1 / 2 * x + 1 / 2 * y == (x + y) * (1 / 2) = by(ring)
                    me: 1 / 2 * x + 1 / 2 * y == (x + y) / 2 = by(d1, d2, d3)
                    mm: (x + y) / 2 in s = by(m, me)
                    pm: 0 < f((x + y) / 2) = by(hp, mm)
                    px: 0 < f(x) = by(hp)
                    py: 0 < f(y) = by(hp)
                    q: power(f((x + y) / 2), 2) <= f(x) * f(y) = by(hm)
                    pw: 0 < power(f((x + y) / 2), 2) = by(L.real_pow_lt, pm)
                    pr: 0 < f(x) * f(y) = by(L.real_lt_mul, px, py)
                    mo: (log(power(f((x + y) / 2), 2)) <= log(f(x) * f(y))) == (power(f((x + y) / 2), 2) <= f(x) * f(y)) = by(L.log_mono_le, pw, pr)
                    lq: log(power(f((x + y) / 2), 2)) <= log(f(x) * f(y)) = by(auto, mo, q)
                    l0: log(power(f((x + y) / 2), 2)) == real(nat(2)) * log(f((x + y) / 2)) = by(L.log_pow, pm)
                    n2: real(nat(2)) == 2 = by(compute)
                    l1: log(power(f((x + y) / 2), 2)) == 2 * log(f((x + y) / 2)) = by(l0, n2)
                    l2: log(f(x) * f(y)) == log(f(x)) + log(f(y)) = by(L.log_mul, px, py)
                    assert log(f((x + y) / 2)) <= (log(f(x)) + log(f(y))) / 2, by(linarith, lq, l1, l2)
    mid: all(all(implies(x in s, implies(y in s, log(f((x + y) / 2)) <= (log(f(x)) + log(f(y))) / 2)) for y in real) for x in real) = by(auto)
    cv: real_convex_on(lambda x: log(f(x)), s) = by(L.real_continuous_midpoint_convex, lc, hi, mid)
    for t in real:
        assert comp_fun(log, f)(t) == log(f(t)), by(L.comp_fun_def)
    eq: comp_fun(log, f) == (lambda t: log(f(t))) = by(L.extension)
    cv2: real_convex_on(comp_fun(log, f), s) = by(cv, eq)
    k: real_log_convex_on(f, s) == real_convex_on(comp_fun(log, f), s) = by(L.real_log_convex_on, hi, hp)
    assert real_log_convex_on(f, s), by(auto, k, cv2)


@theorem(theory="transcendentals")
def real_log_convex_lim(f: Fn[a, real, real], g: Fn[real, real], s: Set[real], net: "'a net"):
    given(ht=not trivial_limit(net), h=all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, tendsto_real(lambda i: f(i, u * x + v * y), g(u * x + v * y), net)))))) for v in real) for u in real) for y in real) for x in real) and eventually(lambda i: real_log_convex_on(f(i), s), net))
    show(real_log_convex_on(g, s))
    hl: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, tendsto_real(lambda i: f(i, u * x + v * y), g(u * x + v * y), net)))))) for v in real) for u in real) for y in real) for x in real) = by(h)
    hv: eventually(lambda i: real_log_convex_on(f(i), s), net) = by(h)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        hu: 0 <= u
                                        hv0: 0 <= v
                                        u1: real(0) <= 1 = by(linarith)
                                        u0: real(0) <= 0 = by(linarith)
                                        us: real(1) + 0 == 1 = by(ring)
                                        tw: tendsto_real(lambda i: f(i, u * x + v * y), g(u * x + v * y), net) = by(hl)
                                        tx0: tendsto_real(lambda i: f(i, 1 * x + 0 * x), g(1 * x + 0 * x), net) = by(hl, u1, u0, us)
                                        ty0: tendsto_real(lambda i: f(i, 1 * y + 0 * y), g(1 * y + 0 * y), net) = by(hl, u1, u0, us)
                                        ex: 1 * x + 0 * x == x = by(ring)
                                        ey: 1 * y + 0 * y == y = by(ring)
                                        tx: tendsto_real(lambda i: f(i, x), g(x), net) = by(auto, tx0, ex)
                                        ty: tendsto_real(lambda i: f(i, y), g(y), net) = by(auto, ty0, ey)
                                        for i in a:
                                            if real_log_convex_on(f(i), s):
                                                fi: real_log_convex_on(f(i), s)
                                                d: all(all(all(all(implies(x1 in s, implies(y1 in s, implies(0 <= u1_, implies(0 <= v1, implies(u1_ + v1 == 1, 0 <= f(i, u1_ * x1 + v1 * y1) and f(i, u1_ * x1 + v1 * y1) <= power(f(i, x1), u1_) * power(f(i, y1), v1)))))) for v1 in real) for u1_ in real) for y1 in real) for x1 in real) = by(L.real_log_convex_on_def, fi)
                                                c: 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v) = by(d)
                                                assert 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v), by(c)
                                        ev: eventually(lambda i: 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v), net) = by(L.eventually_mono, hv)
                                        for i in a:
                                            if 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v):
                                                c: 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v)
                                                assert 0 <= f(i, u * x + v * y), by(c)
                                        e1: eventually(lambda i: 0 <= f(i, u * x + v * y), net) = by(L.eventually_mono, ev)
                                        for i in a:
                                            if 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v):
                                                c: 0 <= f(i, u * x + v * y) and f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v)
                                                assert f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v), by(c)
                                        e2: eventually(lambda i: f(i, u * x + v * y) <= power(f(i, x), u) * power(f(i, y), v), net) = by(L.eventually_mono, ev)
                                        g0: 0 <= g(u * x + v * y) = by(L.reallim_lbound, tw, ht, e1)
                                        sx: implies(g(x) == 0, 0 <= u) = by(auto, hu)
                                        sy: implies(g(y) == 0, 0 <= v) = by(auto, hv0)
                                        rx: tendsto_real(lambda i: power(f(i, x), u), power(g(x), u), net) = by(L.reallim_rpow, tx, sx)
                                        ry: tendsto_real(lambda i: power(f(i, y), v), power(g(y), v), net) = by(L.reallim_rpow, ty, sy)
                                        rm: tendsto_real(lambda i: power(f(i, x), u) * power(f(i, y), v), power(g(x), u) * power(g(y), v), net) = by(L.reallim_mul, rx, ry)
                                        g1: g(u * x + v * y) <= power(g(x), u) * power(g(y), v) = by(L.reallim_le, tw, rm, ht, e2)
                                        assert 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v), by(g0, g1)
    al: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= g(u * x + v * y) and g(u * x + v * y) <= power(g(x), u) * power(g(y), v)))))) for v in real) for u in real) for y in real) for x in real) = by(auto)
    assert real_log_convex_on(g, s), by(L.real_log_convex_on_def, al)


NEW += [
    ("agm_2", {
        "name": "rpow_hoelder2", "ty": "thm",
        "vars": {"a": "real", "b": "real", "c": "real", "d": "real", "u": "real", "v": "real"},
        "prop": "0 ≤ a ⟶ 0 ≤ b ⟶ 0 ≤ c ⟶ 0 ≤ d ⟶ 0 ≤ u ⟶ 0 ≤ v ⟶ u + v = 1 ⟶ "
                "a ^ u * b ^ v + c ^ u * d ^ v ≤ (a + c) ^ u * (b + d) ^ v"}),
]


@theorem(theory="transcendentals")
def rpow_hoelder2(a: real, b: real, c: real, d: real, u: real, v: real):
    given(ha=0 <= a, hb=0 <= b, hc=0 <= c, hd=0 <= d, hu=0 <= u, hv=0 <= v, h=u + v == 1)
    show(power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v))
    P = a + c
    Q = b + d
    P0: 0 <= a + c = by(linarith, ha, hc)
    Q0: 0 <= b + d = by(linarith, hb, hd)
    pu: 0 <= power(a + c, u) = by(L.rpow_pos_le, P0)
    qv: 0 <= power(b + d, v) = by(L.rpow_pos_le, Q0)
    R: 0 <= power(a + c, u) * power(b + d, v) = by(L.real_le_mul, pu, qv)
    if u == 0:
        uz: u == 0
        v1: v == 1 = by(linarith, uz, h)
        z0: power(a, u) == power(a, real(0)) = by(uz)
        z1: power(c, u) == power(c, real(0)) = by(uz)
        z2: power(a + c, u) == power(a + c, real(0)) = by(uz)
        a0: power(a, real(0)) == 1 = by(L.rpow_0)
        c0: power(c, real(0)) == 1 = by(L.rpow_0)
        s0: power(a + c, real(0)) == 1 = by(L.rpow_0)
        bv0: power(b, v) == power(b, real(1)) = by(v1)
        bv1: power(b, real(1)) == b = by(L.rpow_1)
        bv: power(b, v) == b = by(bv0, bv1)
        dv0: power(d, v) == power(d, real(1)) = by(v1)
        dv1: power(d, real(1)) == d = by(L.rpow_1)
        dv: power(d, v) == d = by(dv0, dv1)
        qq0: power(b + d, v) == power(b + d, real(1)) = by(v1)
        qq1: power(b + d, real(1)) == b + d = by(L.rpow_1)
        qq: power(b + d, v) == b + d = by(qq0, qq1)
        au: power(a, u) == 1 = by(z0, a0)
        cu: power(c, u) == 1 = by(z1, c0)
        su: power(a + c, u) == 1 = by(z2, s0)
        k1: power(a, u) * power(b, v) == 1 * b = by(au, bv)
        k2: power(c, u) * power(d, v) == 1 * d = by(cu, dv)
        k3: power(a + c, u) * power(b + d, v) == 1 * (b + d) = by(su, qq)
        l: power(a, u) * power(b, v) + power(c, u) * power(d, v) == b + d = by(linarith, k1, k2)
        r: power(a + c, u) * power(b + d, v) == b + d = by(linarith, k3)
        assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(linarith, l, r)
    if v == 0:
        vz: v == 0
        u1: u == 1 = by(linarith, vz, h)
        z0: power(b, v) == power(b, real(0)) = by(vz)
        z1: power(d, v) == power(d, real(0)) = by(vz)
        z2: power(b + d, v) == power(b + d, real(0)) = by(vz)
        b0: power(b, real(0)) == 1 = by(L.rpow_0)
        d0: power(d, real(0)) == 1 = by(L.rpow_0)
        s0: power(b + d, real(0)) == 1 = by(L.rpow_0)
        au0: power(a, u) == power(a, real(1)) = by(u1)
        au1: power(a, real(1)) == a = by(L.rpow_1)
        au: power(a, u) == a = by(au0, au1)
        cu0: power(c, u) == power(c, real(1)) = by(u1)
        cu1: power(c, real(1)) == c = by(L.rpow_1)
        cu: power(c, u) == c = by(cu0, cu1)
        pp0: power(a + c, u) == power(a + c, real(1)) = by(u1)
        pp1: power(a + c, real(1)) == a + c = by(L.rpow_1)
        pp: power(a + c, u) == a + c = by(pp0, pp1)
        bu: power(b, v) == 1 = by(z0, b0)
        du: power(d, v) == 1 = by(z1, d0)
        su: power(b + d, v) == 1 = by(z2, s0)
        k1: power(a, u) * power(b, v) == a * 1 = by(au, bu)
        k2: power(c, u) * power(d, v) == c * 1 = by(cu, du)
        k3: power(a + c, u) * power(b + d, v) == (a + c) * 1 = by(pp, su)
        l: power(a, u) * power(b, v) + power(c, u) * power(d, v) == a + c = by(linarith, k1, k2)
        r: power(a + c, u) * power(b + d, v) == a + c = by(linarith, k3)
        assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(linarith, l, r)
    if not (u == 0):
        un: not (u == 0)
        if not (v == 0):
            vn: not (v == 0)
            if a + c == 0:
                pz: a + c == 0
                az: a == 0 = by(linarith, pz, ha, hc)
                cz: c == 0 = by(linarith, pz, ha, hc)
                x1: power(a, u) == 0 = by(L.rpow_eq_0, az, un)
                x2: power(c, u) == 0 = by(L.rpow_eq_0, cz, un)
                k1: power(a, u) * power(b, v) == 0 * power(b, v) = by(x1)
                k2: power(c, u) * power(d, v) == 0 * power(d, v) = by(x2)
                z1: 0 * power(b, v) == 0 = by(ring)
                z2: 0 * power(d, v) == 0 = by(ring)
                l: power(a, u) * power(b, v) + power(c, u) * power(d, v) == 0 = by(linarith, k1, k2, z1, z2)
                assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(linarith, l, R)
            if b + d == 0:
                qz: b + d == 0
                bz: b == 0 = by(linarith, qz, hb, hd)
                dz: d == 0 = by(linarith, qz, hb, hd)
                x1: power(b, v) == 0 = by(L.rpow_eq_0, bz, vn)
                x2: power(d, v) == 0 = by(L.rpow_eq_0, dz, vn)
                k1: power(a, u) * power(b, v) == power(a, u) * 0 = by(x1)
                k2: power(c, u) * power(d, v) == power(c, u) * 0 = by(x2)
                z1: power(a, u) * 0 == 0 = by(ring)
                z2: power(c, u) * 0 == 0 = by(ring)
                l: power(a, u) * power(b, v) + power(c, u) * power(d, v) == 0 = by(linarith, k1, k2, z1, z2)
                assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(linarith, l, R)
            if not (a + c == 0):
                pn: not (a + c == 0)
                if not (b + d == 0):
                    qn: not (b + d == 0)
                    pp: 0 < a + c = by(arith, P0, pn)
                    qp: 0 < b + d = by(arith, Q0, qn)
                    g1: a / (a + c) >= 0 = by(L.real_ge_divide, ha, pp)
                    g2: b / (b + d) >= 0 = by(L.real_ge_divide, hb, qp)
                    g3: c / (a + c) >= 0 = by(L.real_ge_divide, hc, pp)
                    g4: d / (b + d) >= 0 = by(L.real_ge_divide, hd, qp)
                    h1: 0 <= a / (a + c) = by(linarith, g1)
                    h2: 0 <= b / (b + d) = by(linarith, g2)
                    h3: 0 <= c / (a + c) = by(linarith, g3)
                    h4: 0 <= d / (b + d) = by(linarith, g4)
                    m1: power(a / (a + c), u) * power(b / (b + d), v) <= u * (a / (a + c)) + v * (b / (b + d)) = by(L.agm_2, h1, h2, hu, hv, h)
                    m2: power(c / (a + c), u) * power(d / (b + d), v) <= u * (c / (a + c)) + v * (d / (b + d)) = by(L.agm_2, h3, h4, hu, hv, h)
                    ip: real_inverse(a + c) * (a + c) == 1 = by(L.real_mul_linv, pn)
                    iq: real_inverse(b + d) * (b + d) == 1 = by(L.real_mul_linv, qn)
                    da: a / (a + c) == a * real_inverse(a + c) = by(L.real_divide_def)
                    dc: c / (a + c) == c * real_inverse(a + c) = by(L.real_divide_def)
                    db: b / (b + d) == b * real_inverse(b + d) = by(L.real_divide_def)
                    dd: d / (b + d) == d * real_inverse(b + d) = by(L.real_divide_def)
                    s1: u * (a * real_inverse(a + c)) + v * (b * real_inverse(b + d)) + (u * (c * real_inverse(a + c)) + v * (d * real_inverse(b + d))) == u * (real_inverse(a + c) * (a + c)) + v * (real_inverse(b + d) * (b + d)) = by(ring)
                    s4: u * 1 + v * 1 == u + v = by(ring)
                    s5: u * (a / (a + c)) + v * (b / (b + d)) + (u * (c / (a + c)) + v * (d / (b + d))) == 1 = by(da, db, dc, dd, s1, ip, iq, s4, h)
                    tot: power(a / (a + c), u) * power(b / (b + d), v) + power(c / (a + c), u) * power(d / (b + d), v) <= 1 = by(linarith, m1, m2, s5)
                    e1: (a + c) * (a / (a + c)) == a = by(L.real_div_lmul, pn)
                    e2: (b + d) * (b / (b + d)) == b = by(L.real_div_lmul, qn)
                    e3: (a + c) * (c / (a + c)) == c = by(L.real_div_lmul, pn)
                    e4: (b + d) * (d / (b + d)) == d = by(L.real_div_lmul, qn)
                    r1: power((a + c) * (a / (a + c)), u) == power(a + c, u) * power(a / (a + c), u) = by(L.rpow_mul)
                    r2: power((b + d) * (b / (b + d)), v) == power(b + d, v) * power(b / (b + d), v) = by(L.rpow_mul)
                    r3: power((a + c) * (c / (a + c)), u) == power(a + c, u) * power(c / (a + c), u) = by(L.rpow_mul)
                    r4: power((b + d) * (d / (b + d)), v) == power(b + d, v) * power(d / (b + d), v) = by(L.rpow_mul)
                    k1: power(a, u) == power(a + c, u) * power(a / (a + c), u) = by(r1, e1)
                    k2: power(b, v) == power(b + d, v) * power(b / (b + d), v) = by(r2, e2)
                    k3: power(c, u) == power(a + c, u) * power(c / (a + c), u) = by(r3, e3)
                    k4: power(d, v) == power(b + d, v) * power(d / (b + d), v) = by(r4, e4)
                    j1: power(a, u) * power(b, v) == (power(a + c, u) * power(a / (a + c), u)) * (power(b + d, v) * power(b / (b + d), v)) = by(k1, k2)
                    j2: (power(a + c, u) * power(a / (a + c), u)) * (power(b + d, v) * power(b / (b + d), v)) == (power(a + c, u) * power(b + d, v)) * (power(a / (a + c), u) * power(b / (b + d), v)) = by(ring)
                    j3: power(c, u) * power(d, v) == (power(a + c, u) * power(c / (a + c), u)) * (power(b + d, v) * power(d / (b + d), v)) = by(k3, k4)
                    j4: (power(a + c, u) * power(c / (a + c), u)) * (power(b + d, v) * power(d / (b + d), v)) == (power(a + c, u) * power(b + d, v)) * (power(c / (a + c), u) * power(d / (b + d), v)) = by(ring)
                    j5: (power(a + c, u) * power(b + d, v)) * (power(a / (a + c), u) * power(b / (b + d), v) + power(c / (a + c), u) * power(d / (b + d), v)) == (power(a + c, u) * power(b + d, v)) * (power(a / (a + c), u) * power(b / (b + d), v)) + (power(a + c, u) * power(b + d, v)) * (power(c / (a + c), u) * power(d / (b + d), v)) = by(ring)
                    sum_: power(a, u) * power(b, v) + power(c, u) * power(d, v) == (power(a + c, u) * power(b + d, v)) * (power(a / (a + c), u) * power(b / (b + d), v) + power(c / (a + c), u) * power(d / (b + d), v)) = by(linarith, j1, j2, j3, j4, j5)
                    le: (power(a + c, u) * power(b + d, v)) * (power(a / (a + c), u) * power(b / (b + d), v) + power(c / (a + c), u) * power(d / (b + d), v)) <= (power(a + c, u) * power(b + d, v)) * 1 = by(L.real_le_lmul, R, tot)
                    r1_: (power(a + c, u) * power(b + d, v)) * 1 == power(a + c, u) * power(b + d, v) = by(ring)
                    assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(linarith, sum_, le, r1_)
                assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(auto)
            assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(auto)
        assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(auto)
    assert power(a, u) * power(b, v) + power(c, u) * power(d, v) <= power(a + c, u) * power(b + d, v), by(auto)


@theorem(theory="transcendentals")
def real_cauchy_hadamard_radius(a: Fn[nat, real], b: real, k: Set[nat], x: real):
    given(hl=has_limsup(lambda n: root(n, abs(a(n))), b, within(sequentially, k)), hb=b * abs(x) < 1)
    show(real_summable(k, lambda n: a(n) * power(x, n)))
    d: real_summable(k, lambda n: abs(of_nat(n) * a(n) * power(x, n - 1))) = by(L.real_cauchy_hadamard_radius_absconv_derivative, hl, hb)
    g: real_summable(k, lambda n: abs(of_nat(n) * a(n) * power(x, n - 1)) * abs(x)) = by(L.real_summable_rmul, d)
    for n in nat:
        if 1 <= n:
            if n in k:
                h1: 1 <= n
                k2: 1 + (n - 1) == n = by(linarith, h1)
                p0: power(x, 1 + (n - 1)) == power(x, 1) * power(x, n - 1) = by(L.real_pow_add)
                p1: power(x, 1) == x = by(L.real_pow_1)
                p2: power(x, n) == x * power(x, n - 1) = by(k2, p0, p1)
                e0: (of_nat(n) * a(n) * power(x, n - 1)) * x == real(n) * (a(n) * (x * power(x, n - 1))) = by(ring)
                e1: (of_nat(n) * a(n) * power(x, n - 1)) * x == real(n) * (a(n) * power(x, n)) = by(e0, p2)
                m1: abs((of_nat(n) * a(n) * power(x, n - 1)) * x) == abs(of_nat(n) * a(n) * power(x, n - 1)) * abs(x) = by(L.real_abs_mul)
                m2: abs(real(n) * (a(n) * power(x, n))) == abs(real(n)) * abs(a(n) * power(x, n)) = by(L.real_abs_mul)
                m3: abs(real(n)) == real(n) = by(L.real_abs_nat)
                nr0: real(nat(1)) <= real(n) = by(L.real_of_nat_le, h1)
                one: real(nat(1)) == 1 = by(compute)
                nr: 1 <= real(n) = by(nr0, one)
                ap: 0 <= abs(a(n) * power(x, n)) = by(L.real_abs_pos)
                m4: abs(a(n) * power(x, n)) * 1 <= abs(a(n) * power(x, n)) * real(n) = by(L.real_le_lmul, ap, nr)
                r: abs(a(n) * power(x, n)) * 1 == abs(a(n) * power(x, n)) = by(ring)
                e2: abs((of_nat(n) * a(n) * power(x, n - 1)) * x) == abs(real(n) * (a(n) * power(x, n))) = by(e1)
                e3: abs(a(n) * power(x, n)) * real(n) == real(n) * abs(a(n) * power(x, n)) = by(ring)
                e4: abs(of_nat(n) * a(n) * power(x, n - 1)) * abs(x) == abs(a(n) * power(x, n)) * real(n) = by(m1, e2, m2, m3, e3)
                assert abs(a(n) * power(x, n)) <= abs(of_nat(n) * a(n) * power(x, n - 1)) * abs(x), by(e4, m4, r)
    al: all(implies(n >= 1, implies(n in k, abs(a(n) * power(x, n)) <= abs(of_nat(n) * a(n) * power(x, n - 1)) * abs(x))) for n in nat) = by(auto)
    ex: any(all(implies(i >= N, implies(i in k, abs(a(i) * power(x, i)) <= abs(of_nat(i) * a(i) * power(x, i - 1)) * abs(x))) for i in nat) for N in nat) = by(witness=1)
    assert real_summable(k, lambda n: a(n) * power(x, n)), by(L.real_summable_comparison, g, ex)


@theorem(theory="transcendentals")
def real_cauchy_hadamard_radius_uniform_derivative(a: Fn[nat, real], b: real, k: Set[nat], s: Set[real]):
    given(hl=has_limsup(lambda n: root(n, abs(a(n))), b, within(sequentially, k)), hc=real_compact(s),
          hb=all(implies(x in s, b * abs(x) < 1) for x in real))
    show(any(all(implies(0 < e, any(all(all(implies((N <= n) & (x in s), abs(sum(k & nat_interval(0, n), lambda i: of_nat(i) * a(i) * power(x, i - 1)) - l(x)) < e) for x in real) for n in nat) for N in nat)) for e in real) for l in real_functions))
    if s == set():
        r0: (0 <= real(0)) & (b * 0 < 1) = by(arith)
        for x in real:
            if x in s:
                bad: abs(x) <= 0 = by(auto, L.member_empty_simp)
        r0x: ((0 <= real(0)) & (b * 0 < 1)) & all(implies(x in s, abs(x) <= 0) for x in real) = L.conjI
        some_r: any(((0 <= r) & (b * r < 1)) & all(implies(x in s, abs(x) <= r) for x in real) for r in real) = by(witness=0)
    else:
        c: real_continuous_on(abs, s) = L.real_continuous_on_abs
        top: any((x in s) & all(implies(y in s, abs(y) <= abs(x)) for y in real) for x in real) = L.real_continuous_attains_sup
        x0 = choose(top)
        xin: x0 in s = L.conjD1
        xtop: all(implies(y in s, abs(y) <= abs(x0)) for y in real) = L.conjD2
        r1: 0 <= abs(x0) = L.real_abs_pos
        r2: b * abs(x0) < 1 = hb
        r3: (0 <= abs(x0)) & (b * abs(x0) < 1) = L.conjI
        r4: ((0 <= abs(x0)) & (b * abs(x0) < 1)) & all(implies(x in s, abs(x) <= abs(x0)) for x in real) = by(L.conjI, r3, xtop)
        some_r: any(((0 <= r) & (b * r < 1)) & all(implies(x in s, abs(x) <= r) for x in real) for r in real) = by(witness=abs(x0))
    r = choose(some_r)
    rr: (0 <= r) & (b * r < 1) = L.conjD1
    r_pos: 0 <= r = L.conjD1
    r_in: b * r < 1 = L.conjD2
    r_top: all(implies(x in s, abs(x) <= r) for x in real) = L.conjD2
    ar: abs(r) == r = by(arith, r_pos)
    rb: b * abs(r) < 1 = by(ar, r_in)
    summable: real_summable(k, lambda n: abs(of_nat(n) * a(n) * power(r, n - 1))) = by(L.real_cauchy_hadamard_radius_absconv_derivative, hl, rb)
    total: any(real_sums(lambda n: abs(of_nat(n) * a(n) * power(r, n - 1)), l, k) for l in real) = by(L.real_summable_def, summable)
    for i in nat:
        for x in real:
            if 0 <= i:
                if i in k:
                    if x in s:
                        xr: abs(x) <= r = r_top
                        q0: 0 <= abs(x) = L.real_abs_pos
                        q1: power(abs(x), i - 1) <= power(r, i - 1) = L.real_pow_le2
                        q2: 0 <= abs(of_nat(i) * a(i)) = L.real_abs_pos
                        q3: abs(of_nat(i) * a(i)) * power(abs(x), i - 1) <= abs(of_nat(i) * a(i)) * power(r, i - 1) = L.real_le_lmul
                        q4: abs(of_nat(i) * a(i) * power(x, i - 1)) == abs(of_nat(i) * a(i)) * abs(power(x, i - 1)) = by(L.real_abs_mul)
                        q4b: abs(power(x, i - 1)) == power(abs(x), i - 1) = by(L.real_abs_pow)
                        q5: abs(of_nat(i) * a(i) * power(r, i - 1)) == abs(of_nat(i) * a(i)) * abs(power(r, i - 1)) = by(L.real_abs_mul)
                        q6: abs(power(r, i - 1)) == power(abs(r), i - 1) = by(L.real_abs_pow)
                        q7: power(abs(r), i - 1) == power(r, i - 1) = by(ar)
                        q8: abs(of_nat(i) * a(i) * power(x, i - 1)) == abs(of_nat(i) * a(i)) * power(abs(x), i - 1) = by(q4, q4b)
                        q9: abs(of_nat(i) * a(i) * power(r, i - 1)) == abs(of_nat(i) * a(i)) * power(r, i - 1) = by(q5, q6, q7)
                        q10: abs(of_nat(i) * a(i) * power(x, i - 1)) <= abs(of_nat(i) * a(i) * power(r, i - 1)) = by(linarith, q3, q8, q9)
    dominated: any(all(all(implies(N <= i, implies(i in k, implies(x in s, abs(of_nat(i) * a(i) * power(x, i - 1)) <= abs(of_nat(i) * a(i) * power(r, i - 1))))) for x in real) for i in nat) for N in nat) = by(witness=0)
    uniform: any(all(implies(0 < e, any(all(all(implies(N <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: of_nat(j) * a(j) * power(x, j - 1)) - l(x)) < e)) for x in real) for i in nat) for N in nat)) for e in real) for l in real_functions) = L.real_series_comparison_uniform(total, dominated)
    l = choose(uniform)
    for e in real:
        if 0 < e:
            near: any(all(all(implies(N <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: of_nat(j) * a(j) * power(x, j - 1)) - l(x)) < e)) for x in real) for i in nat) for N in nat) = all(implies(0 < e, any(all(all(implies(N <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: of_nat(j) * a(j) * power(x, j - 1)) - l(x)) < e)) for x in real) for i in nat) for N in nat)) for e in real)
            N0 = choose(near)
            close: all(all(implies(N0 <= i, implies(x in s, abs(sum(k & nat_interval(0, i), lambda j: of_nat(j) * a(j) * power(x, j - 1)) - l(x)) < e)) for x in real) for i in nat)
            for n in nat:
                for x in real:
                    if (N0 <= n) & (x in s):
                        c1: N0 <= n = L.conjD1
                        c2: x in s = L.conjD2
                        c3: abs(sum(k & nat_interval(0, n), lambda i: of_nat(i) * a(i) * power(x, i - 1)) - l(x)) < e = close
            some: any(all(all(implies((N <= n) & (x in s), abs(sum(k & nat_interval(0, n), lambda i: of_nat(i) * a(i) * power(x, i - 1)) - l(x)) < e) for x in real) for n in nat) for N in nat) = by(witness=N0)
    return by(witness=l)
