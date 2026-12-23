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
