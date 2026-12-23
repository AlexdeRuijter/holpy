# ruff: noqa: F821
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
    ch: sin(0) == sin(-0) == -sin(0) = by(L.real_neg_0, L.sin_neg)
    assert sin(0) == 0, by(linarith, ch)


@theorem(theory="transcendentals")
def cos_at_zero_one():
    show(cos(0) == 1)
    s0: sin(0) == 0 = L.sin_at_zero
    assert cos(2 * 0) == 2 * power(cos(0), 2) - 1, by(L.cos_double_cos)
    assert cos(2 * 0) == cos(0), by(L.real_mul_rzero)
    assert power(sin(0), 2) + power(cos(0), 2) == 1, by(L.sin_circle)
    assert power(sin(0), 2) == 0, by(nlinarith, s0)
    assert cos(0) == 1, by(linarith)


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


NEW = [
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
