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
