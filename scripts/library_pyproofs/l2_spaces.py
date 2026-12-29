# ruff: noqa
"""Proofs of the ``l2_spaces`` theorems: the square integrable functions of a measure form a
Hilbert space, and the functions of a smaller sigma algebra are a complete subspace of it."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
L2SET = TConst('set', TVar('a'))
L2FUN = TFun(TVar('a'), RealType)
register_domain('l2sets')(lambda _c, _e: Domain(L2SET))
register_domain('l2funs')(lambda _c, _e: Domain(L2FUN))
register_domain('l2seqs')(lambda _c, _e: Domain(TFun(NatType, L2FUN)))
register_domain('l2natfuns')(lambda _c, _e: Domain(TFun(NatType, NatType)))
register_domain('l2coeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))


@theorem(theory='l2_spaces')
def l2_mem(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real]):
    "A function is in L2 when it is measurable and its square is integrable."
    show((X in iset(l2_space(D, m))) == (random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real)))
    s: iset(l2_space(D, m)) == {Y for Y in l2funs if random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real)} = by((L.iset_def, L.l2_space_def, L.pair_fst_def_1))
    e: (X in {Y for Y in l2funs if random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real)}) == (random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real)) = L.member_collect
    return by(s, e)


@theorem(theory='l2_spaces')
def l2_inner(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    "The inner product of L2 is the integral of the product."
    show(inner(l2_space(D, m), X, Y) == lebesgue_integral(D, m, lambda w: X(w) * Y(w)))
    return by((L.inner_def, L.l2_space_def, L.pair_snd_def_1))


@theorem(theory='l2_spaces')
def l2_mem_intro(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "A measurable function with an integrable square is in L2."
    rv, hr = given(random_var(measurable_sets(D), X), has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r))
    show(X in iset(l2_space(D, m)))
    ex: any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(hr, witness=r)
    return by(l2_mem(D, m, X), L.conjI(rv, ex))


@theorem(theory='l2_spaces')
def l2_product_integrable(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    "The product of two functions of L2 is integrable, since 2 |x y| <= x^2 + y^2."
    hx, hy = given(X in iset(l2_space(D, m)), Y in iset(l2_space(D, m)))
    show(any(has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), r) for r in real) and has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), inner(l2_space(D, m), X, Y)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D, m, X), hx)
    py: random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real) = by(l2_mem(D, m, Y), hy)
    p, hp = choose(L.conjD2(px))
    q, hq = choose(L.conjD2(py))
    g = L.lint_measure(hp)
    sg = L.sigma_algebra_measurable_sets(g)
    s = L.lebesgue_integral_add(hp, hq)
    t = L.lebesgue_integral_scale(s, c=real(1) / 2)
    rv: random_var(measurable_sets(D), lambda w: X(w) * Y(w)) = L.rv_mult(sg, L.conjD1(px), L.conjD1(py))
    for w in a:
        z1: 0 <= (X(w) - Y(w)) * (X(w) - Y(w)) = L.real_le_square
        z2: 0 <= (X(w) + Y(w)) * (X(w) + Y(w)) = L.real_le_square
        e1: (X(w) - Y(w)) * (X(w) - Y(w)) == X(w) * X(w) - 2 * (X(w) * Y(w)) + Y(w) * Y(w) = ring
        e2: (X(w) + Y(w)) * (X(w) + Y(w)) == X(w) * X(w) + 2 * (X(w) * Y(w)) + Y(w) * Y(w) = ring
        e3: real(1) / 2 * (X(w) * X(w) + Y(w) * Y(w)) == (X(w) * X(w) + Y(w) * Y(w)) / 2 = ring
        lo: -(real(1) / 2 * (X(w) * X(w) + Y(w) * Y(w))) <= X(w) * Y(w) = linarith(z2, e2, e3)
        hi: X(w) * Y(w) <= real(1) / 2 * (X(w) * X(w) + Y(w) * Y(w)) = linarith(z1, e1, e3)
    ex = L.lebesgue_integral_dominated(t, rv, lo, hi)
    r, hr = choose(ex)
    eq: lebesgue_integral(D, m, lambda w: X(w) * Y(w)) == r = L.lebesgue_integral_eq(hr)
    ii: inner(l2_space(D, m), X, Y) == r = by(l2_inner(D, m, X, Y), eq)
    at: has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), inner(l2_space(D, m), X, Y)) = by(ii, hr)
    return L.conjI(ex, at)


@theorem(theory='l2_spaces')
def l2_inner_value(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real):
    "An integral of the product is the inner product."
    h = given(has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), r))
    show(inner(l2_space(D, m), X, Y) == r)
    eq: lebesgue_integral(D, m, lambda w: X(w) * Y(w)) == r = L.lebesgue_integral_eq(h)
    return by(l2_inner(D, m, X, Y), eq)


@theorem(theory='l2_spaces')
def l2_add_in(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    hx, hy = given(X in iset(l2_space(D, m)), Y in iset(l2_space(D, m)))
    show(X + Y in iset(l2_space(D, m)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D, m, X), hx)
    py: random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real) = by(l2_mem(D, m, Y), hy)
    p, hp = choose(L.conjD2(px))
    q, hq = choose(L.conjD2(py))
    xy = L.conjD2(l2_product_integrable(hx, hy))
    g = L.lint_measure(hp)
    sg = L.sigma_algebra_measurable_sets(g)
    rv: random_var(measurable_sets(D), lambda w: X(w) + Y(w)) = L.rv_add(sg, L.conjD1(px), L.conjD1(py))
    s1 = L.lebesgue_integral_add(L.lebesgue_integral_add(hp, hq), L.lebesgue_integral_scale(xy, c=2))
    for w in a:
        at: (X + Y)(w) == X(w) + Y(w) = L.vec_plus_at
        e: X(w) * X(w) + Y(w) * Y(w) + 2 * (X(w) * Y(w)) == (X(w) + Y(w)) * (X(w) + Y(w)) = ring
        e2: X(w) * X(w) + Y(w) * Y(w) + 2 * (X(w) * Y(w)) == (X + Y)(w) * (X + Y)(w) = by(e, at)
        v: X(w) + Y(w) == (X + Y)(w) = linarith(at)
    rf: p + q + 2 * inner(l2_space(D, m), X, Y) == p + q + 2 * inner(l2_space(D, m), X, Y) = L.eq_refl
    sq: has_lebesgue_integral(D, m, lambda w: (X + Y)(w) * (X + Y)(w), p + q + 2 * inner(l2_space(D, m), X, Y)) = L.lint_same(s1, e2, rf)
    rv2: random_var(measurable_sets(D), X + Y) = L.rv_same(rv, v)
    return l2_mem_intro(rv2, sq)


@theorem(theory='l2_spaces')
def l2_scale_in(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], c: real):
    hx = given(X in iset(l2_space(D, m)))
    show(scale(c, X) in iset(l2_space(D, m)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D, m, X), hx)
    p, hp = choose(L.conjD2(px))
    g = L.lint_measure(hp)
    sg = L.sigma_algebra_measurable_sets(g)
    rv: random_var(measurable_sets(D), lambda w: c * X(w)) = L.rv_scale(sg, L.conjD1(px))
    s1 = L.lebesgue_integral_scale(hp, c=c * c)
    for w in a:
        at: scale(c, X)(w) == c * X(w) = L.vec_scale_at
        e: c * c * (X(w) * X(w)) == (c * X(w)) * (c * X(w)) = ring
        e2: c * c * (X(w) * X(w)) == scale(c, X)(w) * scale(c, X)(w) = by(e, at)
        v: c * X(w) == scale(c, X)(w) = linarith(at)
    rf: c * c * p == c * c * p = L.eq_refl
    sq: has_lebesgue_integral(D, m, lambda w: scale(c, X)(w) * scale(c, X)(w), c * c * p) = L.lint_same(s1, e2, rf)
    rv2: random_var(measurable_sets(D), scale(c, X)) = L.rv_same(rv, v)
    return l2_mem_intro(rv2, sq)


@theorem(theory='l2_spaces')
def is_ispace_l2_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The square integrable functions with the integral of the product are an inner product space."
    h = given(is_measure(D, m))
    show(is_ispace(l2_space(D, m)))
    H = l2_space(D, m)
    r0: is_vset(Set[real].univ) = L.is_vset_real
    f0: is_vset(Set[Fn[a, real]].univ) = L.is_vset_fun(r0)
    z: 0 <= real(0) = linarith
    e0 = L.conjD1(L.measure_empty(h))
    z1 = L.lebesgue_integral_indicator(h, e0, z)
    for w in a:
        ne0: ~(w in Set[a]()) = L.member_empty
        i0: (real(0) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne0)
        z4: 0 * (real(0) if w in Set[a]() else 0) == 0 = L.real_mul_lzero
        z5: (real(0) if w in Set[a]() else 0) * (real(0) if w in Set[a]() else 0) == 0 * (real(0) if w in Set[a]() else 0) = by(i0)
        zq: 0 * (real(0) if w in Set[a]() else 0) == (real(0) if w in Set[a]() else 0) * (real(0) if w in Set[a]() else 0) = linarith(z4, z5)
    sg = L.sigma_algebra_measurable_sets(h)
    z2 = L.lebesgue_integral_scale(z1, c=real(0))
    rf: 0 * (0 * m(Set[a]())) == 0 * (0 * m(Set[a]())) = L.eq_refl
    z3: has_lebesgue_integral(D, m, lambda w: (real(0) if w in Set[a]() else 0) * (real(0) if w in Set[a]() else 0), 0 * (0 * m(Set[a]()))) = L.lint_same(z2, zq, rf)
    zrv: random_var(measurable_sets(D), lambda w: real(0) if w in Set[a]() else 0) = L.random_var_measurable_sets(z1)
    zin = l2_mem_intro(zrv, z3)
    ne: any(X in iset(H) for X in l2funs) = by(zin, witness=lambda w: real(0) if w in Set[a]() else 0)
    for X in l2funs:
        for Y in l2funs:
            if X in iset(H):
                if Y in iset(H):
                    cl = l2_add_in(D, m, X, Y)
            addc: implies(X in iset(H), implies(Y in iset(H), X + Y in iset(H))) = auto(cl)
        for c in real:
            if X in iset(H):
                sc = l2_scale_in(D, m, X, c)
            scl: implies(X in iset(H), scale(c, X) in iset(H)) = auto(sc)
    addcs: all(implies(X in iset(H), implies(Y in iset(H), X + Y in iset(H))) for X in l2funs for Y in l2funs) = auto(addc)
    scls: all(implies(X in iset(H), scale(c, X) in iset(H)) for c in real for X in l2funs) = auto(scl)
    vs: is_vset(iset(H)) = L.vs_subset(f0, ne, addcs, scls)
    for X in l2funs:
        for Y in l2funs:
            if X in iset(H):
                xin: X in iset(H)
                if Y in iset(H):
                    yin: Y in iset(H)
                    for w in a:
                        ce: X(w) * Y(w) == Y(w) * X(w) = ring
                    fe: Fn[a, real](lambda w: X(w) * Y(w)) == Fn[a, real](lambda w: Y(w) * X(w)) = L.extension(ce)
                    i1: inner(H, X, Y) == lebesgue_integral(D, m, lambda w: X(w) * Y(w)) = l2_inner(D, m, X, Y)
                    i2: inner(H, Y, X) == lebesgue_integral(D, m, lambda w: Y(w) * X(w)) = l2_inner(D, m, Y, X)
                    c: inner(H, X, Y) == inner(H, Y, X) = by(i1, i2, fe)
                    for Z in l2funs:
                        if Z in iset(H):
                            zi: Z in iset(H)
                            xz = L.conjD2(l2_product_integrable(xin, zi))
                            yz = L.conjD2(l2_product_integrable(yin, zi))
                            s = L.lebesgue_integral_add(xz, yz)
                            for w in a:
                                at: (X + Y)(w) == X(w) + Y(w) = L.vec_plus_at
                                e: X(w) * Z(w) + Y(w) * Z(w) == (X(w) + Y(w)) * Z(w) = ring
                                e2: X(w) * Z(w) + Y(w) * Z(w) == (X + Y)(w) * Z(w) = by(e, at)
                            rf: inner(H, X, Z) + inner(H, Y, Z) == inner(H, X, Z) + inner(H, Y, Z) = L.eq_refl
                            s2: has_lebesgue_integral(D, m, lambda w: (X + Y)(w) * Z(w), inner(H, X, Z) + inner(H, Y, Z)) = L.lint_same(s, e2, rf)
                            ad: inner(H, X + Y, Z) == inner(H, X, Z) + inner(H, Y, Z) = l2_inner_value(s2)
                        add_: implies(Z in iset(H), inner(H, X + Y, Z) == inner(H, X, Z) + inner(H, Y, Z)) = auto(ad)
                    for k in real:
                        xy = L.conjD2(l2_product_integrable(xin, yin))
                        t = L.lebesgue_integral_scale(xy, c=k)
                        for w in a:
                            at: scale(k, X)(w) == k * X(w) = L.vec_scale_at
                            e: k * (X(w) * Y(w)) == (k * X(w)) * Y(w) = ring
                            e2: k * (X(w) * Y(w)) == scale(k, X)(w) * Y(w) = by(e, at)
                        rf: k * inner(H, X, Y) == k * inner(H, X, Y) = L.eq_refl
                        t2: has_lebesgue_integral(D, m, lambda w: scale(k, X)(w) * Y(w), k * inner(H, X, Y)) = L.lint_same(t, e2, rf)
                        sm: inner(H, scale(k, X), Y) == k * inner(H, X, Y) = l2_inner_value(t2)
            comm: implies(X in iset(H), implies(Y in iset(H), inner(H, X, Y) == inner(H, Y, X))) = auto(c)
            adds: implies(X in iset(H), implies(Y in iset(H), all(implies(Z in iset(H), inner(H, X + Y, Z) == inner(H, X, Z) + inner(H, Y, Z)) for Z in l2funs))) = auto(add_)
            sms: implies(X in iset(H), implies(Y in iset(H), all(inner(H, scale(k, X), Y) == k * inner(H, X, Y) for k in real))) = auto(sm)
        if X in iset(H):
            xin2: X in iset(H)
            xx = L.conjD2(l2_product_integrable(xin2, xin2))
            for w in a:
                sqw: 0 <= X(w) * X(w) = L.real_le_square
            pe: expect_pos(D, m, lambda w: X(w) * X(w), inner(H, X, X)) = L.lint_nonneg_pos(xx, sqw)
            pn: 0 <= inner(H, X, X) = L.measure_pos_nonneg(h, pe, sqw)
        pos: implies(X in iset(H), 0 <= inner(H, X, X)) = auto(pn)
    c_: all(implies(X in iset(H), implies(Y in iset(H), inner(H, X, Y) == inner(H, Y, X))) for X in l2funs for Y in l2funs) = auto(comm)
    a_: all(implies(X in iset(H), implies(Y in iset(H), implies(Z in iset(H), inner(H, X + Y, Z) == inner(H, X, Z) + inner(H, Y, Z)))) for X in l2funs for Y in l2funs for Z in l2funs) = auto(adds)
    s_: all(implies(X in iset(H), implies(Y in iset(H), inner(H, scale(k, X), Y) == k * inner(H, X, Y))) for k in real for X in l2funs for Y in l2funs) = auto(sms)
    p_: all(implies(X in iset(H), 0 <= inner(H, X, X)) for X in l2funs) = auto(pos)
    return by(L.is_ispace_def, L.conjI(vs, L.conjI(c_, L.conjI(a_, L.conjI(s_, p_)))))


# --- completeness --------------------------------------------------------------------------------


@theorem(theory='l2_spaces')
def l2_diff_square(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    "The difference of two functions of L2 is measurable and its square is integrable."
    hx, hy = given(X in iset(l2_space(D, m)), Y in iset(l2_space(D, m)))
    show(random_var(measurable_sets(D), lambda w: X(w) - Y(w)) and has_lebesgue_integral(D, m, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), inner(l2_space(D, m), X - Y, X - Y)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D, m, X), hx)
    py: random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real) = by(l2_mem(D, m, Y), hy)
    p, hp = choose(L.conjD2(px))
    g = L.lint_measure(hp)
    sg = L.sigma_algebra_measurable_sets(g)
    rv: random_var(measurable_sets(D), lambda w: X(w) - Y(w)) = L.rv_sub(sg, L.conjD1(px), L.conjD1(py))
    isp = is_ispace_l2_space(g)
    d: X - Y in iset(l2_space(D, m)) = L.hilbert_sub_in(isp, hx, hy)
    at = L.conjD2(l2_product_integrable(d, d))
    for w in a:
        e: (X - Y)(w) == X(w) - Y(w) = L.vec_minus_at
        v: (X - Y)(w) * (X - Y)(w) == (X(w) - Y(w)) * (X(w) - Y(w)) = by(e)
    rf: inner(l2_space(D, m), X - Y, X - Y) == inner(l2_space(D, m), X - Y, X - Y) = L.eq_refl
    sq: has_lebesgue_integral(D, m, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), inner(l2_space(D, m), X - Y, X - Y)) = L.lint_same(at, v, rf)
    return L.conjI(rv, sq)


@theorem(theory='l2_spaces')
def l2_square_level(e: real, t: real):
    h = given(0 < e)
    show((e * e <= abs(t * t)) == (e <= abs(t)))
    ab: abs(t * t) == abs(t) * abs(t) = L.real_abs_mul
    t0: 0 <= abs(t) = L.real_abs_pos
    e0: 0 <= e = linarith(h)
    if e <= abs(t):
        k: e <= abs(t)
        s1: e * e <= e * abs(t) = L.real_le_lmul(e0, k)
        d0: 0 <= abs(t) - e = linarith(k)
        d1: 0 <= (abs(t) - e) * abs(t) = L.real_le_mul(d0, t0)
        d2: (abs(t) - e) * abs(t) == abs(t) * abs(t) - e * abs(t) = ring
        s2: e * abs(t) <= abs(t) * abs(t) = linarith(d1, d2)
        s3: e * e <= abs(t * t) = linarith(s1, s2, ab)
        res: (e * e <= abs(t * t)) == (e <= abs(t)) = by(auto, s3, k)
    else:
        k: ~(e <= abs(t))
        k1: abs(t) < e = linarith(k)
        s1: abs(t) * abs(t) <= abs(t) * e = L.real_le_lmul(t0, L.real_lt_imp_le(k1))
        d0: 0 < e - abs(t) = linarith(k1)
        d1: 0 < (e - abs(t)) * e = L.real_lt_mul(d0, h)
        d2: (e - abs(t)) * e == e * e - abs(t) * e = ring
        s2: abs(t) * e < e * e = linarith(d1, d2)
        s3: ~(e * e <= abs(t * t)) = linarith(s1, s2, ab)
        res: (e * e <= abs(t * t)) == (e <= abs(t)) = by(auto, s3, k)
    return res


@theorem(theory='l2_spaces')
def l2_cauchy_in_measure(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real"):
    "A Cauchy sequence of L2 is Cauchy in measure, by Chebyshev's inequality."
    h, mem, cau = given(is_measure(D, m), all(X(n) in iset(l2_space(D, m)) for n in nat),
        all(implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (X(i, w) - X(j, w)) * (X(i, w) - X(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) for ep in real))
    show(all(implies(0 < e, all(implies(0 < d, any(all(implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) for N in nat)) for d in real)) for e in real))
    for e in real:
        for d in real:
            if 0 < e:
                ep0: 0 < e
                if 0 < d:
                    dp: 0 < d
                    c0: 0 < e * e = L.real_lt_mul(ep0, ep0)
                    epp: 0 < e * e * d = L.real_lt_mul(c0, dp)
                    N, hN = choose(cau(e * e * d))
                    for p in nat:
                        for q in nat:
                            if N <= p:
                                np: N <= p
                                if N <= q:
                                    nq: N <= q
                                    ex: any(has_lebesgue_integral(D, m, lambda w: (X(p, w) - X(q, w)) * (X(p, w) - X(q, w)), v) and v < e * e * d for v in real) = by(hN(p, q), np, nq)
                                    v, hv = choose(ex)
                                    iv = L.conjD1(hv)
                                    lt: v < e * e * d = L.conjD2(hv)
                                    for w in a:
                                        sq: 0 <= (X(p, w) - X(q, w)) * (X(p, w) - X(q, w)) = L.real_le_square
                                        ab: abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w))) == (X(p, w) - X(q, w)) * (X(p, w) - X(q, w)) = L.real_abs_pos_eq(sq)
                                        ab2: (X(p, w) - X(q, w)) * (X(p, w) - X(q, w)) == abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w))) = linarith(ab)
                                    rf: v == v = L.eq_refl
                                    iva: has_lebesgue_integral(D, m, lambda w: abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w))), v) = L.lint_same(iv, ab2, rf)
                                    mk = L.markov_inequality(iva, c0)
                                    for w in a:
                                        c1: (w in {w for w in a if e * e <= abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w)))}) == (e * e <= abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w)))) = L.member_collect
                                        c2: (w in {w for w in a if e <= abs(X(p, w) - X(q, w))}) == (e <= abs(X(p, w) - X(q, w))) = L.member_collect
                                        c3: (e * e <= abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w)))) == (e <= abs(X(p, w) - X(q, w))) = l2_square_level(e, X(p, w) - X(q, w))
                                        c4: (w in {w for w in a if e * e <= abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w)))}) == (w in {w for w in a if e <= abs(X(p, w) - X(q, w))}) = by(c1, c2, c3)
                                    seq: {w for w in a if e * e <= abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w)))} == {w for w in a if e <= abs(X(p, w) - X(q, w))} = L.member_ext(c4)
                                    mk1 = L.conjD1(mk)
                                    mk2 = L.conjD2(mk)
                                    mD: {w for w in a if e <= abs(X(p, w) - X(q, w))} in D = by(seq, mk1)
                                    cm: e * e * m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= v = by(seq, mk2)
                                    if d < m({w for w in a if e <= abs(X(p, w) - X(q, w))}):
                                        big: d < m({w for w in a if e <= abs(X(p, w) - X(q, w))})
                                        d0: 0 < m({w for w in a if e <= abs(X(p, w) - X(q, w))}) - d = linarith(big)
                                        d1: 0 < e * e * (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) - d) = L.real_lt_mul(c0, d0)
                                        d2: e * e * (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) - d) == e * e * m({w for w in a if e <= abs(X(p, w) - X(q, w))}) - e * e * d = ring
                                        s1: e * e * d < e * e * m({w for w in a if e <= abs(X(p, w) - X(q, w))}) = linarith(d1, d2)
                                        bot: false = linarith(s1, cm, lt)
                                    nb: ~(d < m({w for w in a if e <= abs(X(p, w) - X(q, w))})) = by(blast, bot)
                                    md: m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d = linarith(nb)
                                    res: ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d) = L.conjI(mD, md)
                            t: implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) = auto(res)
                    al: all(implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) = auto(t)
                    exn: any(all(implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) for N in nat) = by(al, witness=N)
                u: implies(0 < d, any(all(implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) for N in nat)) = auto(exn)
        f: implies(0 < e, all(implies(0 < d, any(all(implies(N <= p, implies(N <= q, ({w for w in a if e <= abs(X(p, w) - X(q, w))} in D) and (m({w for w in a if e <= abs(X(p, w) - X(q, w))}) <= d))) for p in nat for q in nat) for N in nat)) for d in real)) = auto(u)
    return auto(f)


@theorem(theory='l2_spaces')
def l2_cauchy_limit(D: Set[Set[a]], m: "'a set ⇒ real", X: "nat ⇒ 'a ⇒ real"):
    "A Cauchy sequence of L2 has a limit in L2, and a subsequence converges to it almost everywhere."
    h, mem, cau = given(is_measure(D, m), all(X(n) in iset(l2_space(D, m)) for n in nat),
        all(implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (X(i, w) - X(j, w)) * (X(i, w) - X(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) for ep in real))
    show(any((Z in iset(l2_space(D, m))) and (all(implies(0 < ep, any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat)) for ep in real)
        and any(all(r(k) < r(Suc(k)) for k in nat) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) for r in l2natfuns)) for Z in l2funs))
    sg = L.sigma_algebra_measurable_sets(h)
    for n in nat:
        hn: X(n) in iset(l2_space(D, m)) = mem
        pn: random_var(measurable_sets(D), X(n)) and any(has_lebesgue_integral(D, m, lambda w: X(n, w) * X(n, w), r) for r in real) = by(l2_mem(D, m, X(n)), hn)
        rvn: random_var(measurable_sets(D), X(n)) = L.conjD1(pn)
    rvs: all(random_var(measurable_sets(D), X(n)) for n in nat) = auto(rvn)
    cim = l2_cauchy_in_measure(h, mem, cau)
    lim = L.converges_in_measure_cauchy(h, rvs, cim)
    Z, hZ = choose(lim)
    rvZ: random_var(measurable_sets(D), Z) = L.conjD1(hZ)
    sub = L.riesz_subsequence(h, L.conjD2(hZ))
    r, hr = choose(sub)
    inc: all(r(k) < r(Suc(k)) for k in nat) = L.conjD1(hr)
    ae: almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) = L.conjD2(L.conjD2(hr))
    for k in nat:
        ik: r(k) < r(Suc(k)) = inc
        ek: Suc(k) == k + 1 = by(arith)
        ik1: r(k) < r(k + 1) = by(ek, ik)
    incp: all(r(k) < r(k + 1) for k in nat) = auto(ik1)

    for ep in real:
        if 0 < ep:
            epos: 0 < ep
            N, hN = choose(cau(ep))
            for n in nat:
                if N <= n:
                    nN: N <= n
                    xn: X(n) in iset(l2_space(D, m)) = mem
                    for k in nat:
                        xk: X(r(k)) in iset(l2_space(D, m)) = mem
                        dk = L.conjD2(l2_diff_square(xn, xk))
                        exk: any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w)), v) for v in real) = by(dk, witness=inner(l2_space(D, m), X(n) - X(r(k)), X(n) - X(r(k))))
                    exs: all(any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w)), v) for v in real) for k in nat) = auto(exk)
                    sk: any(all(has_lebesgue_integral(D, m, lambda w: (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w)), p(k)) for k in nat) for p in l2coeffs) = by(L.skolem_thm, exs)
                    p, hp = choose(sk)

                    def U(k: nat, w: a):
                        return (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w))

                    def V(w: a):
                        return (X(n, w) - Z(w)) * (X(n, w) - Z(w))

                    for k in nat:
                        pk: has_lebesgue_integral(D, m, U(k), p(k)) = by(hp)
                        for w in a:
                            nn: 0 <= U(k, w) = L.real_le_square
                        nns: all(0 <= U(k, w) for w in a) = auto(nn)
                        aen: almost_everywhere(D, m, lambda w: 0 <= U(k, w)) = L.ae_all(h, nns)
                    pks: all(has_lebesgue_integral(D, m, U(k), p(k)) for k in nat) = auto(pk)
                    aens: all(almost_everywhere(D, m, lambda w: 0 <= U(k, w)) for k in nat) = auto(aen)
                    rvd: random_var(measurable_sets(D), lambda w: X(n, w) - Z(w)) = L.rv_sub(sg, rvs(n), rvZ)
                    rvV: random_var(measurable_sets(D), lambda w: V(w)) = L.rv_square(sg, rvd)
                    for w in a:
                        if seq_lim(lambda k: X(r(k), w), Z(w)):
                            sl: seq_lim(lambda k: X(r(k), w), Z(w))
                            sq: seq_lim(lambda k: (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w)), (X(n, w) - Z(w)) * (X(n, w) - Z(w))) = L.cond_seq_sq(sl, c=X(n, w))
                            sq2: seq_lim(lambda k: U(k, w), V(w)) = by(sq)
                        imp: implies(seq_lim(lambda k: X(r(k), w), Z(w)), seq_lim(lambda k: U(k, w), V(w))) = auto(sq2)
                    imps: all(implies(seq_lim(lambda k: X(r(k), w), Z(w)), seq_lim(lambda k: U(k, w), V(w))) for w in a) = auto(imp)
                    aeV: almost_everywhere(D, m, lambda w: seq_lim(lambda k: U(k, w), V(w))) = L.ae_mono(ae, imps)
                    for dd in real:
                        for K in nat:
                            if ep < dd:
                                dg: ep < dd
                                k = N + K
                                kl: k <= r(k) = L.modes_le_of_increasing(incp)
                                g1: N <= r(k) = by(arith, kl)
                                ex: any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w)), v) and v < ep for v in real) = by(hN(n, r(k)), nN, g1)
                                v, hv = choose(ex)
                                pkk: has_lebesgue_integral(D, m, lambda w: (X(n, w) - X(r(k), w)) * (X(n, w) - X(r(k), w)), p(k)) = hp
                                uq: p(k) == v = L.lebesgue_integral_unique(pkk, L.conjD1(hv))
                                vl: v < ep = L.conjD2(hv)
                                le: p(k) <= dd = linarith(uq, vl, dg)
                                kk: K <= k = by(arith)
                                wit: any(K <= j and p(j) <= dd for j in nat) = by(L.conjI(kk, le), witness=k)
                            t: implies(ep < dd, any(K <= j and p(j) <= dd for j in nat)) = auto(wit)
                    bnd: all(implies(ep < dd, all(any(K <= j and p(j) <= dd for j in nat) for K in nat)) for dd in real) = auto(t)
                    ft = L.fatou_limit(h, pks, aens, rvV, aeV, bnd)
                    z, hz = choose(ft)
                    zi: has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), z) = L.conjD1(hz)
                    res: any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real) = by(hz, witness=z)
                u: implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real)) = auto(res)
            al: all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) = auto(u)
            exn: any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat) = by(al, witness=N)
        imp0: implies(0 < ep, any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat)) = auto(exn)
    conv: all(implies(0 < ep, any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (X(n, w) - Z(w)) * (X(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat)) for ep in real) = auto(imp0)

    one: 0 < real(1) = linarith
    N1, hN1 = choose(conv(real(1)))
    n1: N1 <= N1 = by(arith)
    exd: any(has_lebesgue_integral(D, m, lambda w: (X(N1, w) - Z(w)) * (X(N1, w) - Z(w)), d) and d <= 1 for d in real) = by(hN1(N1), n1)
    d1, hd1 = choose(exd)
    rvd1: random_var(measurable_sets(D), lambda w: X(N1, w) - Z(w)) = L.rv_sub(sg, rvs(N1), rvZ)
    dm = l2_mem_intro(rvd1, L.conjD1(hd1))
    xm: X(N1) in iset(l2_space(D, m)) = mem
    zz = l2_diff_square(xm, dm)
    for w in a:
        e: X(N1, w) - (X(N1, w) - Z(w)) == Z(w) = ring
        e2: (X(N1, w) - (X(N1, w) - Z(w))) * (X(N1, w) - (X(N1, w) - Z(w))) == Z(w) * Z(w) = by(e)
    q = inner(l2_space(D, m), X(N1) - (lambda w: X(N1, w) - Z(w)), X(N1) - (lambda w: X(N1, w) - Z(w)))
    rf: q == q = L.eq_refl
    zsq: has_lebesgue_integral(D, m, lambda w: Z(w) * Z(w), q) = L.lint_same(L.conjD2(zz), e2, rf)
    zin = l2_mem_intro(rvZ, zsq)
    sb: any(all(r(k) < r(Suc(k)) for k in nat) and almost_everywhere(D, m, lambda w: seq_lim(lambda k: X(r(k), w), Z(w))) for r in l2natfuns) = by(L.conjI(inc, ae), witness=r)
    return by(L.conjI(zin, L.conjI(conv, sb)), witness=Z)


@theorem(theory='l2_spaces')
def is_hilbert_l2_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The square integrable functions of a measure are a Hilbert space (Riesz-Fischer)."
    h = given(is_measure(D, m))
    show(is_hilbert(l2_space(D, m)))
    H = l2_space(D, m)
    V = inner_nspace(H)
    isp: is_ispace(H) = is_ispace_l2_space(h)
    sv: is_nspace(V) = L.is_nspace_inner_nspace(isp)
    nv: nset(V) == iset(H) = L.hilbert_nset(H)
    for u in l2seqs:
        if ncauchy(V, u):
            cu: ncauchy(V, u)
            cd = L.ncauchy_def(cu)
            inV: all(u(n) in nset(V) for n in nat) = L.conjD1(cd)
            cauV = L.conjD2(cd)
            for n in nat:
                i0: u(n) in nset(V) = inV
                i1: u(n) in iset(H) = by(nv, i0)
            mem: all(u(n) in iset(l2_space(D, m)) for n in nat) = auto(i1)
            for ep in real:
                if 0 < ep:
                    epos: 0 < ep
                    e = min(ep, real(1))
                    e0: 0 < e = by(arith, epos)
                    e1: e <= 1 = by(arith)
                    e2: e <= ep = by(arith)
                    cx = cauV(e)
                    cy: any(all(implies(N <= i, implies(N <= j, nnorm(V, u(i) - u(j)) < e)) for i in nat for j in nat) for N in nat) = by(cx, e0)
                    N, hN = choose(cy)
                    for i in nat:
                        for j in nat:
                            if N <= i:
                                ni: N <= i
                                if N <= j:
                                    nj: N <= j
                                    ui: u(i) in iset(H) = mem
                                    uj: u(j) in iset(H) = mem
                                    df: u(i) - u(j) in iset(H) = L.hilbert_sub_in(isp, ui, uj)
                                    nm: nnorm(V, u(i) - u(j)) < e = by(hN(i, j), ni, nj)
                                    nsq: nnorm(V, u(i) - u(j)) * nnorm(V, u(i) - u(j)) == inner(H, u(i) - u(j), u(i) - u(j)) = L.hilbert_norm_sq(isp, df)
                                    n0: 0 <= nnorm(V, u(i) - u(j)) = L.hilbert_norm_nonneg(isp, df)
                                    n1: nnorm(V, u(i) - u(j)) <= 1 = linarith(nm, e1)
                                    p1: nnorm(V, u(i) - u(j)) * nnorm(V, u(i) - u(j)) <= nnorm(V, u(i) - u(j)) * 1 = L.real_le_lmul(n0, n1)
                                    p2: nnorm(V, u(i) - u(j)) * 1 == nnorm(V, u(i) - u(j)) = ring
                                    lt: inner(H, u(i) - u(j), u(i) - u(j)) < ep = linarith(nsq, p1, p2, nm, e2)
                                    iv = L.conjD2(l2_diff_square(ui, uj))
                                    wit: any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real) = by(L.conjI(iv, lt), witness=inner(H, u(i) - u(j), u(i) - u(j)))
                            t: implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) = auto(wit)
                    al: all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) = auto(t)
                    exn: any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat) = by(al, witness=N)
                c0: implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) = auto(exn)
            cau: all(implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) for ep in real) = auto(c0)
            lim = l2_cauchy_limit(h, mem, cau)
            Z, hZ = choose(lim)
            zin: Z in iset(H) = L.conjD1(hZ)
            conv = L.conjD1(L.conjD2(hZ))
            zV: Z in nset(V) = by(nv, zin)
            for e in real:
                if 0 < e:
                    epos: 0 < e
                    h0: 0 < e / 2 = linarith(epos)
                    q0: 0 < e / 2 * (e / 2) = L.real_lt_mul(h0, h0)
                    cx = conv(e / 2 * (e / 2))
                    cy: any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= e / 2 * (e / 2) for d in real)) for n in nat) for N in nat) = by(cx, q0)
                    N, hN = choose(cy)
                    for n in nat:
                        if N <= n:
                            nn: N <= n
                            un: u(n) in iset(H) = mem
                            df: u(n) - Z in iset(H) = L.hilbert_sub_in(isp, un, zin)
                            ex: any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= e / 2 * (e / 2) for d in real) = by(hN(n), nn)
                            d, hd = choose(ex)
                            iv = L.conjD2(l2_diff_square(un, zin))
                            uq: inner(H, u(n) - Z, u(n) - Z) == d = L.lebesgue_integral_unique(iv, L.conjD1(hd))
                            dle: d <= e / 2 * (e / 2) = L.conjD2(hd)
                            nsq: nnorm(V, u(n) - Z) * nnorm(V, u(n) - Z) == inner(H, u(n) - Z, u(n) - Z) = L.hilbert_norm_sq(isp, df)
                            n0: 0 <= nnorm(V, u(n) - Z) = L.hilbert_norm_nonneg(isp, df)
                            if e / 2 < nnorm(V, u(n) - Z):
                                big: e / 2 < nnorm(V, u(n) - Z)
                                h1: 0 <= e / 2 = linarith(h0)
                                p1: e / 2 * (e / 2) <= e / 2 * nnorm(V, u(n) - Z) = L.real_le_lmul(h1, L.real_lt_imp_le(big))
                                pos: 0 < nnorm(V, u(n) - Z) = linarith(big, h0)
                                d0: 0 < nnorm(V, u(n) - Z) - e / 2 = linarith(big)
                                d1: 0 < (nnorm(V, u(n) - Z) - e / 2) * nnorm(V, u(n) - Z) = L.real_lt_mul(d0, pos)
                                d2: (nnorm(V, u(n) - Z) - e / 2) * nnorm(V, u(n) - Z) == nnorm(V, u(n) - Z) * nnorm(V, u(n) - Z) - e / 2 * nnorm(V, u(n) - Z) = ring
                                p2: e / 2 * nnorm(V, u(n) - Z) < nnorm(V, u(n) - Z) * nnorm(V, u(n) - Z) = linarith(d1, d2)
                                bot: false = linarith(p1, p2, nsq, uq, dle)
                            nb: ~(e / 2 < nnorm(V, u(n) - Z)) = by(blast, bot)
                            le: nnorm(V, u(n) - Z) <= e / 2 = linarith(nb)
                            fin: nnorm(V, u(n) - Z) < e = linarith(le, h0)
                        t: implies(N <= n, nnorm(V, u(n) - Z) < e) = auto(fin)
                    al: all(implies(N <= n, nnorm(V, u(n) - Z) < e) for n in nat) = auto(t)
                    exn: any(all(implies(N <= n, nnorm(V, u(n) - Z) < e) for n in nat) for N in nat) = by(al, witness=N)
                c0: implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - Z) < e) for n in nat) for N in nat)) = auto(exn)
            near: all(implies(0 < e, any(all(implies(N <= n, nnorm(V, u(n) - Z) < e) for n in nat) for N in nat)) for e in real) = auto(c0)
            eq = L.banach_nlimit_sequentially(sv, inV, zV)
            nl: nlimit(V, u, Z, sequentially) = by(eq, near)
            fin2: any((l in nset(V)) and nlimit(V, u, l, sequentially) for l in l2funs) = by(L.conjI(zV, nl), witness=Z)
        imp: implies(ncauchy(V, u), any((l in nset(V)) and nlimit(V, u, l, sequentially) for l in l2funs)) = auto(fin2)
    all_: all(implies(ncauchy(V, u), any((l in nset(V)) and nlimit(V, u, l, sequentially) for l in l2funs)) for u in l2seqs) = auto(imp)
    bn: is_banach(V) = by(L.is_banach_def, L.conjI(sv, all_))
    return by(L.is_hilbert_def, L.conjI(isp, bn))
