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
register_domain('l2nsets')(lambda _c, _e: Domain(TConst('set', NatType)))
register_domain('l2nfuns')(lambda _c, _e: Domain(TFun(NatType, RealType)))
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
    return by(l2_mem(D=D, m=m, X=X), L.conjI(rv, ex))


@theorem(theory='l2_spaces')
def l2_product_integrable(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    "The product of two functions of L2 is integrable, since 2 |x y| <= x^2 + y^2."
    hx, hy = given(X in iset(l2_space(D, m)), Y in iset(l2_space(D, m)))
    show(any(has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), r) for r in real) and has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), inner(l2_space(D, m), X, Y)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D=D, m=m, X=X), hx)
    py: random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real) = by(l2_mem(D=D, m=m, X=Y), hy)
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
    ii: inner(l2_space(D, m), X, Y) == r = by(l2_inner(D=D, m=m, X=X, Y=Y), eq)
    at: has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), inner(l2_space(D, m), X, Y)) = by(ii, hr)
    return L.conjI(ex, at)


@theorem(theory='l2_spaces')
def l2_inner_value(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real):
    "An integral of the product is the inner product."
    h = given(has_lebesgue_integral(D, m, lambda w: X(w) * Y(w), r))
    show(inner(l2_space(D, m), X, Y) == r)
    eq: lebesgue_integral(D, m, lambda w: X(w) * Y(w)) == r = L.lebesgue_integral_eq(h)
    return by(l2_inner(D=D, m=m, X=X, Y=Y), eq)


@theorem(theory='l2_spaces')
def l2_add_in(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    hx, hy = given(X in iset(l2_space(D, m)), Y in iset(l2_space(D, m)))
    show(X + Y in iset(l2_space(D, m)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D=D, m=m, X=X), hx)
    py: random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real) = by(l2_mem(D=D, m=m, X=Y), hy)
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
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D=D, m=m, X=X), hx)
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
def is_semi_ispace_l2_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The square integrable functions with the integral of the product are an inner product space."
    h = given(is_measure(D, m))
    show(is_semi_ispace(l2_space(D, m)))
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
                    cl = l2_add_in(D=D, m=m, X=X, Y=Y)
            addc: implies(X in iset(H), implies(Y in iset(H), X + Y in iset(H))) = auto(cl)
        for c in real:
            if X in iset(H):
                sc = l2_scale_in(D=D, m=m, X=X, c=c)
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
                    i1: inner(H, X, Y) == lebesgue_integral(D, m, lambda w: X(w) * Y(w)) = l2_inner(D=D, m=m, X=X, Y=Y)
                    i2: inner(H, Y, X) == lebesgue_integral(D, m, lambda w: Y(w) * X(w)) = l2_inner(D=D, m=m, X=Y, Y=X)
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
    return by(L.is_semi_ispace_def, L.conjI(vs, L.conjI(c_, L.conjI(a_, L.conjI(s_, p_)))))


# --- completeness --------------------------------------------------------------------------------


@theorem(theory='l2_spaces')
def l2_diff_square(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real]):
    "The difference of two functions of L2 is measurable and its square is integrable."
    hx, hy = given(X in iset(l2_space(D, m)), Y in iset(l2_space(D, m)))
    show(random_var(measurable_sets(D), lambda w: X(w) - Y(w)) and has_lebesgue_integral(D, m, lambda w: (X(w) - Y(w)) * (X(w) - Y(w)), inner(l2_space(D, m), X - Y, X - Y)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D=D, m=m, X=X), hx)
    py: random_var(measurable_sets(D), Y) and any(has_lebesgue_integral(D, m, lambda w: Y(w) * Y(w), r) for r in real) = by(l2_mem(D=D, m=m, X=Y), hy)
    p, hp = choose(L.conjD2(px))
    g = L.lint_measure(hp)
    sg = L.sigma_algebra_measurable_sets(g)
    rv: random_var(measurable_sets(D), lambda w: X(w) - Y(w)) = L.rv_sub(sg, L.conjD1(px), L.conjD1(py))
    isp = is_semi_ispace_l2_space(g)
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
                                        c3: (e * e <= abs((X(p, w) - X(q, w)) * (X(p, w) - X(q, w)))) == (e <= abs(X(p, w) - X(q, w))) = l2_square_level(e=e, t=X(p, w) - X(q, w))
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
        pn: random_var(measurable_sets(D), X(n)) and any(has_lebesgue_integral(D, m, lambda w: X(n, w) * X(n, w), r) for r in real) = by(l2_mem(D=D, m=m, X=X(n)), hn)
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
def l2_cauchy_integrals(D: Set[Set[a]], m: "'a set ⇒ real", u: "nat ⇒ 'a ⇒ real"):
    "A Cauchy sequence for the L2 norm has small integrals of the squared differences."
    h, cu = given(is_measure(D, m), ncauchy(inner_nspace(l2_space(D, m)), u))
    show(all(u(n) in iset(l2_space(D, m)) for n in nat) and all(implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) for ep in real))
    H = l2_space(D, m)
    V = inner_nspace(H)
    isp: is_semi_ispace(H) = is_semi_ispace_l2_space(h)
    nv: nset(V) == iset(H) = L.hilbert_nset(H)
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
    return L.conjI(mem, cau)


@theorem(theory='l2_spaces')
def l2_nlimit_integrals(D: Set[Set[a]], m: "'a set ⇒ real", u: "nat ⇒ 'a ⇒ real", Z: Fn[a, real]):
    "Small integrals of the squared differences give the limit for the L2 norm."
    h, mem, zin, conv = given(is_measure(D, m), all(u(n) in iset(l2_space(D, m)) for n in nat), Z in iset(l2_space(D, m)),
        all(implies(0 < ep, any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat)) for ep in real))
    show(nlimit(inner_nspace(l2_space(D, m)), u, Z, sequentially))
    H = l2_space(D, m)
    V = inner_nspace(H)
    isp: is_semi_ispace(H) = is_semi_ispace_l2_space(h)
    sv: is_semi_nspace(V) = L.is_semi_nspace_inner_nspace(isp)
    nv: nset(V) == iset(H) = L.hilbert_nset(H)
    for n in nat:
        i0: u(n) in iset(H) = mem
        i1: u(n) in nset(V) = by(nv, i0)
    inV: all(u(n) in nset(V) for n in nat) = auto(i1)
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
    return by(eq, near)


@theorem(theory='l2_spaces')
def is_semi_hilbert_l2_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The square integrable functions of a measure are a Hilbert space (Riesz-Fischer)."
    h = given(is_measure(D, m))
    show(is_semi_hilbert(l2_space(D, m)))
    H = l2_space(D, m)
    V = inner_nspace(H)
    isp: is_semi_ispace(H) = is_semi_ispace_l2_space(h)
    sv: is_semi_nspace(V) = L.is_semi_nspace_inner_nspace(isp)
    nv: nset(V) == iset(H) = L.hilbert_nset(H)
    for u in l2seqs:
        if ncauchy(V, u):
            cu: ncauchy(V, u)
            ci = l2_cauchy_integrals(h, cu)
            mem = L.conjD1(ci)
            lim = l2_cauchy_limit(h, mem, L.conjD2(ci))
            Z, hZ = choose(lim)
            zin: Z in iset(H) = L.conjD1(hZ)
            zV: Z in nset(V) = by(nv, zin)
            nl: nlimit(V, u, Z, sequentially) = l2_nlimit_integrals(h, mem, zin, L.conjD1(L.conjD2(hZ)))
            fin2: any((l in nset(V)) and nlimit(V, u, l, sequentially) for l in l2funs) = by(L.conjI(zV, nl), witness=Z)
        imp: implies(ncauchy(V, u), any((l in nset(V)) and nlimit(V, u, l, sequentially) for l in l2funs)) = auto(fin2)
    all_: all(implies(ncauchy(V, u), any((l in nset(V)) and nlimit(V, u, l, sequentially) for l in l2funs)) for u in l2seqs) = auto(imp)
    bn: is_semi_banach(V) = by(L.is_semi_banach_def, L.conjI(sv, all_))
    return by(L.is_semi_hilbert_def, L.conjI(isp, bn))


# --- the functions of a smaller sigma algebra ------------------------------------------------------


@theorem(theory='l2_spaces')
def l2_le_abs(x: real):
    show(x <= abs(x))
    d: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    if 0 <= x:
        k: 0 <= x
        i: (x if 0 <= x else -x) == x = L.if_P(k)
        r1: x <= abs(x) = linarith(d, i)
    else:
        k: ~(0 <= x)
        i: (x if 0 <= x else -x) == -x = L.if_not_P(k)
        r2: x <= abs(x) = linarith(d, i, k)
    return by(blast, r1, r2)


@theorem(theory='l2_spaces')
def l2_quotient_le(x: real, y: real):
    hx, hp = given(0 < x, 1 <= x * y)
    show(real(1) / x <= y)
    l2_one: 0 < real(1) = L.real_lt_01
    q: 0 < real(1) / x = L.real_lt_div(l2_one, hx)
    nz: ~(x == 0) = linarith(hx)
    e: x * (real(1) / x) == 1 = L.real_div_lmul(nz)
    if y < real(1) / x:
        big: y < real(1) / x
        d0: 0 < real(1) / x - y = linarith(big)
        d1: 0 < x * (real(1) / x - y) = L.real_lt_mul(hx, d0)
        d2: x * (real(1) / x - y) == x * (real(1) / x) - x * y = ring
        bot: false = linarith(d1, d2, e, hp)
    nb: ~(y < real(1) / x) = by(blast, bot)
    return linarith(nb)


@theorem(theory='l2_spaces')
def l2_rv_from_levels(F: Set[Set[a]], Z: Fn[a, real]):
    "A function whose levels away from 0 are in a sigma algebra is measurable for it."
    sg, lv = given(sigma_algebra(F), all(implies(0 < c, ({w for w in a if c <= Z(w)} in F) and ({w for w in a if Z(w) <= -c} in F)) for c in real))
    show(random_var(F, Z))
    sd = L.sigma_algebra_def(sg)
    uin: Set[a].univ in F = L.conjD1(sd)
    comp = L.conjD1(L.conjD2(sd))
    uni = L.conjD2(L.conjD2(sd))
    for c in real:
        if c < 0:
            neg: c < 0
            mc: 0 < -c = linarith(neg)
            l0: ({w for w in a if -c <= Z(w)} in F) and ({w for w in a if Z(w) <= -(-c)} in F) = by(lv, mc)
            l1: {w for w in a if Z(w) <= -(-c)} in F = L.conjD2(l0)
            for w in a:
                m1: (w in {w for w in a if Z(w) <= -(-c)}) == (Z(w) <= -(-c)) = L.member_collect
                m2: (w in {w for w in a if Z(w) <= c}) == (Z(w) <= c) = L.member_collect
                eq: -(-c) == c = ring
                m3: (w in {w for w in a if Z(w) <= -(-c)}) == (w in {w for w in a if Z(w) <= c}) = by(m1, m2, eq)
            se: {w for w in a if Z(w) <= -(-c)} == {w for w in a if Z(w) <= c} = L.member_ext(m3)
            r1: {w for w in a if Z(w) <= c} in F = by(se, l1)
        else:
            nn: ~(c < 0)
            c0: 0 <= c = linarith(nn)

            def S(n: nat):
                return {w for w in a if c + real(1) / (real(n) + 1) <= Z(w)}

            for n in nat:
                np: 0 <= real(n) = L.real_pos
                p1: 0 < real(n) + 1 = linarith(np)
                o1: 0 < real(1) = L.real_lt_01
                i1: 0 < real(1) / (real(n) + 1) = L.real_lt_div(o1, p1)
                cp: 0 < c + real(1) / (real(n) + 1) = linarith(c0, i1)
                l0: ({w for w in a if c + real(1) / (real(n) + 1) <= Z(w)} in F) and ({w for w in a if Z(w) <= -(c + real(1) / (real(n) + 1))} in F) = by(lv, cp)
                sn: S(n) in F = L.conjD1(l0)
            sns: all(S(n) in F for n in nat) = auto(sn)
            un: {w for w in a if any(w in S(n) for n in nat)} in F = by(uni, sns)
            cm: diff(Set[a].univ, {w for w in a if any(w in S(n) for n in nat)}) in F = by(comp, un)
            for w in a:
                m1: (w in diff(Set[a].univ, {w for w in a if any(w in S(n) for n in nat)})) == ((w in Set[a].univ) and ~(w in {w for w in a if any(w in S(n) for n in nat)})) = L.member_diff
                m2: w in Set[a].univ = L.member_univ
                m3: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                m4: (w in {w for w in a if Z(w) <= c}) == (Z(w) <= c) = L.member_collect
                for n in nat:
                    m5: (w in S(n)) == (c + real(1) / (real(n) + 1) <= Z(w)) = L.member_collect
                if Z(w) <= c:
                    le: Z(w) <= c
                    for n in nat:
                        np: 0 <= real(n) = L.real_pos
                        p1: 0 < real(n) + 1 = linarith(np)
                        o1: 0 < real(1) = L.real_lt_01
                        i1: 0 < real(1) / (real(n) + 1) = L.real_lt_div(o1, p1)
                        no: ~(c + real(1) / (real(n) + 1) <= Z(w)) = linarith(le, i1)
                        m6: (w in S(n)) == (c + real(1) / (real(n) + 1) <= Z(w)) = L.member_collect
                        no2: ~(w in S(n)) = by(m6, no)
                    nos: all(~(w in S(n)) for n in nat) = auto(no2)
                    none: ~any(w in S(n) for n in nat) = by(blast, nos)
                    k1: (w in diff(Set[a].univ, {w for w in a if any(w in S(n) for n in nat)})) == (w in {w for w in a if Z(w) <= c}) = by(auto, m1, m2, m3, m4, le, none)
                else:
                    gt: ~(Z(w) <= c)
                    g1: 0 < Z(w) - c = linarith(gt)
                    ar: any(real(1) / (Z(w) - c) <= real(n) for n in nat) = L.real_arch_simple
                    n0, hn = choose(ar)
                    np0: 0 <= real(n0) = L.real_pos
                    p10: 0 < real(n0) + 1 = linarith(np0)
                    big: real(1) / (Z(w) - c) <= real(n0) + 1 = linarith(hn)
                    nz: ~(Z(w) - c == 0) = linarith(g1)
                    q1: real(1) / (Z(w) - c) * (Z(w) - c) == 1 = L.real_div_rmul(nz)
                    d0: 0 <= real(n0) + 1 - real(1) / (Z(w) - c) = linarith(big)
                    gn: 0 <= Z(w) - c = linarith(g1)
                    d1: 0 <= (real(n0) + 1 - real(1) / (Z(w) - c)) * (Z(w) - c) = L.real_le_mul(d0, gn)
                    d2: (real(n0) + 1 - real(1) / (Z(w) - c)) * (Z(w) - c) == (real(n0) + 1) * (Z(w) - c) - real(1) / (Z(w) - c) * (Z(w) - c) = ring
                    k3: real(1) <= (real(n0) + 1) * (Z(w) - c) = linarith(d1, d2, q1)
                    small: real(1) / (real(n0) + 1) <= Z(w) - c = l2_quotient_le(p10, k3)
                    le2: c + real(1) / (real(n0) + 1) <= Z(w) = linarith(small)
                    in0: w in S(n0) = by(auto, m5, le2)
                    some: any(w in S(n) for n in nat) = by(in0, witness=n0)
                    k2: (w in diff(Set[a].univ, {w for w in a if any(w in S(n) for n in nat)})) == (w in {w for w in a if Z(w) <= c}) = by(auto, m1, m2, m3, m4, gt, some)
                k: (w in diff(Set[a].univ, {w for w in a if any(w in S(n) for n in nat)})) == (w in {w for w in a if Z(w) <= c}) = by(blast, k1, k2)
            se: diff(Set[a].univ, {w for w in a if any(w in S(n) for n in nat)}) == {w for w in a if Z(w) <= c} = L.member_ext(k)
            r2: {w for w in a if Z(w) <= c} in F = by(se, cm)
        r: {w for w in a if Z(w) <= c} in F = by(blast, r1, r2)
    return by(L.random_var_def, r)


@theorem(theory='l2_spaces')
def l2_sub_measure(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]]):
    "The sets of finite measure of a smaller sigma algebra are a measure, and the algebra is measurable for it."
    h, sg, sub = given(is_measure(D, m), sigma_algebra(F), all(implies(A in F, A in measurable_sets(D)) for A in l2sets))
    show(measure_on(F, F & D, m) and is_measure(F & D, m) and all(implies(A in F, A in measurable_sets(F & D)) for A in l2sets))
    mm = L.measure_on_measurable_sets(h)
    mo: measure_on(F, F & D, m) = L.measure_on_sub(mm, sg, sub)
    g: is_measure(F & D, m) = L.conjD1(L.measure_on_parts(mo))
    for A in l2sets:
        if A in F:
            aF: A in F
            aM: A in measurable_sets(D) = by(sub, aF)
            am: all(implies(B in D, A & B in D) for B in l2sets) = by(L.measure_measurable_in, aM)
            for B in l2sets:
                if B in F & D:
                    bE: B in F & D
                    mem: (B in F & D) == ((B in F) and (B in D)) = L.member_inter_iff
                    bF: B in F = by(auto, mem, bE)
                    bD: B in D = by(auto, mem, bE)
                    iF: A & B in F = L.measure_sigma_inter(sg, aF, bF)
                    iD: A & B in D = by(am, bD)
                    mem2: (A & B in F & D) == ((A & B in F) and (A & B in D)) = L.member_inter_iff
                    iE: A & B in F & D = by(auto, mem2, iF, iD)
                c: implies(B in F & D, A & B in F & D) = auto(iE)
            cs: all(implies(B in F & D, A & B in F & D) for B in l2sets) = auto(c)
            res: A in measurable_sets(F & D) = by(L.measure_measurable_in, cs)
        t: implies(A in F, A in measurable_sets(F & D)) = auto(res)
    ts: all(implies(A in F, A in measurable_sets(F & D)) for A in l2sets) = auto(t)
    return L.conjI(mo, L.conjI(g, ts))


@theorem(theory='l2_spaces')
def l2_sub_integral(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]], X: Fn[a, real], r: real):
    "For a measurable function of the smaller algebra the two integrals agree."
    h, sg, sub, rv = given(is_measure(D, m), sigma_algebra(F), all(implies(A in F, A in measurable_sets(D)) for A in l2sets), random_var(F, X))
    show(has_lebesgue_integral(D, m, X, r) == has_lebesgue_integral(F & D, m, X, r))
    mm = L.measure_on_measurable_sets(h)
    p = l2_sub_measure(h, sg, sub)
    mo: measure_on(F, F & D, m) = L.conjD1(p)
    g: is_measure(F & D, m) = L.conjD1(L.conjD2(p))
    e1: has_integral_on(measurable_sets(D), D, m, X, r) == has_integral_on(F, F & D, m, X, r) = L.has_integral_on_sub(mm, sg, sub, rv)
    e2: has_integral_on(measurable_sets(D), D, m, X, r) == has_lebesgue_integral(D, m, X, r) = L.has_integral_on_measurable_sets
    for A in l2sets:
        if A in F & D:
            y: A in F & D
            mem: (A in F & D) == ((A in F) and (A in D)) = L.member_inter_iff
            yD: A in D = by(auto, mem, y)
        in1: implies(A in F & D, A in D) = auto(yD)
        ek: m(A) == m(A) = L.eq_refl
        ag: implies(A in F & D, m(A) == m(A)) = auto(ek)
    ins: all(implies(A in F & D, A in D) for A in l2sets) = auto(in1)
    ags: all(implies(A in F & D, m(A) == m(A)) for A in l2sets) = auto(ag)
    if has_lebesgue_integral(D, m, X, r):
        x: has_lebesgue_integral(D, m, X, r)
        x1: has_integral_on(F, F & D, m, X, r) = by(e1, e2, x)
        f1: has_lebesgue_integral(F & D, m, X, r) = L.conjD2(L.conjD2(L.has_integral_on_parts(x1)))
    if has_lebesgue_integral(F & D, m, X, r):
        y: has_lebesgue_integral(F & D, m, X, r)
        b1: has_lebesgue_integral(D, m, X, r) = L.ae_integral_extend(h, ins, ags, y)
    return by(blast, f1, b1)


@theorem(theory='l2_spaces')
def l2_sub_mem(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]], X: Fn[a, real]):
    "A function of L2 that is measurable for the smaller algebra is in L2 of the smaller measure."
    h, sg, sub, mem, rv = given(is_measure(D, m), sigma_algebra(F), all(implies(A in F, A in measurable_sets(D)) for A in l2sets), X in iset(l2_space(D, m)), random_var(F, X))
    show(X in iset(l2_space(F & D, m)))
    px: random_var(measurable_sets(D), X) and any(has_lebesgue_integral(D, m, lambda w: X(w) * X(w), r) for r in real) = by(l2_mem(D=D, m=m, X=X), mem)
    p, hp = choose(L.conjD2(px))
    rv2: random_var(F, lambda w: X(w) * X(w)) = L.rv_square(sg, rv)
    q = l2_sub_measure(h, sg, sub)
    fm = L.conjD2(L.conjD2(q))
    rvE: random_var(measurable_sets(F & D), X) = L.cond_rv_larger(rv, fm)
    e: has_lebesgue_integral(D, m, lambda w: X(w) * X(w), p) == has_lebesgue_integral(F & D, m, lambda w: X(w) * X(w), p) = l2_sub_integral(h, sg, sub, rv2)
    hq: has_lebesgue_integral(F & D, m, lambda w: X(w) * X(w), p) = by(e, hp)
    return l2_mem_intro(rvE, hq)


@theorem(theory='l2_spaces')
def l2_neg_le_abs(x: real):
    show(-x <= abs(x))
    d: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    if 0 <= x:
        k: 0 <= x
        i: (x if 0 <= x else -x) == x = L.if_P(k)
        r1: -x <= abs(x) = linarith(d, i, k)
    else:
        k: ~(0 <= x)
        i: (x if 0 <= x else -x) == -x = L.if_not_P(k)
        r2: -x <= abs(x) = linarith(d, i)
    return by(blast, r1, r2)


@theorem(theory='l2_spaces')
def l2_sub_levels(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]], Z: Fn[a, real]):
    "A function of L2 of the smaller measure is measurable for the smaller algebra."
    h, sg, sub, mem = given(is_measure(D, m), sigma_algebra(F), all(implies(A in F, A in measurable_sets(D)) for A in l2sets), Z in iset(l2_space(F & D, m)))
    show(random_var(F, Z))
    E = F & D
    q = l2_sub_measure(h, sg, sub)
    g: is_measure(F & D, m) = L.conjD1(L.conjD2(q))
    pz: random_var(measurable_sets(F & D), Z) and any(has_lebesgue_integral(F & D, m, lambda w: Z(w) * Z(w), r) for r in real) = by(l2_mem(D=F & D, m=m, X=Z), mem)
    p, hp = choose(L.conjD2(pz))
    rvZ: random_var(measurable_sets(F & D), Z) = L.conjD1(pz)
    sgE = L.sigma_algebra_measurable_sets(g)
    for w in a:
        nn: 0 <= Z(w) * Z(w) = L.real_le_square
        ab: abs(Z(w) * Z(w)) == Z(w) * Z(w) = L.real_abs_pos_eq(nn)
        ab2: Z(w) * Z(w) == abs(Z(w) * Z(w)) = linarith(ab)
    rf: p == p = L.eq_refl
    ha: has_lebesgue_integral(F & D, m, lambda w: abs(Z(w) * Z(w)), p) = L.lint_same(hp, ab2, rf)
    for c in real:
        if 0 < c:
            cp: 0 < c
            cc: 0 < c * c = L.real_lt_mul(cp, cp)
            mk = L.markov_inequality(ha, cc)
            big: {w for w in a if c * c <= abs(Z(w) * Z(w))} in F & D = L.conjD1(mk)
            up: {w for w in a if c <= Z(w)} in measurable_sets(F & D) = L.rv_ge(sgE, rvZ)
            dn: {w for w in a if Z(w) <= -c} in measurable_sets(F & D) = L.rv_le(rvZ)
            au: all(implies(B in F & D, {w for w in a if c <= Z(w)} & B in F & D) for B in l2sets) = by(L.measure_measurable_in, up)
            ad: all(implies(B in F & D, {w for w in a if Z(w) <= -c} & B in F & D) for B in l2sets) = by(L.measure_measurable_in, dn)
            iu: {w for w in a if c <= Z(w)} & {w for w in a if c * c <= abs(Z(w) * Z(w))} in F & D = by(au, big)
            idn: {w for w in a if Z(w) <= -c} & {w for w in a if c * c <= abs(Z(w) * Z(w))} in F & D = by(ad, big)
            for w in a:
                m1: (w in {w for w in a if c <= Z(w)}) == (c <= Z(w)) = L.member_collect
                m2: (w in {w for w in a if Z(w) <= -c}) == (Z(w) <= -c) = L.member_collect
                m3: (w in {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (c * c <= abs(Z(w) * Z(w))) = L.member_collect
                m4: (w in {w for w in a if c <= Z(w)} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == ((w in {w for w in a if c <= Z(w)}) and (w in {w for w in a if c * c <= abs(Z(w) * Z(w))})) = L.member_inter_iff
                m5: (w in {w for w in a if Z(w) <= -c} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == ((w in {w for w in a if Z(w) <= -c}) and (w in {w for w in a if c * c <= abs(Z(w) * Z(w))})) = L.member_inter_iff
                lv: (c * c <= abs(Z(w) * Z(w))) == (c <= abs(Z(w))) = l2_square_level(cp, t=Z(w))
                ad1: abs(Z(w)) == (Z(w) if 0 <= Z(w) else -Z(w)) = L.real_abs_def
                zu: Z(w) <= abs(Z(w)) = l2_le_abs(x=Z(w))
                if c <= Z(w):
                    k: c <= Z(w)
                    k1: c <= abs(Z(w)) = linarith(k, zu)
                    s1: (w in {w for w in a if c <= Z(w)} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (w in {w for w in a if c <= Z(w)}) = by(auto, m1, m3, m4, lv, k, k1)
                else:
                    k: ~(c <= Z(w))
                    s2: (w in {w for w in a if c <= Z(w)} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (w in {w for w in a if c <= Z(w)}) = by(auto, m1, m4, k)
                su: (w in {w for w in a if c <= Z(w)} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (w in {w for w in a if c <= Z(w)}) = by(blast, s1, s2)
                nl: -Z(w) <= abs(Z(w)) = l2_neg_le_abs(x=Z(w))
                if Z(w) <= -c:
                    k: Z(w) <= -c
                    k1: c <= abs(Z(w)) = linarith(k, nl)
                    t1: (w in {w for w in a if Z(w) <= -c} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (w in {w for w in a if Z(w) <= -c}) = by(auto, m2, m3, m5, lv, k, k1)
                else:
                    k: ~(Z(w) <= -c)
                    t2: (w in {w for w in a if Z(w) <= -c} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (w in {w for w in a if Z(w) <= -c}) = by(auto, m2, m5, k)
                sd: (w in {w for w in a if Z(w) <= -c} & {w for w in a if c * c <= abs(Z(w) * Z(w))}) == (w in {w for w in a if Z(w) <= -c}) = by(blast, t1, t2)
            eu: {w for w in a if c <= Z(w)} & {w for w in a if c * c <= abs(Z(w) * Z(w))} == {w for w in a if c <= Z(w)} = L.member_ext(su)
            ed: {w for w in a if Z(w) <= -c} & {w for w in a if c * c <= abs(Z(w) * Z(w))} == {w for w in a if Z(w) <= -c} = L.member_ext(sd)
            uE: {w for w in a if c <= Z(w)} in F & D = by(eu, iu)
            dE: {w for w in a if Z(w) <= -c} in F & D = by(ed, idn)
            mu: ({w for w in a if c <= Z(w)} in F & D) == (({w for w in a if c <= Z(w)} in F) and ({w for w in a if c <= Z(w)} in D)) = L.member_inter_iff
            md: ({w for w in a if Z(w) <= -c} in F & D) == (({w for w in a if Z(w) <= -c} in F) and ({w for w in a if Z(w) <= -c} in D)) = L.member_inter_iff
            uF: {w for w in a if c <= Z(w)} in F = by(auto, mu, uE)
            dF: {w for w in a if Z(w) <= -c} in F = by(auto, md, dE)
            both: ({w for w in a if c <= Z(w)} in F) and ({w for w in a if Z(w) <= -c} in F) = L.conjI(uF, dF)
        imp: implies(0 < c, ({w for w in a if c <= Z(w)} in F) and ({w for w in a if Z(w) <= -c} in F)) = auto(both)
    lvs: all(implies(0 < c, ({w for w in a if c <= Z(w)} in F) and ({w for w in a if Z(w) <= -c} in F)) for c in real) = auto(imp)
    return l2_rv_from_levels(sg, lvs)


@theorem(theory='l2_spaces')
def l2_measurable_complete(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]]):
    "The functions of L2 that are measurable for a smaller sigma algebra are a complete set."
    h, sg, sub = given(is_measure(D, m), sigma_algebra(F), all(implies(A in F, A in measurable_sets(D)) for A in l2sets))
    show(ncomplete_in(inner_nspace(l2_space(D, m)), {X for X in l2funs if (X in iset(l2_space(D, m))) and random_var(F, X)}))
    C = {X for X in l2funs if (X in iset(l2_space(D, m))) and random_var(F, X)}
    H = l2_space(D, m)
    V = inner_nspace(H)
    isp: is_semi_ispace(H) = is_semi_ispace_l2_space(h)
    nv: nset(V) == iset(H) = L.hilbert_nset(H)
    q = l2_sub_measure(h, sg, sub)
    g: is_measure(F & D, m) = L.conjD1(L.conjD2(q))
    fm = L.conjD2(L.conjD2(q))
    for X in l2funs:
        mc: (X in C) == ((X in iset(l2_space(D, m))) and random_var(F, X)) = L.member_collect
        if X in C:
            xc: X in C
            xp: (X in iset(l2_space(D, m))) and random_var(F, X) = by(mc, xc)
            xh: X in iset(H) = L.conjD1(xp)
            xv: X in nset(V) = by(nv, xh)
        sb: implies(X in C, X in nset(V)) = auto(xv)
    sbs: all(implies(X in C, X in nset(V)) for X in l2funs) = auto(sb)
    subs: C <= nset(V) = by(L.subset_def, sbs)
    for u in l2seqs:
        if ncauchy(V, u):
            cu: ncauchy(V, u)
            if all(u(n) in C for n in nat):
                uc: all(u(n) in C for n in nat)
                ci = l2_cauchy_integrals(h, cu)
                mem = L.conjD1(ci)
                cau = L.conjD2(ci)
                for n in nat:
                    mc: (u(n) in C) == ((u(n) in iset(l2_space(D, m))) and random_var(F, u(n))) = L.member_collect
                    un: u(n) in C = uc
                    up: (u(n) in iset(l2_space(D, m))) and random_var(F, u(n)) = by(mc, un)
                    urv: random_var(F, u(n)) = L.conjD2(up)
                    um: u(n) in iset(l2_space(D, m)) = mem
                    ue: u(n) in iset(l2_space(F & D, m)) = l2_sub_mem(h, sg, sub, um, urv)
                urvs: all(random_var(F, u(n)) for n in nat) = auto(urv)
                ues: all(u(n) in iset(l2_space(F & D, m)) for n in nat) = auto(ue)
                for ep in real:
                    if 0 < ep:
                        epos: 0 < ep
                        N, hN = choose(cau(ep))
                        for i in nat:
                            for j in nat:
                                if N <= i:
                                    ni: N <= i
                                    if N <= j:
                                        nj: N <= j
                                        ex: any(has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real) = by(hN(i, j), ni, nj)
                                        d, hd = choose(ex)
                                        ri: random_var(F, u(i)) = urvs
                                        rj: random_var(F, u(j)) = urvs
                                        rd: random_var(F, lambda w: u(i, w) - u(j, w)) = L.rv_sub(sg, ri, rj)
                                        rs: random_var(F, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w))) = L.rv_square(sg, rd)
                                        e: has_lebesgue_integral(D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) == has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) = l2_sub_integral(h, sg, sub, rs)
                                        hd1 = L.conjD1(hd)
                                        ie: has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) = by(e, hd1)
                                        wit: any(has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real) = by(L.conjI(ie, L.conjD2(hd)), witness=d)
                                t: implies(N <= i, implies(N <= j, any(has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) = auto(wit)
                        al: all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) = auto(t)
                        exn: any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat) = by(al, witness=N)
                    c0: implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) = auto(exn)
                cauE: all(implies(0 < ep, any(all(implies(N <= i, implies(N <= j, any(has_lebesgue_integral(F & D, m, lambda w: (u(i, w) - u(j, w)) * (u(i, w) - u(j, w)), d) and d < ep for d in real))) for i in nat for j in nat) for N in nat)) for ep in real) = auto(c0)
                lim = l2_cauchy_limit(g, ues, cauE)
                Z, hZ = choose(lim)
                zE: Z in iset(l2_space(F & D, m)) = L.conjD1(hZ)
                conv = L.conjD1(L.conjD2(hZ))
                zF: random_var(F, Z) = l2_sub_levels(h, sg, sub, zE)
                pz: random_var(measurable_sets(F & D), Z) and any(has_lebesgue_integral(F & D, m, lambda w: Z(w) * Z(w), r) for r in real) = by(l2_mem(D=F & D, m=m, X=Z), zE)
                p, hp = choose(L.conjD2(pz))
                zs: random_var(F, lambda w: Z(w) * Z(w)) = L.rv_square(sg, zF)
                ez: has_lebesgue_integral(D, m, lambda w: Z(w) * Z(w), p) == has_lebesgue_integral(F & D, m, lambda w: Z(w) * Z(w), p) = l2_sub_integral(h, sg, sub, zs)
                hzD: has_lebesgue_integral(D, m, lambda w: Z(w) * Z(w), p) = by(ez, hp)
                rvD: random_var(measurable_sets(D), Z) = L.cond_rv_larger(zF, sub)
                zD: Z in iset(H) = l2_mem_intro(rvD, hzD)
                for ep in real:
                    if 0 < ep:
                        epos: 0 < ep
                        cx = conv(ep)
                        cy: any(all(implies(N <= n, any(has_lebesgue_integral(F & D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat) = by(cx, epos)
                        N, hN = choose(cy)
                        for n in nat:
                            if N <= n:
                                nn: N <= n
                                ex: any(has_lebesgue_integral(F & D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real) = by(hN(n), nn)
                                d, hd = choose(ex)
                                rn: random_var(F, u(n)) = urvs
                                rd: random_var(F, lambda w: u(n, w) - Z(w)) = L.rv_sub(sg, rn, zF)
                                rs: random_var(F, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w))) = L.rv_square(sg, rd)
                                e: has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) == has_lebesgue_integral(F & D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) = l2_sub_integral(h, sg, sub, rs)
                                hd1 = L.conjD1(hd)
                                ie: has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) = by(e, hd1)
                                wit: any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real) = by(L.conjI(ie, L.conjD2(hd)), witness=d)
                            t: implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) = auto(wit)
                        al: all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) = auto(t)
                        exn: any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat) = by(al, witness=N)
                    c1: implies(0 < ep, any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat)) = auto(exn)
                convD: all(implies(0 < ep, any(all(implies(N <= n, any(has_lebesgue_integral(D, m, lambda w: (u(n, w) - Z(w)) * (u(n, w) - Z(w)), d) and d <= ep for d in real)) for n in nat) for N in nat)) for ep in real) = auto(c1)
                nl: nlimit(V, u, Z, sequentially) = l2_nlimit_integrals(h, mem, zD, convD)
                mz: (Z in C) == ((Z in iset(l2_space(D, m))) and random_var(F, Z)) = L.member_collect
                zC: Z in C = by(mz, L.conjI(zD, zF))
                fin: any((l in C) and nlimit(V, u, l, sequentially) for l in l2funs) = by(L.conjI(zC, nl), witness=Z)
            t2: implies(all(u(n) in C for n in nat), any((l in C) and nlimit(V, u, l, sequentially) for l in l2funs)) = auto(fin)
        t1: implies(ncauchy(V, u), implies(all(u(n) in C for n in nat), any((l in C) and nlimit(V, u, l, sequentially) for l in l2funs))) = auto(t2)
    ts: all(implies(ncauchy(V, u), implies(all(u(n) in C for n in nat), any((l in C) and nlimit(V, u, l, sequentially) for l in l2funs))) for u in l2seqs) = auto(t1)
    return by(L.ncomplete_in_def, L.conjI(subs, ts))


# --- projection, conditional expectation, finite measures ---------------------------------------


@theorem(theory='l2_spaces')
def l2_indicator_in(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    "The indicator of a set of finite measure is in L2."
    h, aD = given(is_measure(D, m), A in D)
    show(Fn[a, real](lambda w: real(1) if w in A else 0) in iset(l2_space(D, m)))
    z: 0 <= real(1) = linarith
    i1 = L.lebesgue_integral_indicator(h, aD, z)
    for w in a:
        if w in A:
            y: w in A
            y1: (real(1) if w in A else 0) == 1 = L.if_P1(y)
            r1: (real(1) if w in A else 0) == (real(1) if w in A else 0) * (real(1) if w in A else 0) = by(auto, y1)
        else:
            y: ~(w in A)
            y2: (real(1) if w in A else 0) == 0 = L.if_not_P1(y)
            r2: (real(1) if w in A else 0) == (real(1) if w in A else 0) * (real(1) if w in A else 0) = by(auto, y2)
        e: (real(1) if w in A else 0) == (real(1) if w in A else 0) * (real(1) if w in A else 0) = by(blast, r1, r2)
    q: 1 * m(A) == 1 * m(A) = L.eq_refl
    sq: has_lebesgue_integral(D, m, lambda w: (real(1) if w in A else 0) * (real(1) if w in A else 0), 1 * m(A)) = L.lint_same(i1, e, q)
    rv: random_var(measurable_sets(D), lambda w: real(1) if w in A else 0) = L.random_var_measurable_sets(i1)
    return l2_mem_intro(rv, sq)


@theorem(theory='l2_spaces')
def l2_integrable_finite(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real]):
    "On a finite measure the square integrable functions are integrable."
    h, uD, hx = given(is_measure(D, m), Set[a].univ in D, X in iset(l2_space(D, m)))
    show(any(has_lebesgue_integral(D, m, X, r) for r in real))
    one = l2_indicator_in(h, uD)
    p = L.conjD1(l2_product_integrable(hx, one))
    r, hr = choose(p)
    for w in a:
        uw: w in Set[a].univ = L.member_univ
        y1: (real(1) if w in Set[a].univ else 0) == 1 = L.if_P1(uw)
        e1: X(w) * (real(1) if w in Set[a].univ else 0) == X(w) * 1 = by(y1)
        e2: X(w) * 1 == X(w) = ring
        e: X(w) * (real(1) if w in Set[a].univ else 0) == X(w) = linarith(e1, e2)
    rf: r == r = L.eq_refl
    res: has_lebesgue_integral(D, m, X, r) = L.lint_same(hr, e, rf)
    return by(res, witness=r)


@theorem(theory='l2_spaces')
def l2_measurable_subspace(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]]):
    "The functions of L2 measurable for a smaller sigma algebra are closed under sums and multiples, and contain a function."
    h, sg = given(is_measure(D, m), sigma_algebra(F))
    show(all(implies(X in {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)}, implies(Y in {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)}, X + Y in {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)})) for X in l2funs for Y in l2funs)
        and all(implies(X in {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)}, scale(c, X) in {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)}) for c in real for X in l2funs)
        and any(X in {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)} for X in l2funs))
    C = {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)}
    for X in l2funs:
        mx: (X in C) == ((X in iset(l2_space(D, m))) and random_var(F, X)) = L.member_collect
        for Y in l2funs:
            my: (Y in C) == ((Y in iset(l2_space(D, m))) and random_var(F, Y)) = L.member_collect
            ms: (X + Y in C) == ((X + Y in iset(l2_space(D, m))) and random_var(F, X + Y)) = L.member_collect
            if X in C:
                xc: X in C
                if Y in C:
                    yc: Y in C
                    xp: (X in iset(l2_space(D, m))) and random_var(F, X) = by(mx, xc)
                    yp: (Y in iset(l2_space(D, m))) and random_var(F, Y) = by(my, yc)
                    s1: X + Y in iset(l2_space(D, m)) = l2_add_in(L.conjD1(xp), L.conjD1(yp))
                    r1: random_var(F, lambda w: X(w) + Y(w)) = L.rv_add(sg, L.conjD2(xp), L.conjD2(yp))
                    for w in a:
                        at: (X + Y)(w) == X(w) + Y(w) = L.vec_plus_at
                        v: X(w) + Y(w) == (X + Y)(w) = linarith(at)
                    r2: random_var(F, X + Y) = L.rv_same(r1, v)
                    res: X + Y in C = by(ms, L.conjI(s1, r2))
            t: implies(X in C, implies(Y in C, X + Y in C)) = auto(res)
        for c in real:
            mc: (scale(c, X) in C) == ((scale(c, X) in iset(l2_space(D, m))) and random_var(F, scale(c, X))) = L.member_collect
            if X in C:
                xc2: X in C
                xp2: (X in iset(l2_space(D, m))) and random_var(F, X) = by(mx, xc2)
                s2: scale(c, X) in iset(l2_space(D, m)) = l2_scale_in(D=D, m=m, X=X, c=c)
                r3: random_var(F, lambda w: c * X(w)) = L.rv_scale(sg, L.conjD2(xp2))
                for w in a:
                    at: scale(c, X)(w) == c * X(w) = L.vec_scale_at
                    v2: c * X(w) == scale(c, X)(w) = linarith(at)
                r4: random_var(F, scale(c, X)) = L.rv_same(r3, v2)
                res2: scale(c, X) in C = by(mc, L.conjI(s2, r4))
            t2: implies(X in C, scale(c, X) in C) = auto(res2)
    a1: all(implies(X in C, implies(Y in C, X + Y in C)) for X in l2funs for Y in l2funs) = auto(t)
    a2: all(implies(X in C, scale(c, X) in C) for c in real for X in l2funs) = auto(t2)

    def zero(w: a):
        return real(0)

    g = L.measure_empty(h)
    e0: Set[a]() in D = L.conjD1(g)
    z1 = l2_indicator_in(h, e0)
    for w in a:
        ne: ~(w in Set[a]()) = L.member_empty
        zz: (real(1) if w in Set[a]() else 0) == 0 = L.if_not_P1(ne)
    fe: Fn[a, real](lambda w: real(1) if w in Set[a]() else 0) == Fn[a, real](lambda w: zero(w)) = L.extension(zz)
    zin: Fn[a, real](lambda w: zero(w)) in iset(l2_space(D, m)) = by(fe, z1)
    rz: random_var(F, lambda w: zero(w)) = L.rv_const(sg)
    mz: (Fn[a, real](lambda w: zero(w)) in C) == ((Fn[a, real](lambda w: zero(w)) in iset(l2_space(D, m))) and random_var(F, lambda w: zero(w))) = L.member_collect
    zc: Fn[a, real](lambda w: zero(w)) in C = by(mz, L.conjI(zin, rz))
    a3: any(X in C for X in l2funs) = by(zc, witness=lambda w: zero(w))
    return L.conjI(a1, L.conjI(a2, a3))


@theorem(theory='l2_spaces')
def l2_projection(D: Set[Set[a]], m: "'a set ⇒ real", F: Set[Set[a]], X: Fn[a, real]):
    "The projection of L2 onto the functions of a smaller sigma algebra: the error is orthogonal to all of them."
    h, sg, sub, hx = given(is_measure(D, m), sigma_algebra(F), all(implies(A in F, A in measurable_sets(D)) for A in l2sets), X in iset(l2_space(D, m)))
    show(any((Y in iset(l2_space(D, m))) and random_var(F, Y) and all(implies(Z in iset(l2_space(D, m)), implies(random_var(F, Z), inner(l2_space(D, m), X - Y, Z) == 0)) for Z in l2funs) for Y in l2funs))
    C = {Z for Z in l2funs if (Z in iset(l2_space(D, m))) and random_var(F, Z)}
    H = l2_space(D, m)
    isp: is_semi_ispace(H) = is_semi_ispace_l2_space(h)
    sp = l2_measurable_subspace(h, sg)
    adds = L.conjD1(sp)
    scls = L.conjD1(L.conjD2(sp))
    ne: any(Z in C for Z in l2funs) = L.conjD2(L.conjD2(sp))
    for Z in l2funs:
        mz: (Z in C) == ((Z in iset(l2_space(D, m))) and random_var(F, Z)) = L.member_collect
        if Z in C:
            zc: Z in C
            zp: (Z in iset(l2_space(D, m))) and random_var(F, Z) = by(mz, zc)
            zi: Z in iset(H) = L.conjD1(zp)
        sb: implies(Z in C, Z in iset(H)) = auto(zi)
    sbs: all(implies(Z in C, Z in iset(H)) for Z in l2funs) = auto(sb)
    cv: vec_convex(C) = L.hilbert_subspace_convex(adds, scls)
    comp: ncomplete_in(inner_nspace(H), C) = l2_measurable_complete(h, sg, sub)
    pr = L.hilbert_projection(isp, sbs, cv, comp, ne, hx)
    p, hp = choose(pr)
    pc: p in C = L.conjD1(hp)
    ineq = L.conjD2(L.conjD2(hp))
    mp: (p in C) == ((p in iset(l2_space(D, m))) and random_var(F, p)) = L.member_collect
    pp: (p in iset(l2_space(D, m))) and random_var(F, p) = by(mp, pc)
    for Z in l2funs:
        mz: (Z in C) == ((Z in iset(l2_space(D, m))) and random_var(F, Z)) = L.member_collect
        if Z in iset(H):
            zi: Z in iset(H)
            if random_var(F, Z):
                zr: random_var(F, Z)
                zc: Z in C = by(mz, L.conjI(zi, zr))
                o: inner(H, X - p, Z) == 0 = L.hilbert_proj_orthogonal(isp, sbs, adds, scls, hx, pc, zc, ineq)
        t: implies(Z in iset(H), implies(random_var(F, Z), inner(H, X - p, Z) == 0)) = auto(o)
    ts: all(implies(Z in iset(l2_space(D, m)), implies(random_var(F, Z), inner(l2_space(D, m), X - p, Z) == 0)) for Z in l2funs) = auto(t)
    res = L.conjI(L.conjD1(pp), L.conjI(L.conjD2(pp), ts))
    return by(res, witness=p)


@theorem(theory='l2_spaces')
def l2_cond_expect(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], s: real):
    "On a probability the projection of a square integrable variable is its conditional expectation."
    h, sg, sub, rx, ex = given(prob_space(M, P), sigma_algebra(F), all(implies(A in F, A in M) for A in l2sets),
        random_var(M, X), has_expect(M, P, lambda w: X(w) * X(w), s))
    show(any(has_cond_expect(M, M, P, F, X, Y) and random_var(F, Y) and (Y in iset(l2_space(M, P))) and all(implies(Z in iset(l2_space(M, P)), implies(random_var(F, Z), inner(l2_space(M, P), X - Y, Z) == 0)) for Z in l2funs) for Y in l2funs))
    pm = L.is_measure_prob_space(h)
    g: is_measure(M, P) = L.conjD1(L.conjD1(pm))
    um: Set[a].univ in M = L.conjD2(L.conjD1(pm))
    msm = L.prob_space_sigma(h)
    for A in l2sets:
        if A in F:
            aF: A in F
            aM: A in M = by(sub, aF)
            aMM: A in measurable_sets(M) = L.measure_measurable_finite(g, aM)
        t: implies(A in F, A in measurable_sets(M)) = auto(aMM)
    subm: all(implies(A in F, A in measurable_sets(M)) for A in l2sets) = auto(t)
    hxs: has_lebesgue_integral(M, P, lambda w: X(w) * X(w), s) = L.conjD1(L.has_expect_lebesgue(ex))
    for B in l2sets:
        if B in M:
            bM: B in M
            bm: B in measurable_sets(M) = L.measure_measurable_finite(g, bM)
        tm: implies(B in M, B in measurable_sets(M)) = auto(bm)
    mss: all(implies(B in M, B in measurable_sets(M)) for B in l2sets) = auto(tm)
    rxm: random_var(measurable_sets(M), X) = L.cond_rv_larger(rx, mss)
    xl: X in iset(l2_space(M, P)) = l2_mem_intro(rxm, hxs)
    pr = l2_projection(g, sg, subm, xl)
    Y, hY = choose(pr)
    yl: Y in iset(l2_space(M, P)) = L.conjD1(hY)
    yf: random_var(F, Y) = L.conjD1(L.conjD2(hY))
    orth = L.conjD2(L.conjD2(hY))
    xi = l2_integrable_finite(g, um, xl)
    p, hp = choose(xi)
    yi = l2_integrable_finite(g, um, yl)
    q, hq = choose(yi)
    mo: measure_on(M, M, P) = L.conjD1(L.measure_on_prob(h))
    ix: has_integral_on(M, M, P, X, p) = L.has_integral_on_intro(mo, rx, hp)
    ry: random_var(M, Y) = L.cond_rv_larger(yf, sub)
    iy: has_integral_on(M, M, P, Y, q) = L.has_integral_on_intro(mo, ry, hq)
    isp: is_semi_ispace(l2_space(M, P)) = is_semi_ispace_l2_space(g)
    for A in l2sets:
        for r in real:
            if A in F:
                aF: A in F
                if has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r):
                    hr: has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r)
                    aM: A in M = by(sub, aF)
                    ind: Fn[a, real](lambda w: real(1) if w in A else 0) in iset(l2_space(M, P)) = l2_indicator_in(g, aM)
                    indF: random_var(F, Fn[a, real](lambda w: real(1) if w in A else 0)) = L.rv_indicator(sg, aF)
                    o0 = orth(Fn[a, real](lambda w: real(1) if w in A else 0))
                    o: inner(l2_space(M, P), X - Y, Fn[a, real](lambda w: real(1) if w in A else 0)) == 0 = by(blast, o0, ind, indF)
                    d: X - Y in iset(l2_space(M, P)) = L.hilbert_sub_in(isp, xl, yl)
                    dp = L.conjD2(l2_product_integrable(d, ind))
                    yp = L.conjD1(l2_product_integrable(yl, ind))
                    v, hv = choose(yp)
                    xpr = L.lebesgue_integral_sub(hr, hr)
                    for w in a:
                        if w in A:
                            y: w in A
                            y1: (real(1) if w in A else 0) == 1 = L.if_P1(y)
                            y2: (X(w) if w in A else 0) == X(w) = L.if_P1(y)
                            y3: (Y(w) if w in A else 0) == Y(w) = L.if_P1(y)
                            a1: Y(w) * (real(1) if w in A else 0) == Y(w) * 1 = by(y1)
                            a2: Y(w) * 1 == Y(w) = ring
                            s1: Y(w) * (real(1) if w in A else 0) == (Y(w) if w in A else 0) = linarith(a1, a2, y3)
                            at: (X - Y)(w) == X(w) - Y(w) = L.vec_minus_at
                            a3: (X - Y)(w) * (real(1) if w in A else 0) == (X(w) - Y(w)) * 1 = by(y1, at)
                            a4: (X(w) - Y(w)) * 1 == X(w) - Y(w) = ring
                            s3: (X - Y)(w) * (real(1) if w in A else 0) + Y(w) * (real(1) if w in A else 0) == (X(w) if w in A else 0) = linarith(a3, a4, a1, a2, y2)
                        else:
                            y: ~(w in A)
                            z1: (real(1) if w in A else 0) == 0 = L.if_not_P1(y)
                            z2: (X(w) if w in A else 0) == 0 = L.if_not_P1(y)
                            z3: (Y(w) if w in A else 0) == 0 = L.if_not_P1(y)
                            b1: Y(w) * (real(1) if w in A else 0) == Y(w) * 0 = by(z1)
                            b2: Y(w) * 0 == 0 = ring
                            s4: Y(w) * (real(1) if w in A else 0) == (Y(w) if w in A else 0) = linarith(b1, b2, z3)
                            b3: (X - Y)(w) * (real(1) if w in A else 0) == (X - Y)(w) * 0 = by(z1)
                            b4: (X - Y)(w) * 0 == 0 = ring
                            s5: (X - Y)(w) * (real(1) if w in A else 0) + Y(w) * (real(1) if w in A else 0) == (X(w) if w in A else 0) = linarith(b3, b4, b1, b2, z2)
                        e1: Y(w) * (real(1) if w in A else 0) == (Y(w) if w in A else 0) = by(blast, s1, s4)
                        e2: (X - Y)(w) * (real(1) if w in A else 0) + Y(w) * (real(1) if w in A else 0) == (X(w) if w in A else 0) = by(blast, s3, s5)
                    sm = L.lebesgue_integral_add(dp, hv)
                    rf: inner(l2_space(M, P), X - Y, Fn[a, real](lambda w: real(1) if w in A else 0)) + v == inner(l2_space(M, P), X - Y, Fn[a, real](lambda w: real(1) if w in A else 0)) + v = L.eq_refl
                    sm2: has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, inner(l2_space(M, P), X - Y, Fn[a, real](lambda w: real(1) if w in A else 0)) + v) = L.lint_same(sm, e2, rf)
                    uq: r == inner(l2_space(M, P), X - Y, Fn[a, real](lambda w: real(1) if w in A else 0)) + v = L.lebesgue_integral_unique(hr, sm2)
                    rv_: r == v = linarith(uq, o)
                    ev: v == r = linarith(rv_)
                    res: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r) = L.lint_same(hv, e1, ev)
            t3: implies(A in F, implies(has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r), has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r))) = auto(res)
    cnd: all(implies(A in F, implies(has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r), has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r))) for A in l2sets for r in real) = auto(t3)
    ce: has_cond_expect(M, M, P, F, X, Y) = L.cond_expect_intro(sg, sub, ix, iy, yf, cnd)
    res2 = L.conjI(ce, L.conjI(yf, L.conjI(yl, orth)))
    return by(res2, witness=Y)


# --- square summable sequences ---------------------------------------------------------------------


@theorem(theory='l2_spaces')
def is_measure_counting():
    "The finite sets of naturals with their number of elements are a measure; every set is measurable for it."
    show(is_measure({A for A in l2nsets if finite(A)}, lambda A: real(card(A)))
         and all(A in measurable_sets({A for A in l2nsets if finite(A)}) for A in l2nsets))
    D = {A for A in l2nsets if finite(A)}

    def m(A: Set[nat]):
        return real(card(A))

    F = {A for A in l2nsets if all(implies(~(w == 0), (w in A) == (nat(1) in A)) for w in nat)}
    A1 = insert(nat(1), Set[nat]())

    def X(w: nat):
        return real(1) if w in A1 else 0

    ex: measure_on(Set[Set[nat]].univ, D, lambda A: m(A)) and sigma_algebra(F) and has_integral_on(Set[Set[nat]].univ, D, lambda A: m(A), lambda w: X(w), 1) and ~any(has_cond_expect(Set[Set[nat]].univ, D, lambda A: m(A), F, lambda w: X(w), Y) for Y in l2nfuns) = L.cond_expect_none
    mo = L.conjD1(ex)
    g: is_measure(D, m) = L.conjD1(L.measure_on_parts(mo))
    for A in l2nsets:
        for B in l2nsets:
            if B in D:
                bD: B in D
                mb: (B in D) == finite(B) = L.member_collect
                fb: finite(B) = by(auto, mb, bD)
                for x in nat:
                    mi0: (x in A & B) == ((x in A) and (x in B)) = L.member_inter_iff
                    s0: implies(x in A & B, x in B) = by(auto, mi0)
                sb: all(implies(x in A & B, x in B) for x in nat) = auto(s0)
                ss: A & B <= B = by(L.subset_def, sb)
                fi: finite(A & B) = L.finite_subset(fb, ss)
                mi: (A & B in D) == finite(A & B) = L.member_collect
                r: A & B in D = by(auto, mi, fi)
            t: implies(B in D, A & B in D) = auto(r)
        ts: all(implies(B in D, A & B in D) for B in l2nsets) = auto(t)
        am: A in measurable_sets(D) = by(L.measure_measurable_in, ts)
    ams: all(A in measurable_sets(D) for A in l2nsets) = auto(am)
    return L.conjI(g, ams)


@theorem(theory='l2_spaces')
def is_semi_hilbert_l2_sequences():
    "The square summable sequences are a Hilbert space: the case of the counting measure on the naturals."
    show(is_semi_hilbert(l2_space({A for A in l2nsets if finite(A)}, lambda A: real(card(A)))))
    D = {A for A in l2nsets if finite(A)}

    def m(A: Set[nat]):
        return real(card(A))

    c = is_measure_counting()
    g: is_measure(D, m) = L.conjD1(c)
    return is_semi_hilbert_l2_space(g)


@theorem(theory='l2_spaces')
def l2_single_integral(x: "nat ⇒ real", k: nat):
    "For the counting measure the integral of a function that is 0 off one point is its value there."
    show(has_lebesgue_integral({A for A in l2nsets if finite(A)}, lambda A: real(card(A)), lambda w: x(k) * x(k) if w == k else 0, x(k) * x(k)))
    D = {A for A in l2nsets if finite(A)}

    def m(A: Set[nat]):
        return real(card(A))

    c = is_measure_counting()
    g: is_measure(D, m) = L.conjD1(c)
    K = insert(k, Set[nat]())
    fe: finite(Set[nat]()) = L.finite_empty
    fk: finite(K) = L.finite_insert(fe)
    mk: (K in D) == finite(K) = L.member_collect
    kD: K in D = by(auto, mk, fk)
    ne: ~(k in Set[nat]()) = L.member_empty
    ci: card(K) == (card(Set[nat]()) if k in Set[nat]() else Suc(card(Set[nat]()))) = L.card_insert(fe)
    ci2: (card(Set[nat]()) if k in Set[nat]() else Suc(card(Set[nat]()))) == Suc(card(Set[nat]())) = L.if_not_P1(ne)
    c0: card(Set[nat]()) == 0 = L.card_empty
    c1: card(K) == 1 = by(auto, ci, ci2, c0)
    m1: m(K) == 1 = by(auto, c1)
    sq: 0 <= x(k) * x(k) = L.real_le_square
    i1 = L.lebesgue_integral_indicator(g, kD, sq)
    for w in nat:
        e0: (w in K) == ((w == k) or (w in Set[nat]())) = L.member_insert
        ne2: ~(w in Set[nat]()) = L.member_empty
        e: (w in K) == (w == k) = by(auto, e0, ne2)
        v: (x(k) * x(k) if w in K else 0) == (x(k) * x(k) if w == k else 0) = by(e)
    q0: x(k) * x(k) * m(K) == x(k) * x(k) * 1 = by(m1)
    q1: x(k) * x(k) * 1 == x(k) * x(k) = ring
    q: x(k) * x(k) * m(K) == x(k) * x(k) = linarith(q0, q1)
    return L.lint_same(i1, v, q)


@theorem(theory='l2_spaces')
def l2_psum_single(x: "nat ⇒ real", n: nat, w: nat):
    show(psum(lambda k: x(k) * x(k) if w == k else 0, n) == (x(w) * x(w) if w < n else 0))
    match n:
        case 0:
            z: psum(lambda k: x(k) * x(k) if w == k else 0, 0) == 0 = L.psum_def_1
            nl: ~(w < 0) = by(arith)
            z2: (x(w) * x(w) if w < 0 else 0) == 0 = L.if_not_P1(nl)
            return by(auto, z, z2)
        case Suc(j):
            ih = l2_psum_single(x, j, w)
            es: j + 1 == Suc(j) = by(arith)
            st0: psum(lambda k: x(k) * x(k) if w == k else 0, Suc(j)) == psum(lambda k: x(k) * x(k) if w == k else 0, j) + (x(j) * x(j) if w == j else 0) = L.psum_def_2
            st: psum(lambda k: x(k) * x(k) if w == k else 0, j + 1) == psum(lambda k: x(k) * x(k) if w == k else 0, j) + (x(j) * x(j) if w == j else 0) = by(es, st0)
            if w < j:
                lt: w < j
                ne: ~(w == j) = by(arith, lt)
                fj: (x(j) * x(j) if w == j else 0) == 0 = L.if_not_P1(ne)
                lt1: w < j + 1 = by(arith, lt)
                a1: (x(w) * x(w) if w < j else 0) == x(w) * x(w) = L.if_P1(lt)
                a2: (x(w) * x(w) if w < j + 1 else 0) == x(w) * x(w) = L.if_P1(lt1)
                r1: psum(lambda k: x(k) * x(k) if w == k else 0, j + 1) == (x(w) * x(w) if w < j + 1 else 0) = linarith(st, fj, ih, a1, a2)
            else:
                nl: ~(w < j)
                a1: (x(w) * x(w) if w < j else 0) == 0 = L.if_not_P1(nl)
                if w == j:
                    eq: w == j
                    fj: (x(j) * x(j) if w == j else 0) == x(j) * x(j) = L.if_P1(eq)
                    lt1: w < j + 1 = by(arith, eq)
                    a2: (x(w) * x(w) if w < j + 1 else 0) == x(w) * x(w) = L.if_P1(lt1)
                    sq: x(w) * x(w) == x(j) * x(j) = by(eq)
                    q1: psum(lambda k: x(k) * x(k) if w == k else 0, j + 1) == (x(w) * x(w) if w < j + 1 else 0) = linarith(st, fj, ih, a1, a2, sq)
                else:
                    ne: ~(w == j)
                    fj: (x(j) * x(j) if w == j else 0) == 0 = L.if_not_P1(ne)
                    nl1: ~(w < j + 1) = by(arith, nl, ne)
                    a2: (x(w) * x(w) if w < j + 1 else 0) == 0 = L.if_not_P1(nl1)
                    q2: psum(lambda k: x(k) * x(k) if w == k else 0, j + 1) == (x(w) * x(w) if w < j + 1 else 0) = linarith(st, fj, ih, a1, a2)
                r2: psum(lambda k: x(k) * x(k) if w == k else 0, j + 1) == (x(w) * x(w) if w < j + 1 else 0) = by(blast, q1, q2)
            return by(blast, r1, r2)


@theorem(theory='l2_spaces')
def l2_first_integral(x: "nat ⇒ real", n: nat):
    "The integral of the squares of the first n terms is their sum."
    show(has_lebesgue_integral({A for A in l2nsets if finite(A)}, lambda A: real(card(A)), lambda w: x(w) * x(w) if w < n else 0, psum(lambda k: x(k) * x(k), n)))
    D = {A for A in l2nsets if finite(A)}

    def m(A: Set[nat]):
        return real(card(A))

    c = is_measure_counting()
    g: is_measure(D, m) = L.conjD1(c)

    def t(k: nat):
        return x(k) * x(k)

    def X(k: nat, w: nat):
        return x(k) * x(k) if w == k else 0

    def p(k: nat):
        return x(k) * x(k)

    for k in nat:
        si: has_lebesgue_integral(D, m, X(k), p(k)) = l2_single_integral(x=x, k=k)
    sis: all(has_lebesgue_integral(D, m, X(k), p(k)) for k in nat) = auto(si)
    s = L.ae_psum_integral(g, sis, k=n)
    for w in nat:
        e: psum(lambda k: X(k, w), n) == (x(w) * x(w) if w < n else 0) = l2_psum_single(x=x, n=n, w=w)
    q: psum(p, n) == psum(lambda k: x(k) * x(k), n) = auto
    return L.lint_same(s, e, q)


@theorem(theory='l2_spaces')
def l2_sequences_mem(x: "nat ⇒ real"):
    "A sequence is in L2 of the counting measure exactly when the partial sums of its squares are bounded."
    show((x in iset(l2_space({A for A in l2nsets if finite(A)}, lambda A: real(card(A))))) == any(all(psum(lambda k: x(k) * x(k), n) <= b for n in nat) for b in real))
    D = {A for A in l2nsets if finite(A)}

    def m(A: Set[nat]):
        return real(card(A))

    c = is_measure_counting()
    g: is_measure(D, m) = L.conjD1(c)
    meas = L.conjD2(c)
    sg = L.sigma_algebra_measurable_sets(g)

    def p(n: nat):
        return psum(lambda k: x(k) * x(k), n)

    def X(n: nat, w: nat):
        return x(w) * x(w) if w < n else 0

    def Y(w: nat):
        return x(w) * x(w)

    for n in nat:
        fi: has_lebesgue_integral(D, m, X(n), p(n)) = l2_first_integral(x=x, n=n)
    fis: all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat) = auto(fi)

    for c0 in real:
        r1: {w for w in nat if x(w) <= c0} in measurable_sets(D) = meas
    rvx: random_var(measurable_sets(D), x) = by(L.random_var_def, r1)

    mem: (x in iset(l2_space(D, m))) == (random_var(measurable_sets(D), x) and any(has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) for r in real)) = l2_mem(D=D, m=m, X=x)
    if x in iset(l2_space(D, m)):
        hx: x in iset(l2_space(D, m))
        px: random_var(measurable_sets(D), x) and any(has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) for r in real) = by(mem, hx)
        r, hr = choose(L.conjD2(px))
        hry: has_lebesgue_integral(D, m, Y, r) = by(hr)
        for n in nat:
            for w in nat:
                sq: 0 <= x(w) * x(w) = L.real_le_square
                if w < n:
                    lt: w < n
                    e: X(n, w) == x(w) * x(w) = L.if_P1(lt)
                    l1: X(n, w) <= Y(w) = linarith(e)
                else:
                    nl: ~(w < n)
                    e0: X(n, w) == 0 = L.if_not_P1(nl)
                    l2: X(n, w) <= Y(w) = linarith(e0, sq)
                le: X(n, w) <= Y(w) = by(blast, l1, l2)
            les: all(X(n, w) <= Y(w) for w in nat) = auto(le)
            fin: has_lebesgue_integral(D, m, X(n), p(n)) = l2_first_integral(x=x, n=n)
            pr: p(n) <= r = L.lebesgue_integral_mono(fin, hry, les)
        bd: all(p(n) <= r for n in nat) = auto(pr)
        fw: any(all(p(n) <= b for n in nat) for b in real) = by(bd, witness=r)
    fwd: implies(x in iset(l2_space(D, m)), any(all(p(n) <= b for n in nat) for b in real)) = auto(fw)
    if any(all(p(n) <= b for n in nat) for b in real):
        hb: any(all(p(n) <= b for n in nat) for b in real)
        b, hbb = choose(hb)
        for n in nat:
            sq: 0 <= x(n) * x(n) = L.real_le_square
            st: p(Suc(n)) == p(n) + x(n) * x(n) = L.psum_def_2
            up: p(n) <= p(Suc(n)) = linarith(st, sq)
        ups: all(p(n) <= p(Suc(n)) for n in nat) = auto(up)
        for n in nat:
            bn: p(n) <= b = hbb
        bds: all(p(n) <= b for n in nat) = auto(bn)
        ex = L.seq_lim_increasing(ups, bds, u=Fn[nat, real](lambda n: p(n)))
        r, hr = choose(ex)
        pl: seq_lim(lambda n: p(n), r) = L.conjD1(hr)
        for n in nat:
            for w in nat:
                sq: 0 <= x(w) * x(w) = L.real_le_square
                if w < n:
                    lt: w < n
                    ls: w < Suc(n) = by(arith, lt)
                    e1: X(n, w) == x(w) * x(w) = L.if_P1(lt)
                    e2: X(Suc(n), w) == x(w) * x(w) = L.if_P1(ls)
                    u1: X(n, w) <= X(Suc(n), w) = linarith(e1, e2)
                else:
                    nl: ~(w < n)
                    e0: X(n, w) == 0 = L.if_not_P1(nl)
                    if w < Suc(n):
                        ls: w < Suc(n)
                        e3: X(Suc(n), w) == x(w) * x(w) = L.if_P1(ls)
                        v1: X(n, w) <= X(Suc(n), w) = linarith(e0, e3, sq)
                    else:
                        ns: ~(w < Suc(n))
                        e4: X(Suc(n), w) == 0 = L.if_not_P1(ns)
                        v2: X(n, w) <= X(Suc(n), w) = linarith(e0, e4)
                    u2: X(n, w) <= X(Suc(n), w) = by(blast, v1, v2)
                st: X(n, w) <= X(Suc(n), w) = by(blast, u1, u2)
        sts: all(X(n, w) <= X(Suc(n), w) for n in nat for w in nat) = auto(st)
        for w in nat:
            for e in real:
                if 0 < e:
                    ep: 0 < e
                    for n in nat:
                        if Suc(w) <= n:
                            ge: Suc(w) <= n
                            lt: w < n = by(arith, ge)
                            e1: X(n, w) == Y(w) = L.if_P1(lt)
                            z: abs(X(n, w) - Y(w)) == 0 = by(auto, e1)
                            near: abs(X(n, w) - Y(w)) < e = linarith(z, ep)
                        t: implies(Suc(w) <= n, abs(X(n, w) - Y(w)) < e) = auto(near)
                    al: all(implies(Suc(w) <= n, abs(X(n, w) - Y(w)) < e) for n in nat) = auto(t)
                    exn: any(all(implies(N <= n, abs(X(n, w) - Y(w)) < e) for n in nat) for N in nat) = by(al, witness=Suc(w))
                c1: implies(0 < e, any(all(implies(N <= n, abs(X(n, w) - Y(w)) < e) for n in nat) for N in nat)) = auto(exn)
            near2: all(implies(0 < e, any(all(implies(N <= n, abs(X(n, w) - Y(w)) < e) for n in nat) for N in nat)) for e in real) = auto(c1)
            lim: seq_lim(lambda n: X(n, w), Y(w)) = by(L.seq_lim_def, near2)
        lims: all(seq_lim(lambda n: X(n, w), Y(w)) for w in nat) = auto(lim)
        pl2: seq_lim(psum(lambda k: x(k) * x(k)), r) = by(pl)
        iy: has_lebesgue_integral(D, m, Y, r) = L.lebesgue_integral_monotone(fis, sts, lims, pl2)
        iy2: has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) = by(iy)
        exr: any(has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) for r in real) = by(iy2, witness=r)
        bw: x in iset(l2_space(D, m)) = by(mem, L.conjI(rvx, exr))
    bwd: implies(any(all(p(n) <= b for n in nat) for b in real), x in iset(l2_space(D, m))) = auto(bw)
    return by(blast, fwd, bwd)


@theorem(theory='l2_spaces')
def is_hilbert_l2_sequences():
    "The square summable sequences are a Hilbert space with a definite inner product: no point has measure 0."
    show(is_hilbert(l2_space({A for A in l2nsets if finite(A)}, lambda A: real(card(A)))))
    D = {A for A in l2nsets if finite(A)}

    def m(A: Set[nat]):
        return real(card(A))

    H = l2_space(D, m)
    sh: is_semi_hilbert(H) = L.is_semi_hilbert_l2_sequences
    si: is_semi_ispace(H) = L.conjD1(L.is_semi_hilbert_def(sh))
    for x in Fn[nat, real]:
        if x in iset(H):
            hx: x in iset(H)
            mem: (x in iset(H)) == (random_var(measurable_sets(D), x) and any(has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) for r in real)) = l2_mem(D=D, m=m, X=x)
            px: random_var(measurable_sets(D), x) and any(has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) for r in real) = by(mem, hx)
            ex: any(has_lebesgue_integral(D, m, lambda w: x(w) * x(w), r) for r in real) = L.conjD2(px)
            if inner(H, x, x) == 0:
                z: inner(H, x, x) == 0
                r, hr = choose(ex)
                iv: inner(H, x, x) == r = l2_inner_value(hr)
                r0: r == 0 = linarith(iv, z)
                for k in nat:
                    one: has_lebesgue_integral(D, m, lambda w: x(k) * x(k) if w == k else 0, x(k) * x(k)) = l2_single_integral(x=x, k=k)
                    for w in nat:
                        sq: 0 <= x(w) * x(w) = L.real_le_square
                        if w == k:
                            wk: w == k
                            e1: (x(k) * x(k) if w == k else 0) == x(k) * x(k) = L.if_P1(wk)
                            e2: x(w) * x(w) == x(k) * x(k) = by(wk)
                            c1: (x(k) * x(k) if w == k else 0) <= x(w) * x(w) = linarith(e1, e2)
                        else:
                            nk: ~(w == k)
                            e3: (x(k) * x(k) if w == k else 0) == 0 = L.if_not_P1(nk)
                            c2: (x(k) * x(k) if w == k else 0) <= x(w) * x(w) = linarith(e3, sq)
                        le: (x(k) * x(k) if w == k else 0) <= x(w) * x(w) = by(blast, c1, c2)
                    les: all((x(k) * x(k) if w == k else 0) <= x(w) * x(w) for w in nat) = auto(le)
                    b: x(k) * x(k) <= r = L.lebesgue_integral_mono(one, hr, les)
                    p: 0 <= x(k) * x(k) = L.real_le_square
                    q: x(k) * x(k) == 0 = linarith(b, p, r0)
                    en: (x(k) * x(k) == 0) == ((x(k) == 0) or (x(k) == 0)) = L.real_entire
                    xk: x(k) == 0 = by(blast, en, q)
                    s0: scale(0, x)(k) == 0 = L.vec_zero_at
                    e: x(k) == scale(0, x)(k) = by(xk, s0)
                res: x == scale(0, x) = L.extension(e)
    c: all(implies(x in iset(H), implies(inner(H, x, x) == 0, x == scale(0, x))) for x in Fn[nat, real]) = auto(res)
    i: is_ispace(H) = by(L.is_ispace_def, L.conjI(si, c))
    return L.hilbert_intro(sh, i)


NEW = [
    ('l2_space',
     {'name': 'l2_mem', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real"}, 'prop': 'X ∈ iset (l2_space D m) ⟷ random_var (measurable_sets D) X ∧ (∃r. has_lebesgue_integral D m (λw. X w * X w) r)'}),
    ('l2_mem',
     {'name': 'l2_inner', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'Y': "'a ⇒ real"}, 'prop': 'inner (l2_space D m) X Y = lebesgue_integral D m (λw. X w * Y w)'}),
    ('l2_inner',
     {'name': 'l2_mem_intro', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'}, 'prop': 'random_var (measurable_sets D) X ⟶ has_lebesgue_integral D m (λw. X w * X w) r ⟶ X ∈ iset (l2_space D m)'}),
    ('l2_mem_intro',
     {'name': 'l2_product_integrable', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'Y': "'a ⇒ real"}, 'prop': 'X ∈ iset (l2_space D m) ⟶ Y ∈ iset (l2_space D m) ⟶ (∃r. has_lebesgue_integral D m (λw. X w * Y w) r) ∧ has_lebesgue_integral D m (λw. X w * Y w) (inner (l2_space D m) X Y)'}),
    ('l2_product_integrable',
     {'name': 'l2_inner_value', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'Y': "'a ⇒ real", 'r': 'real'}, 'prop': 'has_lebesgue_integral D m (λw. X w * Y w) r ⟶ inner (l2_space D m) X Y = r'}),
    ('l2_inner_value',
     {'name': 'l2_add_in', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'Y': "'a ⇒ real"}, 'prop': 'X ∈ iset (l2_space D m) ⟶ Y ∈ iset (l2_space D m) ⟶ X + Y ∈ iset (l2_space D m)'}),
    ('l2_add_in',
     {'name': 'l2_scale_in', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'c': 'real'}, 'prop': 'X ∈ iset (l2_space D m) ⟶ scale c X ∈ iset (l2_space D m)'}),
    ('l2_scale_in',
     {'name': 'is_semi_ispace_l2_space', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real"}, 'prop': 'is_measure D m ⟶ is_semi_ispace (l2_space D m)'}),
    ('is_semi_ispace_l2_space',
     {'name': 'l2_diff_square', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'Y': "'a ⇒ real"}, 'prop': 'X ∈ iset (l2_space D m) ⟶ Y ∈ iset (l2_space D m) ⟶ random_var (measurable_sets D) (λw. X w - Y w) ∧ has_lebesgue_integral D m (λw. (X w - Y w) * (X w - Y w)) (inner (l2_space D m) (X - Y) (X - Y))'}),
    ('l2_diff_square',
     {'name': 'l2_square_level', 'ty': 'thm', 'vars': {'e': 'real', 't': 'real'}, 'prop': '0 < e ⟶ e * e ≤ abs (t * t) ⟷ e ≤ abs t'}),
    ('l2_square_level',
     {'name': 'l2_cauchy_in_measure', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real"}, 'prop': 'is_measure D m ⟶ (∀n. X n ∈ iset (l2_space D m)) ⟶ (∀ep. 0 < ep ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ (∃d. has_lebesgue_integral D m (λw. (X i w - X j w) * (X i w - X j w)) d ∧ d < ep))) ⟶ (∀e. 0 < e ⟶ (∀d. 0 < d ⟶ (∃N. ∀p. ∀q. N ≤ p ⟶ N ≤ q ⟶ {w. e ≤ abs (X p w - X q w)} ∈ D ∧ m ({w. e ≤ abs (X p w - X q w)}) ≤ d)))'}),
    ('l2_cauchy_in_measure',
     {'name': 'l2_cauchy_limit', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "nat ⇒ 'a ⇒ real"}, 'prop': 'is_measure D m ⟶ (∀n. X n ∈ iset (l2_space D m)) ⟶ (∀ep. 0 < ep ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ (∃d. has_lebesgue_integral D m (λw. (X i w - X j w) * (X i w - X j w)) d ∧ d < ep))) ⟶ (∃Z. Z ∈ iset (l2_space D m) ∧ (∀ep. 0 < ep ⟶ (∃N. ∀n. N ≤ n ⟶ (∃d. has_lebesgue_integral D m (λw. (X n w - Z w) * (X n w - Z w)) d ∧ d ≤ ep))) ∧ (∃r. (∀k. r k < r (Suc k)) ∧ almost_everywhere D m (λw. seq_lim (λk. X (r k) w) (Z w))))'}),
    ('l2_cauchy_limit',
     {'name': 'l2_cauchy_integrals', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'u': "nat ⇒ 'a ⇒ real"}, 'prop': 'is_measure D m ⟶ ncauchy (inner_nspace (l2_space D m)) u ⟶ (∀n. u n ∈ iset (l2_space D m)) ∧ (∀ep. 0 < ep ⟶ (∃N. ∀i. ∀j. N ≤ i ⟶ N ≤ j ⟶ (∃d. has_lebesgue_integral D m (λw. (u i w - u j w) * (u i w - u j w)) d ∧ d < ep)))'}),
    ('l2_cauchy_integrals',
     {'name': 'l2_nlimit_integrals', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'u': "nat ⇒ 'a ⇒ real", 'Z': "'a ⇒ real"}, 'prop': 'is_measure D m ⟶ (∀n. u n ∈ iset (l2_space D m)) ⟶ Z ∈ iset (l2_space D m) ⟶ (∀ep. 0 < ep ⟶ (∃N. ∀n. N ≤ n ⟶ (∃d. has_lebesgue_integral D m (λw. (u n w - Z w) * (u n w - Z w)) d ∧ d ≤ ep))) ⟶ nlimit (inner_nspace (l2_space D m)) u Z sequentially'}),
    ('l2_nlimit_integrals',
     {'name': 'is_semi_hilbert_l2_space', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real"}, 'prop': 'is_measure D m ⟶ is_semi_hilbert (l2_space D m)'}),
    ('is_semi_hilbert_l2_space',
     {'name': 'l2_le_abs', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': 'x ≤ abs x'}),
    ('l2_le_abs',
     {'name': 'l2_quotient_le', 'ty': 'thm', 'vars': {'x': 'real', 'y': 'real'}, 'prop': '0 < x ⟶ 1 ≤ x * y ⟶ 1 / x ≤ y'}),
    ('l2_quotient_le',
     {'name': 'l2_rv_from_levels', 'ty': 'thm', 'vars': {'F': "'a set set", 'Z': "'a ⇒ real"}, 'prop': 'sigma_algebra F ⟶ (∀c. 0 < c ⟶ {w. c ≤ Z w} ∈ F ∧ {w. Z w ≤ -c} ∈ F) ⟶ random_var F Z'}),
    ('l2_rv_from_levels',
     {'name': 'l2_sub_measure', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set"}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ measurable_sets D) ⟶ measure_on F (F ∩ D) m ∧ is_measure (F ∩ D) m ∧ (∀A. A ∈ F ⟶ A ∈ measurable_sets (F ∩ D))'}),
    ('l2_sub_measure',
     {'name': 'l2_sub_integral', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set", 'X': "'a ⇒ real", 'r': 'real'}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ measurable_sets D) ⟶ random_var F X ⟶ has_lebesgue_integral D m X r ⟷ has_lebesgue_integral (F ∩ D) m X r'}),
    ('l2_sub_integral',
     {'name': 'l2_sub_mem', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set", 'X': "'a ⇒ real"}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ measurable_sets D) ⟶ X ∈ iset (l2_space D m) ⟶ random_var F X ⟶ X ∈ iset (l2_space (F ∩ D) m)'}),
    ('l2_sub_mem',
     {'name': 'l2_neg_le_abs', 'ty': 'thm', 'vars': {'x': 'real'}, 'prop': '-x ≤ abs x'}),
    ('l2_neg_le_abs',
     {'name': 'l2_sub_levels', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set", 'Z': "'a ⇒ real"}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ measurable_sets D) ⟶ Z ∈ iset (l2_space (F ∩ D) m) ⟶ random_var F Z'}),
    ('l2_sub_levels',
     {'name': 'l2_measurable_complete', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set"}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ measurable_sets D) ⟶ ncomplete_in (inner_nspace (l2_space D m)) ({X. X ∈ iset (l2_space D m) ∧ random_var F X})'}),
    ('l2_measurable_complete',
     {'name': 'l2_indicator_in', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set"}, 'prop': 'is_measure D m ⟶ A ∈ D ⟶ (λw. if w ∈ A then 1 else 0) ∈ iset (l2_space D m)'}),
    ('l2_indicator_in',
     {'name': 'l2_integrable_finite', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real"}, 'prop': 'is_measure D m ⟶ univ ∈ D ⟶ X ∈ iset (l2_space D m) ⟶ (∃r. has_lebesgue_integral D m X r)'}),
    ('l2_integrable_finite',
     {'name': 'l2_measurable_subspace', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set"}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀X. ∀Y. X ∈ {Z. Z ∈ iset (l2_space D m) ∧ random_var F Z} ⟶ Y ∈ {Z. Z ∈ iset (l2_space D m) ∧ random_var F Z} ⟶ X + Y ∈ {Z. Z ∈ iset (l2_space D m) ∧ random_var F Z}) ∧ (∀c. ∀X. X ∈ {Z. Z ∈ iset (l2_space D m) ∧ random_var F Z} ⟶ scale c X ∈ {Z. Z ∈ iset (l2_space D m) ∧ random_var F Z}) ∧ (∃X. X ∈ {Z. Z ∈ iset (l2_space D m) ∧ random_var F Z})'}),
    ('l2_measurable_subspace',
     {'name': 'l2_projection', 'ty': 'thm', 'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'F': "'a set set", 'X': "'a ⇒ real"}, 'prop': 'is_measure D m ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ measurable_sets D) ⟶ X ∈ iset (l2_space D m) ⟶ (∃Y. Y ∈ iset (l2_space D m) ∧ random_var F Y ∧ (∀Z. Z ∈ iset (l2_space D m) ⟶ random_var F Z ⟶ inner (l2_space D m) (X - Y) Z = 0))'}),
    ('l2_projection',
     {'name': 'l2_cond_expect', 'ty': 'thm', 'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'F': "'a set set", 'X': "'a ⇒ real", 's': 'real'}, 'prop': 'prob_space M P ⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ M) ⟶ random_var M X ⟶ has_expect M P (λw. X w * X w) s ⟶ (∃Y. has_cond_expect M M P F X Y ∧ random_var F Y ∧ Y ∈ iset (l2_space M P) ∧ (∀Z. Z ∈ iset (l2_space M P) ⟶ random_var F Z ⟶ inner (l2_space M P) (X - Y) Z = 0))'}),
    ('l2_cond_expect',
     {'name': 'is_measure_counting', 'ty': 'thm', 'vars': {}, 'prop': 'is_measure ({A::nat set. finite A}) (λA. of_nat (card A)) ∧ (∀A::nat set. A ∈ measurable_sets ({A1. finite A1}))'}),
    ('is_measure_counting',
     {'name': 'is_semi_hilbert_l2_sequences', 'ty': 'thm', 'vars': {}, 'prop': 'is_semi_hilbert (l2_space ({A::nat set. finite A}) (λA. of_nat (card A)))'}),
    ('is_semi_hilbert_l2_sequences',
     {'name': 'l2_single_integral', 'ty': 'thm', 'vars': {'x': 'nat ⇒ real', 'k': 'nat'}, 'prop': 'has_lebesgue_integral ({A. finite A}) (λA. of_nat (card A)) (λw. if w = k then x k * x k else 0) (x k * x k)'}),
    ('l2_single_integral',
     {'name': 'l2_psum_single', 'ty': 'thm', 'vars': {'x': 'nat ⇒ real', 'n': 'nat', 'w': 'nat'}, 'prop': 'psum (λk. if w = k then x k * x k else 0) n = (if w < n then x w * x w else 0)'}),
    ('l2_psum_single',
     {'name': 'l2_first_integral', 'ty': 'thm', 'vars': {'x': 'nat ⇒ real', 'n': 'nat'}, 'prop': 'has_lebesgue_integral ({A. finite A}) (λA. of_nat (card A)) (λw. if w < n then x w * x w else 0) (psum (λk. x k * x k) n)'}),
    ('l2_first_integral',
     {'name': 'l2_sequences_mem', 'ty': 'thm', 'vars': {'x': 'nat ⇒ real'}, 'prop': 'x ∈ iset (l2_space ({A. finite A}) (λA. of_nat (card A))) ⟷ (∃b. ∀n. psum (λk. x k * x k) n ≤ b)'}),
    ('l2_sequences_mem', {'name': 'is_hilbert_l2_sequences', 'ty': 'thm', 'vars': {}, 'prop': 'is_hilbert (l2_space ({A::nat set. finite A}) (λA. of_nat (card A)))'}),
]
