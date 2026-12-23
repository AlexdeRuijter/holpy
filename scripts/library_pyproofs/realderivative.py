# ruff: noqa: F821, F722, F841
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


from typing import TypeVar  # noqa: E402

a = TypeVar("a")  # the type variable of the stored statements


@theorem(theory="realderivative")
def has_real_derivative_neg(f: Fn[real, real], f1: real, net: "real net"):
    given(h=has_real_derivative(f, f1, net))
    show(has_real_derivative(lambda x: -f(x), -f1, net))
    d: tendsto_real(lambda x: real_inverse(x - netlimit(net)) * (f(x) - (f(netlimit(net)) + f1 * (x - netlimit(net)))), 0, net) = by(L.has_real_derivative_def, h)
    n: tendsto_real(lambda x: -(real_inverse(x - netlimit(net)) * (f(x) - (f(netlimit(net)) + f1 * (x - netlimit(net))))), 0, net) = by(L.reallim_null_neg, d)
    for x in real:
        eq: (-(real_inverse(x - netlimit(net)) * (f(x) - (f(netlimit(net)) + f1 * (x - netlimit(net)))))
             == real_inverse(x - netlimit(net)) * (-f(x) - (-f(netlimit(net)) + -f1 * (x - netlimit(net))))) = ring
    ev: eventually(lambda x: -(real_inverse(x - netlimit(net)) * (f(x) - (f(netlimit(net)) + f1 * (x - netlimit(net)))))
                   == real_inverse(x - netlimit(net)) * (-f(x) - (-f(netlimit(net)) + -f1 * (x - netlimit(net)))), net) = L.always_eventually
    t: tendsto_real(lambda x: real_inverse(x - netlimit(net)) * (-f(x) - (-f(netlimit(net)) + -f1 * (x - netlimit(net)))), 0, net) = L.reallim_transform_eventually(ev, n)
    return by(L.has_real_derivative_def, t)


@theorem(theory="realderivative")
def has_real_derivative_inv_basic(x: real):
    given(hx=~(x == 0))
    show(has_real_derivative(real_inverse, -real_inverse(power(x, 2)), atreal(x)))
    # (1/y - 1/x) / (y - x) = -(1/y * 1/x) near x, and 1/y tends to 1/x
    id: tendsto_real(lambda y: y, x, atreal(x)) = L.reallim_atreal_id
    inv0: tendsto_real(lambda y: real_inverse(y), real_inverse(x), atreal(x)) = L.reallim_inverse(id, hx)
    inv: tendsto_real(real_inverse, real_inverse(x), atreal(x)) = inv0
    m: tendsto_real(lambda y: -real_inverse(x) * real_inverse(y), -real_inverse(x) * real_inverse(x), atreal(x)) = L.reallim_lmul(inv)
    pos: 0 < abs(x) = L.real_abs_nz(hx)
    for y in real:
        if 0 < abs(y - x):
            if abs(y - x) < abs(x):
                if y == 0:
                    b1: False = arith
                y0: ~(y == 0) = auto
                if y - x == 0:
                    b2: False = arith
                yx0: ~(y - x == 0) = auto
                iy: real_inverse(y) * y == 1 = L.real_mul_linv
                ix: real_inverse(x) * x == 1 = L.real_mul_linv
                iyx: real_inverse(y - x) * (y - x) == 1 = L.real_mul_linv
                num: ((-real_inverse(x) * real_inverse(y)) * (y - x) == real_inverse(y) * (real_inverse(x) * x) - real_inverse(x) * (real_inverse(y) * y)
                      == real_inverse(y) * 1 - real_inverse(x) * 1 == real_inverse(y) - real_inverse(x)) = by(ring, (ix, iy), ring)
                q: ((real_inverse(y) - real_inverse(x)) / (y - x) == (-real_inverse(x) * real_inverse(y)) * (y - x) * real_inverse(y - x)
                    == (-real_inverse(x) * real_inverse(y)) * (real_inverse(y - x) * (y - x)) == (-real_inverse(x) * real_inverse(y)) * 1
                    == -real_inverse(x) * real_inverse(y)) = by((num, L.real_divide_def), ring, iyx, L.real_mul_rid)
                q1: -real_inverse(x) * real_inverse(y) == (real_inverse(y) - real_inverse(x)) / (y - x) = q
    both: 0 < abs(x) and all(implies(0 < abs(y - x), implies(abs(y - x) < abs(x), -real_inverse(x) * real_inverse(y) == (real_inverse(y) - real_inverse(x)) / (y - x))) for y in real) = auto
    ex: any(0 < d and all(implies(0 < abs(y - x), implies(abs(y - x) < d, -real_inverse(x) * real_inverse(y) == (real_inverse(y) - real_inverse(x)) / (y - x))) for y in real) for d in real) = by(witness=abs(x))
    ev: eventually(lambda y: -real_inverse(x) * real_inverse(y) == (real_inverse(y) - real_inverse(x)) / (y - x), atreal(x)) = L.eventually_atreal
    lim: tendsto_real(lambda y: (real_inverse(y) - real_inverse(x)) / (y - x), -real_inverse(x) * real_inverse(x), atreal(x)) = L.reallim_transform_eventually(ev, m)
    sq: real_inverse(power(x, 2)) == real_inverse(x * x) == real_inverse(x) * real_inverse(x) = by(L.real_pow_2, L.real_inv_mul)
    val: -real_inverse(x) * real_inverse(x) == -(real_inverse(x) * real_inverse(x)) == -real_inverse(power(x, 2)) = by(ring, sq)
    der: has_real_derivative(real_inverse, -real_inverse(x) * real_inverse(x), atreal(x)) = by(L.has_real_derivative_atreal, lim)
    return by(val, der)


@theorem(theory="realderivative")
def real_differentiable_on_sum(s: Set[a], f: Fn[a, real, real], f1: Fn[a, real], t: Set[real]):
    given(hs=finite(s), h=all(implies(i in s, real_differentiable_on(f(i), t)) for i in a))
    show(real_differentiable_on(lambda x: sum(s, lambda i: f(i, x)), t))
    for x in real:
        if x in t:
            for i in a:
                if i in s:
                    da: real_differentiable_on(f(i), t) = h
                    d: all(implies(y in t, any(has_real_derivative(f(i), d1, within(atreal(y), t)) for d1 in real)) for y in real) = by(L.real_differentiable_on_def, da)
                    e: any(has_real_derivative(f(i), d1, within(atreal(x), t)) for d1 in real) = d
                    d1 = choose(e)
                    c1: has_real_derivative(f(i), Some(lambda d1: has_real_derivative(f(i), d1, within(atreal(x), t))), within(atreal(x), t)) = L.someI(P=lambda d1: has_real_derivative(f(i), d1, within(atreal(x), t)), x=d1)
            sm: has_real_derivative(lambda x1: sum(s, lambda i: f(i, x1)), sum(s, lambda i: Some(lambda d1: has_real_derivative(f(i), d1, within(atreal(x), t)))), within(atreal(x), t)) = L.has_real_derivative_sum
            ex: any(has_real_derivative(lambda x1: sum(s, lambda i: f(i, x1)), d1, within(atreal(x), t)) for d1 in real) = by(witness=sum(s, lambda i: Some(lambda d1: has_real_derivative(f(i), d1, within(atreal(x), t)))))
    return L.real_differentiable_on_def


@theorem(theory="realderivative")
def real_derivative_ivt_increasing(a: real, b: real, f: Fn[real, real], f1: Fn[real, real]):
    given(hab=a <= b, h=all(implies(x in real_closed_interval(a, b), has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b)))) for x in real))
    show(all(implies(f1(a) <= t, implies(t <= f1(b), any(x in real_closed_interval(a, b) and f1(x) == t for x in real))) for t in real))
    a_in: a in real_closed_interval(a, b) = by(L.in_real_closed_interval, auto)
    b_in: b in real_closed_interval(a, b) = by(L.in_real_closed_interval, auto)
    for t in real:
        if f1(a) <= t:
            if t <= f1(b):
                # g x = f x - t * x has derivative f1 x - t, and attains its minimum on [a, b]
                for x in real:
                    if x in real_closed_interval(a, b):
                        d1: has_real_derivative(f, f1(x), within(atreal(x), real_closed_interval(a, b))) = h
                        d2: has_real_derivative(lambda y: y, 1, within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_id
                        d3: has_real_derivative(lambda y: t * y, t * 1, within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_lmul_within(d2)
                        dg: has_real_derivative(lambda y: f(y) - t * y, f1(x) - t * 1, within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_sub(d1, d3)
                for x in real:
                    if x in real_closed_interval(a, b):
                        dgx: has_real_derivative(lambda y: f(y) - t * y, f1(x) - t * 1, within(atreal(x), real_closed_interval(a, b))) = dg
                        cx: real_continuous(lambda y: f(y) - t * y, within(atreal(x), real_closed_interval(a, b))) = L.has_real_derivative_imp_continuous_withinreal(dgx)
                cont: real_continuous_on(lambda y: f(y) - t * y, real_closed_interval(a, b)) = L.real_continuous_on_eq_continuous_within
                if real_closed_interval(a, b) == set():
                    none: ~(a in real_closed_interval(a, b)) = by(real_closed_interval(a, b) == set(), L.member_empty)
                    bad: False = L.negE(none, a_in)
                nonempty: ~(real_closed_interval(a, b) == set()) = auto
                cpt: real_compact(real_closed_interval(a, b)) = L.real_compact_interval
                inf: any(x in real_closed_interval(a, b) and all(implies(y in real_closed_interval(a, b), f(x) - t * x <= f(y) - t * y) for y in real) for x in real) = L.real_continuous_attains_inf(cpt, nonempty, cont)
                c = choose(inf)
                c_in: c in real_closed_interval(a, b) = auto
                bounds: a <= c and c <= b = by(L.in_real_closed_interval, c_in)
                least: all(implies(y in real_closed_interval(a, b), f(c) - t * c <= f(y) - t * y) for y in real) = auto
                dc: has_real_derivative(lambda y: f(y) - t * y, f1(c) - t * 1, within(atreal(c), real_closed_interval(a, b))) = dg
                if f1(a) == t:
                    wa: a in real_closed_interval(a, b) and f1(a) == t = auto
                    ex: any(x in real_closed_interval(a, b) and f1(x) == t for x in real) = by(witness=a)
                else:
                    if f1(b) == t:
                        wb: b in real_closed_interval(a, b) and f1(b) == t = auto
                        ex: any(x in real_closed_interval(a, b) and f1(x) == t for x in real) = by(witness=b)
                    else:
                        if a == b:
                            e1: f1(a) == f1(b) = auto
                            e2: f1(a) == t = linarith
                            e3: False = L.negE
                        nab: ~(a == b) = L.negI
                        lt: a < b = by(arith, hab, nab)
                        one: 0 < real(1) = linarith
                        if c == a:
                            for y in real:
                                if y in real_closed_interval(a, b) and abs(y - a) < 1:
                                    y_in: y in real_closed_interval(a, b) = auto
                                    m0: f(c) - t * c <= f(y) - t * y = least
                                    m1: f(a) - t * a <= f(y) - t * y = by(c == a, m0)
                            da: has_real_derivative(lambda y: f(y) - t * y, f1(a) - t * 1, within(atreal(a), real_closed_interval(a, b))) = dg
                            p: 0 <= f1(a) - t * 1 = L.real_derivative_pos_left_minimum(lt, one, da, m1)
                            na0: f1(a) == t = linarith
                            na: False = L.negE
                        if c == b:
                            for y in real:
                                if y in real_closed_interval(a, b) and abs(y - b) < 1:
                                    y_in: y in real_closed_interval(a, b) = auto
                                    m0: f(c) - t * c <= f(y) - t * y = least
                                    m2: f(b) - t * b <= f(y) - t * y = by(c == b, m0)
                            db: has_real_derivative(lambda y: f(y) - t * y, f1(b) - t * 1, within(atreal(b), real_closed_interval(a, b))) = dg
                            q: f1(b) - t * 1 <= 0 = L.real_derivative_neg_right_minimum(lt, one, db, m2)
                            nb0: f1(b) == t = linarith
                            nb: False = L.negE
                        ac: ~(c == a) = L.negI
                        cb: ~(c == b) = L.negI
                        ins: a < c and c < b = by(arith, bounds, ac, cb)
                        c_open: c in real_open_interval(a, b) = L.in_real_open_interval
                        sub: real_open_interval(a, b) <= real_closed_interval(a, b) = L.real_interval_open_subset_closed
                        op: real_open(real_open_interval(a, b)) = L.real_open_real_interval
                        do: has_real_derivative(lambda y: f(y) - t * y, f1(c) - t * 1, within(atreal(c), real_open_interval(a, b))) = L.has_real_derivative_within_subset(dc, sub)
                        dat: has_real_derivative(lambda y: f(y) - t * y, f1(c) - t * 1, atreal(c)) = L.has_real_derivative_within_real_open(c_open, op, do)
                        for y in real:
                            if y in real_open_interval(a, b):
                                y_in: y in real_closed_interval(a, b) = L.subsetE(sub)
                                m3: f(c) - t * c <= f(y) - t * y = least
                        ext: all(implies(y in real_open_interval(a, b), f(y) - t * y <= f(c) - t * c) for y in real) | all(implies(y in real_open_interval(a, b), f(c) - t * c <= f(y) - t * y) for y in real) = auto
                        z: f1(c) - t * 1 == 0 = L.real_derivative_zero_maxmin(c_open, op, dat, ext)
                        val: f1(c) == t = linarith
                        wc: c in real_closed_interval(a, b) and f1(c) == t = auto
                        ex: any(x in real_closed_interval(a, b) and f1(x) == t for x in real) = by(witness=c)


@theorem(theory="realderivative")
def has_real_derivative_inverse_basic(f: Fn[real, real], f1: real, g: Fn[real, real], t: Set[real], y: real):
    given(hf=has_real_derivative(f, f1, atreal(g(y))), h0=~(f1 == 0), hg=real_continuous(g, atreal(y)),
          ht=real_open(t), hy=y in t, hinv=all(implies(z in t, f(g(z)) == z) for z in real))
    show(has_real_derivative(g, real_inverse(f1), atreal(y)))
    # Caratheodory: f b - f (g y) = q b * (b - g y) with q continuous at g y, q (g y) = f1
    car: any(all(f(b) - f(g(y)) == q(b) * (b - g(y)) for b in real) and real_continuous(q, atreal(g(y))) and q(g(y)) == f1 for q in type(f)) = by(L.has_real_derivative_caratheodory_atreal, hf)
    q = choose(car)
    slope: all(f(b) - f(g(y)) == q(b) * (b - g(y)) for b in real) = auto
    qc: real_continuous(q, atreal(g(y))) = auto
    qy: q(g(y)) == f1 = auto
    gl: tendsto_real(g, g(y), atreal(y)) = by(L.real_continuous_atreal, hg)
    ql: tendsto_real(lambda z: q(g(z)), q(g(y)), atreal(y)) = L.reallim_real_continuous_function(qc, gl)
    ql1: tendsto_real(lambda z: q(g(z)), f1, atreal(y)) = by(qy, ql)
    il: tendsto_real(lambda z: real_inverse(q(g(z))), real_inverse(f1), atreal(y)) = L.reallim_inverse(ql1, h0)
    fy: f(g(y)) == y = hinv
    opn: all(implies(x in t, any(0 < r and all(implies(abs(x1 - x) < r, x1 in t) for x1 in real) for r in real)) for x in real) = by(L.real_open_def, ht)
    ball: any(0 < r and all(implies(abs(x1 - y) < r, x1 in t) for x1 in real) for r in real) = opn
    r = choose(ball)
    rpos: 0 < r = auto
    rin: all(implies(abs(x1 - y) < r, x1 in t) for x1 in real) = auto
    for z in real:
        if 0 < abs(z - y):
            if abs(z - y) < r:
                zt: z in t = rin
                fz: f(g(z)) == z = hinv
                s1: f(g(z)) - f(g(y)) == q(g(z)) * (g(z) - g(y)) = slope
                s_z: z == f(g(z)) = fz
                s_y: y == f(g(y)) = fy
                s2: z - y == f(g(z)) - f(g(y)) == q(g(z)) * (g(z) - g(y)) = by((s_z, s_y), s1)
                zy: ~(z - y == 0) = by(arith, 0 < abs(z - y))
                if q(g(z)) == 0:
                    b2: z - y == 0 * (g(z) - g(y)) == 0 = by((s2, q(g(z)) == 0), L.real_mul_lzero)
                    b3: False = L.negE(zy, b2)
                q0: ~(q(g(z)) == 0) = L.negI
                iq: real_inverse(q(g(z))) * q(g(z)) == 1 = L.real_mul_linv(q0)
                iz: real_inverse(z - y) * (z - y) == 1 = L.real_mul_linv(zy)
                num: real_inverse(q(g(z))) * (z - y) == real_inverse(q(g(z))) * (q(g(z)) * (g(z) - g(y))) == (real_inverse(q(g(z))) * q(g(z))) * (g(z) - g(y)) == 1 * (g(z) - g(y)) == g(z) - g(y) = by(s2, ring, iq, L.real_mul_lid)
                res: ((g(z) - g(y)) / (z - y) == (real_inverse(q(g(z))) * (z - y)) * real_inverse(z - y) == real_inverse(q(g(z))) * (real_inverse(z - y) * (z - y))
                      == real_inverse(q(g(z))) * 1 == real_inverse(q(g(z)))) = by((L.real_divide_def, num), ring, iz, L.real_mul_rid)
                eq: real_inverse(q(g(z))) == (g(z) - g(y)) / (z - y) = res
    near: 0 < r and all(implies(0 < abs(z - y), implies(abs(z - y) < r, real_inverse(q(g(z))) == (g(z) - g(y)) / (z - y))) for z in real) = auto
    ex: any(0 < d and all(implies(0 < abs(z - y), implies(abs(z - y) < d, real_inverse(q(g(z))) == (g(z) - g(y)) / (z - y))) for z in real) for d in real) = by(witness=r)
    ev: eventually(lambda z: real_inverse(q(g(z))) == (g(z) - g(y)) / (z - y), atreal(y)) = L.eventually_atreal
    lim: tendsto_real(lambda z: (g(z) - g(y)) / (z - y), real_inverse(f1), atreal(y)) = L.reallim_transform_eventually(ev, il)
    return by(L.has_real_derivative_atreal, lim)


@theorem(theory="realderivative")
def lhospital(c: real, d: real, f: Fn[real, real], f1: Fn[real, real], g: Fn[real, real], g1: Fn[real, real], l: real):
    given(hd=0 < d,
          h=all(implies(0 < abs(x - c), implies(abs(x - c) < d, has_real_derivative(f, f1(x), atreal(x)) and (has_real_derivative(g, g1(x), atreal(x)) and ~(g1(x) == 0)))) for x in real),
          hf=tendsto_real(f, 0, atreal(c)), hg=tendsto_real(g, 0, atreal(c)), hq=tendsto_real(lambda x: f1(x) / g1(x), l, atreal(c)))
    show(tendsto_real(lambda x: f(x) / g(x), l, atreal(c)))
    # lhospital_lemma for f and g with their value at c replaced by 0
    for x in real:
        if 0 < abs(x - c):
            xc: ~(x == c) = by(arith, 0 < abs(x - c))
            nf: f(x) == IF(x == c, 0, f(x)) = L.if_not_P1
            ng: g(x) == IF(x == c, 0, g(x)) = L.if_not_P1
            nfg: f(x) == IF(x == c, 0, f(x)) and g(x) == IF(x == c, 0, g(x)) = L.conjI(nf, ng)
    for x in real:
        if 0 < abs(x - c):
            if abs(x - c) < d:
                hx: has_real_derivative(f, f1(x), atreal(x)) and (has_real_derivative(g, g1(x), atreal(x)) and ~(g1(x) == 0)) = h
                dg: has_real_derivative(g, g1(x), atreal(x)) and ~(g1(x) == 0) = L.conjD2(hx)
                for y in real:
                    if abs(y - x) < abs(x - c):
                        yc: 0 < abs(y - c) = by(arith, abs(y - x) < abs(x - c))
                        ny: f(y) == IF(y == c, 0, f(y)) and g(y) == IF(y == c, 0, g(y)) = nfg
                        nyf: f(y) == IF(y == c, 0, f(y)) = L.conjD1(ny)
                for y in real:
                    if abs(y - x) < abs(x - c):
                        yc: 0 < abs(y - c) = by(arith, abs(y - x) < abs(x - c))
                        ny: f(y) == IF(y == c, 0, f(y)) and g(y) == IF(y == c, 0, g(y)) = nfg
                        nyg: g(y) == IF(y == c, 0, g(y)) = L.conjD2(ny)
                df0: has_real_derivative(f, f1(x), atreal(x)) = L.conjD1(hx)
                dg0: has_real_derivative(g, g1(x), atreal(x)) = L.conjD1(dg)
                dF: has_real_derivative(lambda y: IF(y == c, 0, f(y)), f1(x), atreal(x)) = L.has_real_derivative_transform_atreal(0 < abs(x - c), nyf, df0)
                dG: has_real_derivative(lambda y: IF(y == c, 0, g(y)), g1(x), atreal(x)) = L.has_real_derivative_transform_atreal(0 < abs(x - c), nyg, dg0)
                gn: ~(g1(x) == 0) = L.conjD2(dg)
                dGn: has_real_derivative(lambda y: IF(y == c, 0, g(y)), g1(x), atreal(x)) and ~(g1(x) == 0) = L.conjI(dG, gn)
                dFG: has_real_derivative(lambda y: IF(y == c, 0, f(y)), f1(x), atreal(x)) and (has_real_derivative(lambda y: IF(y == c, 0, g(y)), g1(x), atreal(x)) and ~(g1(x) == 0)) = L.conjI(dF, dGn)
    for x in real:
        if 0 < abs(x - c):
            if abs(x - c) < d:
                a1: f(x) == IF(x == c, 0, f(x)) and g(x) == IF(x == c, 0, g(x)) = nfg
                a2: f(x) == IF(x == c, 0, f(x)) = L.conjD1(a1)
    for x in real:
        if 0 < abs(x - c):
            if abs(x - c) < d:
                b1: f(x) == IF(x == c, 0, f(x)) and g(x) == IF(x == c, 0, g(x)) = nfg
                b2: g(x) == IF(x == c, 0, g(x)) = L.conjD2(b1)
    for x in real:
        if 0 < abs(x - c):
            if abs(x - c) < d:
                e2: f(x) == IF(x == c, 0, f(x)) = auto
                e3: g(x) == IF(x == c, 0, g(x)) = auto
                e4: IF(x == c, 0, f(x)) / IF(x == c, 0, g(x)) == f(x) / IF(x == c, 0, g(x)) == f(x) / g(x) = by(e2, e3)
    na: 0 < d and all(implies(0 < abs(x - c), implies(abs(x - c) < d, f(x) == IF(x == c, 0, f(x)))) for x in real) = L.conjI
    xa: any(0 < r and all(implies(0 < abs(x - c), implies(abs(x - c) < r, f(x) == IF(x == c, 0, f(x)))) for x in real) for r in real) = by(witness=d)
    ea: eventually(lambda x: f(x) == IF(x == c, 0, f(x)), atreal(c)) = L.eventually_atreal
    nb: 0 < d and all(implies(0 < abs(x - c), implies(abs(x - c) < d, g(x) == IF(x == c, 0, g(x)))) for x in real) = L.conjI
    xb: any(0 < r and all(implies(0 < abs(x - c), implies(abs(x - c) < r, g(x) == IF(x == c, 0, g(x)))) for x in real) for r in real) = by(witness=d)
    eb: eventually(lambda x: g(x) == IF(x == c, 0, g(x)), atreal(c)) = L.eventually_atreal
    nc: 0 < d and all(implies(0 < abs(x - c), implies(abs(x - c) < d, IF(x == c, 0, f(x)) / IF(x == c, 0, g(x)) == f(x) / g(x))) for x in real) = L.conjI
    xc: any(0 < r and all(implies(0 < abs(x - c), implies(abs(x - c) < r, IF(x == c, 0, f(x)) / IF(x == c, 0, g(x)) == f(x) / g(x))) for x in real) for r in real) = by(witness=d)
    ec: eventually(lambda x: IF(x == c, 0, f(x)) / IF(x == c, 0, g(x)) == f(x) / g(x), atreal(c)) = L.eventually_atreal
    tf: tendsto_real(lambda x: IF(x == c, 0, f(x)), 0, atreal(c)) = L.reallim_transform_eventually(ea, hf)
    tg: tendsto_real(lambda x: IF(x == c, 0, g(x)), 0, atreal(c)) = L.reallim_transform_eventually(eb, hg)
    cc: c == c = auto
    f0: IF(c == c, 0, f(c)) == 0 = L.if_P1
    g0: IF(c == c, 0, g(c)) == 0 = L.if_P1
    lim: tendsto_real(lambda x: IF(x == c, 0, f(x)) / IF(x == c, 0, g(x)), l, atreal(c)) = L.lhospital_lemma(hd, f0, g0, tf, tg, hq)
    return L.reallim_transform_eventually(ec, lim)
