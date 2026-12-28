# ruff: noqa: F821, F722, F841, F842  (F841, F842: a step that only states a fact is a local name)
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


from holpy.data.set import setT  # noqa: E402
from holpy.kernel.type import RealType  # noqa: E402
from holpy.pyproof import Domain, register_domain  # noqa: E402



@register_domain("real_sets")
def _real_sets(compiler, node):
    """``for s in real_sets``: pyproof has no domain for the sets of reals."""
    return Domain(setT(RealType))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = [
    ("real_differentiable_on_imp_differentiable_atreal", {
        "name": "real_slope_function", "ty": "thm", "vars": {"a": "real", "f": "real ⇒ real", "f1": "real"},
        "prop": "∃q. (∀b. f b - f a = q b * (b - a)) ∧ q a = f1 ∧ (∀b. ¬(b = a) ⟶ q b = (f b - f a) / (b - a))"}),
    ("has_real_derivative_zero_unique", {
        "name": "has_real_derivative_imp_reallim_within", "ty": "thm",
        "vars": {"e": "real", "f": "real ⇒ real", "f1": "real", "s": "real set", "x": "real"},
        "prop": "has_real_derivative f f1 (within (atreal x) s) ⟶ 0 < e ⟶ (∃d. 0 < d ∧ (∀y. y ∈ s ⟶ 0 < abs (y - x) ⟶ abs (y - x) < d ⟶ abs (f y - f x) < e))"}),
    ("has_real_derivative_inverse_basic", {
        "name": "real_continuous_injective_preimage", "ty": "thm",
        "vars": {"e": "real", "f": "real ⇒ real", "g": "real ⇒ real", "x": "real"},
        "prop": "0 < e ⟶ real_continuous_on f (real_closed_interval (x - e) (x + e)) ⟶ (∀u. u ∈ real_closed_interval (x - e) (x + e) ⟶ g (f u) = u) ⟶ (∃d. 0 < d ∧ (∀z. abs (z - f x) < d ⟶ (∃u. u ∈ real_closed_interval (x - e) (x + e) ∧ f u = z)))"}),
]


@theorem(theory="realderivative")
def real_slope_function(f: Fn[real, real], a: real, f1: real):
    show(any(all(f(b) - f(a) == q(b) * (b - a) for b in real) and (q(a) == f1 and all(implies(~(b == a), q(b) == (f(b) - f(a)) / (b - a)) for b in real)) for q in type(f)))
    for b in real:
        if ~(b == a):
            off: IF(b == a, f1, (f(b) - f(a)) / (b - a)) == (f(b) - f(a)) / (b - a) = L.if_not_P1
    for b in real:
        if b == a:
            z: b - a == 0 = by(arith, b == a)
            for k in real:
                kz: k * (b - a) == k * 0 == 0 = by(z, ring)
            k0: IF(b == a, f1, (f(b) - f(a)) / (b - a)) * (b - a) == 0 = kz
            s1: f(b) - f(a) == f(a) - f(a) == 0 == IF(b == a, f1, (f(b) - f(a)) / (b - a)) * (b - a) = by(b == a, ring, k0)
        else:
            nz: ~(b - a == 0) = by(arith, ~(b == a))
            o: IF(b == a, f1, (f(b) - f(a)) / (b - a)) == (f(b) - f(a)) / (b - a) = off
            i: real_inverse(b - a) * (b - a) == 1 = L.real_mul_linv(nz)
            s2: f(b) - f(a) == (f(b) - f(a)) * 1 == (f(b) - f(a)) * (real_inverse(b - a) * (b - a)) == (f(b) - f(a)) * real_inverse(b - a) * (b - a) == (f(b) - f(a)) / (b - a) * (b - a) == IF(b == a, f1, (f(b) - f(a)) / (b - a)) * (b - a) = by(ring, i, ring, L.real_divide_def, o)
    aa: a == a = auto
    at: IF(a == a, f1, (f(a) - f(a)) / (a - a)) == f1 = L.if_P1
    sl: all(f(b) - f(a) == IF(b == a, f1, (f(b) - f(a)) / (b - a)) * (b - a) for b in real) = auto
    al = L.conjI(sl, L.conjI(at, off))
    return by(witness=lambda b: IF(b == a, f1, (f(b) - f(a)) / (b - a)))


@theorem(theory="realderivative")
def has_real_derivative_caratheodory_atreal(f: Fn[real, real], f1: real, a: real):
    show(has_real_derivative(f, f1, atreal(a)) == any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, atreal(a)) and g(a) == f1) for g in type(f)))
    one: 0 < real(1) = linarith
    if has_real_derivative(f, f1, atreal(a)):
        lim: tendsto_real(lambda x: (f(x) - f(a)) / (x - a), f1, atreal(a)) = by(L.has_real_derivative_atreal)
        ex: any(all(f(b) - f(a) == q(b) * (b - a) for b in real) and (q(a) == f1 and all(implies(~(b == a), q(b) == (f(b) - f(a)) / (b - a)) for b in real)) for q in type(f)) = L.real_slope_function
        q = choose(ex)
        q1: all(f(b) - f(a) == q(b) * (b - a) for b in real) = auto
        q2: q(a) == f1 = auto
        q3: all(implies(~(b == a), q(b) == (f(b) - f(a)) / (b - a)) for b in real) = auto
        for x in real:
            if 0 < abs(x - a):
                if abs(x - a) < 1:
                    ne: ~(x == a) = by(arith, 0 < abs(x - a))
                    e1: q(x) == (f(x) - f(a)) / (x - a) = q3
                    e2: (f(x) - f(a)) / (x - a) == q(x) = e1
        near: 0 < real(1) and all(implies(0 < abs(x - a), implies(abs(x - a) < 1, (f(x) - f(a)) / (x - a) == q(x))) for x in real) = auto
        w: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, (f(x) - f(a)) / (x - a) == q(x))) for x in real) for d in real) = by(witness=1)
        ev: eventually(lambda x: (f(x) - f(a)) / (x - a) == q(x), atreal(a)) = L.eventually_atreal
        ql: tendsto_real(q, f1, atreal(a)) = L.reallim_transform_eventually(ev, lim)
        ql2: tendsto_real(q, q(a), atreal(a)) = by(q2, ql)
        qc: real_continuous(q, atreal(a)) = by(L.real_continuous_atreal, ql2)
        al = L.conjI(q1, L.conjI(qc, q2))
        right: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, atreal(a)) and g(a) == f1) for g in type(f)) = by(witness=q)
    if any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, atreal(a)) and g(a) == f1) for g in type(f)):
        hyp: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, atreal(a)) and g(a) == f1) for g in type(f))
        g = choose(hyp)
        g1: all(f(b) - f(a) == g(b) * (b - a) for b in real) = auto
        gc: real_continuous(g, atreal(a)) = auto
        ga: g(a) == f1 = auto
        gl: tendsto_real(g, g(a), atreal(a)) = by(L.real_continuous_atreal, gc)
        gl1: tendsto_real(g, f1, atreal(a)) = by(ga, gl)
        for x in real:
            if 0 < abs(x - a):
                if abs(x - a) < 1:
                    nz: ~(x - a == 0) = by(arith, 0 < abs(x - a))
                    i: real_inverse(x - a) * (x - a) == 1 = L.real_mul_linv(nz)
                    s: f(x) - f(a) == g(x) * (x - a) = g1
                    r: (f(x) - f(a)) / (x - a) == g(x) * (x - a) * real_inverse(x - a) == g(x) * (real_inverse(x - a) * (x - a)) == g(x) * 1 == g(x) = by((s, L.real_divide_def), ring, i, L.real_mul_rid)
                    r1: g(x) == (f(x) - f(a)) / (x - a) = r
        near2: 0 < real(1) and all(implies(0 < abs(x - a), implies(abs(x - a) < 1, g(x) == (f(x) - f(a)) / (x - a))) for x in real) = auto
        w2: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, g(x) == (f(x) - f(a)) / (x - a))) for x in real) for d in real) = by(witness=1)
        ev2: eventually(lambda x: g(x) == (f(x) - f(a)) / (x - a), atreal(a)) = L.eventually_atreal
        l2: tendsto_real(lambda x: (f(x) - f(a)) / (x - a), f1, atreal(a)) = L.reallim_transform_eventually(ev2, gl1)
        left: has_real_derivative(f, f1, atreal(a)) = by(L.has_real_derivative_atreal, l2)
    return L.iffI


@theorem(theory="realderivative")
def is_realinterval_clauses_8(a: real, b: real):
    show(is_realinterval({x for x in real if a <= x and x <= b}))
    i: is_realinterval(real_closed_interval(a, b)) = L.is_realinterval_closed_interval
    return by(L.real_closed_interval_def, i)


@theorem(theory="realderivative")
def has_real_derivative_imp_continuous_withinreal(f: Fn[real, real], f1: real, s: Set[real], x: real):
    given(h=has_real_derivative(f, f1, within(atreal(x), s)))
    show(real_continuous(f, within(atreal(x), s)))
    ex: any(has_real_derivative(f, f1, within(atreal(x), s)) for f1 in real) = by(witness=f1)
    d: real_differentiable(f, within(atreal(x), s)) = by(L.real_differentiable_def, ex)
    return L.real_differentiable_imp_continuous_withinreal


@theorem(theory="realderivative")
def has_real_derivative_transform_within(d: real, f: Fn[real, real], f1: real, g: Fn[real, real], s: Set[real], x: real):
    given(hd=0 < d, hx=x in s, h=all(implies(x1 in s, implies(abs(x1 - x) < d, f(x1) == g(x1))) for x1 in real),
          hf=has_real_derivative(f, f1, within(atreal(x), s)))
    show(has_real_derivative(g, f1, within(atreal(x), s)))
    lim: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(L.has_real_derivative_withinreal, hf)
    x0: abs(x - x) < d = by(arith, hd)
    fx: f(x) == g(x) = h
    for y in real:
        if y in s:
            if 0 < abs(y - x):
                if abs(y - x) < d:
                    fy: f(y) == g(y) = h
                    eq: (f(y) - f(x)) / (y - x) == (g(y) - g(x)) / (y - x) == (g(y) - g(x)) / (y - x) = by((fx, fy), L.eq_refl)
    near: 0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, (f(y) - f(x)) / (y - x) == (g(y) - g(x)) / (y - x)))) for y in real) = auto
    w: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, (f(y) - f(x)) / (y - x) == (g(y) - g(x)) / (y - x)))) for y in real) for d in real) = by(witness=d)
    ev: eventually(lambda y: (f(y) - f(x)) / (y - x) == (g(y) - g(x)) / (y - x), within(atreal(x), s)) = L.eventually_withinreal
    l2: tendsto_real(lambda y: (g(y) - g(x)) / (y - x), f1, within(atreal(x), s)) = L.reallim_transform_eventually(ev, lim)
    return by(L.has_real_derivative_withinreal, l2)


@theorem(theory="realderivative")
def has_real_derivative_imp_reallim_within(f: Fn[real, real], f1: real, s: Set[real], x: real, e: real):
    given(h=has_real_derivative(f, f1, within(atreal(x), s)), he=0 < e)
    show(any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(f(y) - f(x)) < e))) for y in real) for d in real))
    # f y - f x is the difference quotient times y - x, and y - x tends to 0
    lim: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(L.has_real_derivative_withinreal, h)
    for c in real:
        if 0 < c:
            for y in real:
                if y in s:
                    if 0 < abs(y - x):
                        if abs(y - x) < c:
                            small: abs(y - x - 0) < c = by(arith, abs(y - x) < c)
            near: 0 < c and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < c, abs(y - x - 0) < c))) for y in real) = auto
            w: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(y - x - 0) < c))) for y in real) for d in real) = by(witness=c)
    id: tendsto_real(lambda y: y - x, 0, within(atreal(x), s)) = by(L.reallim_withinreal, w)
    pr: tendsto_real(lambda y: (f(y) - f(x)) / (y - x) * (y - x), f1 * 0, within(atreal(x), s)) = L.reallim_mul(lim, id)
    eps: all(implies(0 < e, any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) * (y - x) - f1 * 0) < e))) for y in real) for d in real)) for e in real) = by(L.reallim_withinreal, pr)
    ex: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) * (y - x) - f1 * 0) < e))) for y in real) for d in real) = eps
    d = choose(ex)
    dpos: 0 < d = auto
    db: all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs((f(y) - f(x)) / (y - x) * (y - x) - f1 * 0) < e))) for y in real) = auto
    for y in real:
        if y in s:
            if 0 < abs(y - x):
                if abs(y - x) < d:
                    b: abs((f(y) - f(x)) / (y - x) * (y - x) - f1 * 0) < e = db
                    nz: ~(y - x == 0) = by(arith, 0 < abs(y - x))
                    i: real_inverse(y - x) * (y - x) == 1 = L.real_mul_linv(nz)
                    q: (f(y) - f(x)) / (y - x) * (y - x) - f1 * 0 == (f(y) - f(x)) * real_inverse(y - x) * (y - x) - f1 * 0 == (f(y) - f(x)) * (real_inverse(y - x) * (y - x)) == (f(y) - f(x)) * 1 == f(y) - f(x) = by(L.real_divide_def, ring, i, L.real_mul_rid)
                    b1: abs(f(y) - f(x)) < e = by(q, b)
    fin: 0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(f(y) - f(x)) < e))) for y in real) = auto
    return by(witness=d)


@theorem(theory="realderivative")
def real_diff_chain_within(f: Fn[real, real], f1: real, g: Fn[real, real], g1: real, s: Set[real], x: real):
    given(hf=has_real_derivative(f, f1, within(atreal(x), s)), hg=has_real_derivative(g, g1, within(atreal(f(x)), image(f, s))))
    show(has_real_derivative(lambda x1: g(f(x1)), g1 * f1, within(atreal(x), s)))
    # q is the slope of g at f x, with q (f x) = g1; q (f y) tends to g1, also where f y = f x
    ex: any(all(g(b) - g(f(x)) == q(b) * (b - f(x)) for b in real) and (q(f(x)) == g1 and all(implies(~(b == f(x)), q(b) == (g(b) - g(f(x))) / (b - f(x))) for b in real)) for q in type(g)) = L.real_slope_function
    q = choose(ex)
    q1: all(g(b) - g(f(x)) == q(b) * (b - f(x)) for b in real) = auto
    q2: q(f(x)) == g1 = auto
    q3: all(implies(~(b == f(x)), q(b) == (g(b) - g(f(x))) / (b - f(x))) for b in real) = auto
    fl: tendsto_real(lambda y: (f(y) - f(x)) / (y - x), f1, within(atreal(x), s)) = by(L.has_real_derivative_withinreal, hf)
    gl: tendsto_real(lambda z: (g(z) - g(f(x))) / (z - f(x)), g1, within(atreal(f(x)), image(f, s))) = by(L.has_real_derivative_withinreal, hg)
    ge: all(implies(0 < e, any(0 < d and all(implies(z in image(f, s), implies(0 < abs(z - f(x)), implies(abs(z - f(x)) < d, abs((g(z) - g(f(x))) / (z - f(x)) - g1) < e))) for z in real) for d in real)) for e in real) = by(L.reallim_withinreal, gl)
    for e in real:
        if 0 < e:
            e1: any(0 < d and all(implies(z in image(f, s), implies(0 < abs(z - f(x)), implies(abs(z - f(x)) < d, abs((g(z) - g(f(x))) / (z - f(x)) - g1) < e))) for z in real) for d in real) = ge
            c = choose(e1)
            cpos: 0 < c = auto
            cb: all(implies(z in image(f, s), implies(0 < abs(z - f(x)), implies(abs(z - f(x)) < c, abs((g(z) - g(f(x))) / (z - f(x)) - g1) < e))) for z in real) = auto
            e2: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(f(y) - f(x)) < c))) for y in real) for d in real) = L.has_real_derivative_imp_reallim_within(hf, cpos)
            d = choose(e2)
            dpos: 0 < d = auto
            dbd: all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(f(y) - f(x)) < c))) for y in real) = auto
            for y in real:
                if y in s:
                    if 0 < abs(y - x):
                        if abs(y - x) < d:
                            if f(y) == f(x):
                                v: q(f(y)) == q(f(x)) == g1 = by(f(y) == f(x), q2)
                                t: abs(g1 - g1) < e = by(arith, 0 < e)
                                t1: abs(q(f(y)) - g1) < e = by(v, t)
                            else:
                                near: abs(f(y) - f(x)) < c = dbd
                                far: 0 < abs(f(y) - f(x)) = by(arith, ~(f(y) == f(x)))
                                same: f(y) == f(y) and y in s = auto
                                im0: any(f(y) == f(u) and u in s for u in real) = by(witness=y)
                                im: f(y) in image(f, s) = L.in_image
                                t0: abs((g(f(y)) - g(f(x))) / (f(y) - f(x)) - g1) < e = cb
                                v2: q(f(y)) == (g(f(y)) - g(f(x))) / (f(y) - f(x)) = q3
                                t2: abs(q(f(y)) - g1) < e = by(v2, t0)
            both: 0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(q(f(y)) - g1) < e))) for y in real) = auto
            w: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, abs(q(f(y)) - g1) < e))) for y in real) for d in real) = by(witness=d)
    ql: tendsto_real(lambda y: q(f(y)), g1, within(atreal(x), s)) = by(L.reallim_withinreal, w)
    pr: tendsto_real(lambda y: q(f(y)) * ((f(y) - f(x)) / (y - x)), g1 * f1, within(atreal(x), s)) = L.reallim_mul(ql, fl)
    for y in real:
        sl: g(f(y)) - g(f(x)) == q(f(y)) * (f(y) - f(x)) = q1
        eq: q(f(y)) * ((f(y) - f(x)) / (y - x)) == q(f(y)) * ((f(y) - f(x)) * real_inverse(y - x)) == q(f(y)) * (f(y) - f(x)) * real_inverse(y - x) == (g(f(y)) - g(f(x))) / (y - x) = by(L.real_divide_def, ring, (sl, L.real_divide_def))
    ev: eventually(lambda y: q(f(y)) * ((f(y) - f(x)) / (y - x)) == (g(f(y)) - g(f(x))) / (y - x), within(atreal(x), s)) = L.always_eventually
    l2: tendsto_real(lambda y: (g(f(y)) - g(f(x))) / (y - x), g1 * f1, within(atreal(x), s)) = L.reallim_transform_eventually(ev, pr)
    return by(L.has_real_derivative_withinreal, l2)


@theorem(theory="realderivative")
def has_real_derivative_chain(P: Fn[real, bool], f: Fn[real, real], f1: real, g: Fn[real, real], g1: Fn[real, real]):
    given(h=all(implies(P(x), has_real_derivative(g, g1(x), atreal(x))) for x in real))
    show(all(all(implies(has_real_derivative(f, f1, within(atreal(x), s)), implies(P(f(x)), has_real_derivative(lambda x1: g(f(x1)), f1 * g1(f(x)), within(atreal(x), s)))) for s in real_sets) for x in real)
         and all(implies(has_real_derivative(f, f1, atreal(x)), implies(P(f(x)), has_real_derivative(lambda x1: g(f(x1)), f1 * g1(f(x)), atreal(x)))) for x in real))
    for x in real:
        for s in real_sets:
            if has_real_derivative(f, f1, within(atreal(x), s)):
                if P(f(x)):
                    a1: has_real_derivative(g, g1(f(x)), atreal(f(x))) = h
                    a2: has_real_derivative(g, g1(f(x)), within(atreal(f(x)), image(f, s))) = L.has_real_derivative_atreal_within
                    a3: has_real_derivative(lambda x1: g(f(x1)), g1(f(x)) * f1, within(atreal(x), s)) = L.real_diff_chain_within
                    c: g1(f(x)) * f1 == f1 * g1(f(x)) = ring
                    a4: has_real_derivative(lambda x1: g(f(x1)), f1 * g1(f(x)), within(atreal(x), s)) = by(c, a3)
    for x in real:
        if has_real_derivative(f, f1, atreal(x)):
            if P(f(x)):
                b1: has_real_derivative(g, g1(f(x)), atreal(f(x))) = h
                b3: has_real_derivative(lambda x1: g(f(x1)), g1(f(x)) * f1, atreal(x)) = L.real_diff_chain_atreal
                c2: g1(f(x)) * f1 == f1 * g1(f(x)) = ring
                b4: has_real_derivative(lambda x1: g(f(x1)), f1 * g1(f(x)), atreal(x)) = by(c2, b3)
    within_form: all(all(implies(has_real_derivative(f, f1, within(atreal(x), s)), implies(P(f(x)), has_real_derivative(lambda x1: g(f(x1)), f1 * g1(f(x)), within(atreal(x), s)))) for s in real_sets) for x in real) = auto
    at_form: all(implies(has_real_derivative(f, f1, atreal(x)), implies(P(f(x)), has_real_derivative(lambda x1: g(f(x1)), f1 * g1(f(x)), atreal(x)))) for x in real) = auto
    return L.conjI(within_form, at_form)


@theorem(theory="realderivative")
def real_ivt_increasing(a: real, b: real, f: Fn[real, real], y: real):
    given(hab=a <= b, hc=real_continuous_on(f, real_closed_interval(a, b)), hay=f(a) <= y, hyb=y <= f(b))
    show(any(x in real_closed_interval(a, b) and f(x) == y for x in real))
    # c is the supremum of the points of [a, b] where f is at most y
    for x in real:
        iff: (x in {x for x in real if x in real_closed_interval(a, b) and f(x) <= y}) == (x in real_closed_interval(a, b) and f(x) <= y) = L.member_collect(P=lambda x: x in real_closed_interval(a, b) and f(x) <= y, x=x)
    exs: any(all((x in t) == (x in real_closed_interval(a, b) and f(x) <= y) for x in real) for t in real_sets) = by(witness={x for x in real if x in real_closed_interval(a, b) and f(x) <= y})
    s = choose(exs)
    mem: all((x in s) == (x in real_closed_interval(a, b) and f(x) <= y) for x in real) = auto
    a_in: a in real_closed_interval(a, b) = by(L.in_real_closed_interval, auto)
    sa0: a in real_closed_interval(a, b) and f(a) <= y = L.conjI(a_in, hay)
    sa: a in s = by(mem, sa0)
    if s == set():
        none: ~(a in s) = by(s == set(), L.member_empty)
        bad0: False = L.negE(none, sa)
    ne: ~(s == set()) = L.negI
    for x in real:
        if x in s:
            m1: x in real_closed_interval(a, b) and f(x) <= y = by(mem, x in s)
            m2: x in real_closed_interval(a, b) = L.conjD1(m1)
            m3: a <= x and x <= b = by(L.in_real_closed_interval, m2)
            m4: x <= b = L.conjD2(m3)
    bdd: any(all(implies(x in s, x <= c) for x in real) for c in real) = by(witness=b)
    rfl: sup(s) == sup(s) = L.eq_refl
    ex: any(z == sup(s) for z in real) = by(witness=sup(s))
    c = choose(ex)
    cdef: c == sup(s) = auto
    ub0: a <= sup(s) = L.element_le_sup(bdd, sa)
    ac: a <= c = by(cdef, ub0)
    lb0: sup(s) <= b = L.real_sup_le(ne, m4)
    cb: c <= b = by(cdef, lb0)
    c_in: c in real_closed_interval(a, b) = by(L.in_real_closed_interval, auto)
    cont: all(implies(x in real_closed_interval(a, b), all(implies(0 < e, any(0 < d and all(implies(x1 in real_closed_interval(a, b) and abs(x1 - x) < d, abs(f(x1) - f(x)) < e) for x1 in real) for d in real)) for e in real)) for x in real) = by(L.real_continuous_on_def, hc)
    contc: all(implies(0 < e, any(0 < d and all(implies(x1 in real_closed_interval(a, b) and abs(x1 - c) < d, abs(f(x1) - f(c)) < e) for x1 in real) for d in real)) for e in real) = cont
    if f(c) < y:
        p1: 0 < y - f(c) = by(linarith, f(c) < y)
        x1: any(0 < d and all(implies(x1 in real_closed_interval(a, b) and abs(x1 - c) < d, abs(f(x1) - f(c)) < y - f(c)) for x1 in real) for d in real) = contc
        d = choose(x1)
        dpos: 0 < d = auto
        dbd: all(implies(x1 in real_closed_interval(a, b) and abs(x1 - c) < d, abs(f(x1) - f(c)) < y - f(c)) for x1 in real) = auto
        if c == b:
            bad: f(c) == f(b) == f(b) = by(c == b, L.eq_refl)
            bad2: False = by(arith, bad, hyb, f(c) < y)
        cnb: ~(c == b) = L.negI
        clt: c < b = by(arith, cb, cnb)
        if c + d / 2 <= b:
            g1: c < c + d / 2 = by(linarith, dpos)
            g2: c + d / 2 < c + d = by(linarith, dpos)
            g3: abs(c + d / 2 - c) < d = by(arith, g1, g2)
            k1 = L.conjI(g1, L.conjI(c + d / 2 <= b, g3))
            k2: any(c < u and (u <= b and abs(u - c) < d) for u in real) = by(witness=c + d / 2)
        else:
            g4: b < c + d / 2 = by(linarith, ~(c + d / 2 <= b))
            g5: b < c + d = by(linarith, g4, dpos)
            k3: c < b and (b <= b and abs(b - c) < d) = by(arith, clt, g5)
            k4: any(c < u and (u <= b and abs(u - c) < d) for u in real) = by(witness=b)
        k5: any(c < u and (u <= b and abs(u - c) < d) for u in real) = auto
        u = choose(k5)
        cu: c < u = auto
        ub: u <= b = auto
        ud: abs(u - c) < d = auto
        au: a <= u = by(linarith, ac, cu)
        u_in: u in real_closed_interval(a, b) = by(L.in_real_closed_interval, auto)
        fu: abs(f(u) - f(c)) < y - f(c) = dbd
        fuy: f(u) <= y = by(arith, fu)
        us0 = L.conjI(u_in, fuy)
        us: u in s = by(mem, us0)
        us2: u <= sup(s) = L.element_le_sup(bdd, us)
        us3: u <= c = by(cdef, us2)
        no1: False = by(arith, us3, cu)
    nlt: ~(f(c) < y) = L.negI
    if y < f(c):
        p2: 0 < f(c) - y = by(linarith, y < f(c))
        x2: any(0 < d and all(implies(x1 in real_closed_interval(a, b) and abs(x1 - c) < d, abs(f(x1) - f(c)) < f(c) - y) for x1 in real) for d in real) = contc
        d = choose(x2)
        dpos2: 0 < d = auto
        dbd2: all(implies(x1 in real_closed_interval(a, b) and abs(x1 - c) < d, abs(f(x1) - f(c)) < f(c) - y) for x1 in real) = auto
        lo: c - d < c = by(linarith, dpos2)
        lo2: c - d < sup(s) = by(cdef, lo)
        ap: any(x in s and c - d < x for x in real) = L.sup_approach(ne, bdd, lo2)
        v = choose(ap)
        vs: v in s = auto
        vl: c - d < v = auto
        vm: v in real_closed_interval(a, b) and f(v) <= y = by(mem, vs)
        v_in: v in real_closed_interval(a, b) = L.conjD1(vm)
        fvy: f(v) <= y = L.conjD2(vm)
        vu0: v <= sup(s) = L.element_le_sup(bdd, vs)
        vu: v <= c = by(cdef, vu0)
        vd: abs(v - c) < d = by(arith, vl, vu, dpos2)
        fv: abs(f(v) - f(c)) < f(c) - y = dbd2
        no2: False = by(arith, fv, fvy)
    ngt: ~(y < f(c)) = L.negI
    fc: f(c) == y = by(arith, nlt, ngt)
    fin = L.conjI(c_in, fc)
    return by(witness=c)


@theorem(theory="realderivative")
def real_ivt_decreasing(a: real, b: real, f: Fn[real, real], y: real):
    given(hab=a <= b, hc=real_continuous_on(f, real_closed_interval(a, b)), hby=f(b) <= y, hya=y <= f(a))
    show(any(x in real_closed_interval(a, b) and f(x) == y for x in real))
    c1: real_continuous_on(lambda x: -1 * f(x), real_closed_interval(a, b)) = L.real_continuous_on_lmul(hc)
    l: -1 * f(a) <= -y = by(linarith, hya)
    u: -y <= -1 * f(b) = by(linarith, hby)
    ex: any(x in real_closed_interval(a, b) and -1 * f(x) == -y for x in real) = L.real_ivt_increasing(hab, c1, l, u)
    x = choose(ex)
    x_in: x in real_closed_interval(a, b) = auto
    e: -1 * f(x) == -y = auto
    fx: f(x) == y = by(linarith, e)
    fin = L.conjI(x_in, fx)
    return by(witness=x)


@theorem(theory="realderivative")
def real_continuous_injective_preimage(e: real, f: Fn[real, real], g: Fn[real, real], x: real):
    given(he=0 < e, hc=real_continuous_on(f, real_closed_interval(x - e, x + e)), hg=all(implies(u in real_closed_interval(x - e, x + e), g(f(u)) == u) for u in real))
    show(any(0 < d and all(implies(abs(z - f(x)) < d, any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real)) for z in real) for d in real))
    l1: x - e <= x = by(linarith, he)
    l2: x <= x + e = by(linarith, he)
    l3: x - e <= x + e = by(linarith, he)
    # f is continuous on the left and on the right half
    cw: all(implies(u in real_closed_interval(x - e, x + e), real_continuous(f, within(atreal(u), real_closed_interval(x - e, x + e)))) for u in real) = by(L.real_continuous_on_eq_continuous_within, hc)
    for u in real:
        if u in real_closed_interval(x - e, x):
            m1: x - e <= u and u <= x = by(L.in_real_closed_interval)
            m2: x - e <= u and u <= x + e = by(arith, m1, he)
            left_in: u in real_closed_interval(x - e, x + e) = by(L.in_real_closed_interval, m2)
    for u in real:
        if u in real_closed_interval(x, x + e):
            m3: x <= u and u <= x + e = by(L.in_real_closed_interval)
            m4: x - e <= u and u <= x + e = by(arith, m3, he)
            right_in: u in real_closed_interval(x - e, x + e) = by(L.in_real_closed_interval, m4)
    ls: real_closed_interval(x - e, x) <= real_closed_interval(x - e, x + e) = L.subsetI(left_in)
    rs: real_closed_interval(x, x + e) <= real_closed_interval(x - e, x + e) = L.subsetI(right_in)
    for u in real:
        if u in real_closed_interval(x - e, x):
            c1: u in real_closed_interval(x - e, x + e) = left_in
            c2: real_continuous(f, within(atreal(u), real_closed_interval(x - e, x + e))) = cw
            c3: real_continuous(f, within(atreal(u), real_closed_interval(x - e, x))) = L.real_continuous_withinreal_subset(c2, ls)
    lc: real_continuous_on(f, real_closed_interval(x - e, x)) = by(L.real_continuous_on_eq_continuous_within, c3)
    for u in real:
        if u in real_closed_interval(x, x + e):
            c4: u in real_closed_interval(x - e, x + e) = right_in
            c5: real_continuous(f, within(atreal(u), real_closed_interval(x - e, x + e))) = cw
            c6: real_continuous(f, within(atreal(u), real_closed_interval(x, x + e))) = L.real_continuous_withinreal_subset(c5, rs)
    rc: real_continuous_on(f, real_closed_interval(x, x + e)) = by(L.real_continuous_on_eq_continuous_within, c6)
    xb: x - e <= x and x <= x + e = L.conjI(l1, l2)
    x_in: x in real_closed_interval(x - e, x + e) = by(L.in_real_closed_interval, xb)
    rf: x - e <= x - e and x - e <= x + e = by(arith, he)
    a_in: x - e in real_closed_interval(x - e, x + e) = by(L.in_real_closed_interval, rf)
    rf2: x - e <= x + e and x + e <= x + e = by(arith, he)
    b_in: x + e in real_closed_interval(x - e, x + e) = by(L.in_real_closed_interval, rf2)
    ga: g(f(x - e)) == x - e = hg
    gb: g(f(x + e)) == x + e = hg
    gx: g(f(x)) == x = hg
    # f x differs from both end values
    if f(x - e) == f(x):
        d1: x - e == g(f(x - e)) == g(f(x)) == x = by(ga, f(x - e) == f(x), gx)
        d2: False = by(arith, d1, he)
    na: ~(f(x - e) == f(x)) = L.negI
    if f(x + e) == f(x):
        d3: x + e == g(f(x + e)) == g(f(x)) == x = by(gb, f(x + e) == f(x), gx)
        d4: False = by(arith, d3, he)
    nb: ~(f(x + e) == f(x)) = L.negI
    # an end value attained in the other half contradicts injectivity
    for u in real:
        if u in real_closed_interval(x - e, x) and f(u) == f(x + e):
            p1: u in real_closed_interval(x - e, x) = auto
            p2: f(u) == f(x + e) = auto
            p3: u in real_closed_interval(x - e, x + e) = left_in
            p4: g(f(u)) == u = hg
            p5: x - e <= u and u <= x = by(L.in_real_closed_interval, p1)
            p6: u == g(f(u)) == g(f(x + e)) == x + e = by(p4, p2, gb)
            hit_right: False = by(arith, p5, p6, he)
    for u in real:
        if u in real_closed_interval(x, x + e) and f(u) == f(x - e):
            p1: u in real_closed_interval(x, x + e) = auto
            p2: f(u) == f(x - e) = auto
            p3: u in real_closed_interval(x - e, x + e) = right_in
            p4: g(f(u)) == u = hg
            p5: x <= u and u <= x + e = by(L.in_real_closed_interval, p1)
            p6: u == g(f(u)) == g(f(x - e)) == x - e = by(p4, p2, ga)
            hit_left: False = by(arith, p5, p6, he)
    # so f x lies strictly between the end values
    if f(x - e) < f(x) and f(x + e) < f(x):
        b1: f(x - e) <= f(x) = by(arith, f(x - e) < f(x) and f(x + e) < f(x))
        b2: f(x + e) <= f(x) = by(arith, f(x - e) < f(x) and f(x + e) < f(x))
        if f(x - e) <= f(x + e):
            w1: any(u in real_closed_interval(x - e, x) and f(u) == f(x + e) for u in real) = L.real_ivt_increasing(l1, lc, f(x - e) <= f(x + e), b2)
            u = choose(w1)
            z1: False = hit_right
        else:
            b3: f(x + e) <= f(x - e) = by(linarith, ~(f(x - e) <= f(x + e)))
            w2: any(u in real_closed_interval(x, x + e) and f(u) == f(x - e) for u in real) = L.real_ivt_decreasing(l2, rc, b3, b1)
            u = choose(w2)
            z2: False = hit_left
    nmax: ~(f(x - e) < f(x) and f(x + e) < f(x)) = L.negI
    if f(x) < f(x - e) and f(x) < f(x + e):
        b4: f(x) <= f(x - e) = by(arith, f(x) < f(x - e) and f(x) < f(x + e))
        b5: f(x) <= f(x + e) = by(arith, f(x) < f(x - e) and f(x) < f(x + e))
        if f(x + e) <= f(x - e):
            w3: any(u in real_closed_interval(x - e, x) and f(u) == f(x + e) for u in real) = L.real_ivt_decreasing(l1, lc, b5, f(x + e) <= f(x - e))
            u = choose(w3)
            z3: False = hit_right
        else:
            b6: f(x - e) <= f(x + e) = by(linarith, ~(f(x + e) <= f(x - e)))
            w4: any(u in real_closed_interval(x, x + e) and f(u) == f(x - e) for u in real) = L.real_ivt_increasing(l2, rc, b4, b6)
            u = choose(w4)
            z4: False = hit_left
    nmin: ~(f(x) < f(x - e) and f(x) < f(x + e)) = L.negI
    if f(x - e) < f(x):
        up: f(x) < f(x + e) = by(arith, f(x - e) < f(x), nmax, nb)
        for z in real:
            if abs(z - f(x)) < min(f(x) - f(x - e), f(x + e) - f(x)):
                r1: f(x - e) <= z = by(arith, abs(z - f(x)) < min(f(x) - f(x - e), f(x + e) - f(x)))
                r2: z <= f(x + e) = by(arith, abs(z - f(x)) < min(f(x) - f(x - e), f(x + e) - f(x)))
                r3: any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real) = L.real_ivt_increasing(l3, hc, r1, r2)
        r4: 0 < min(f(x) - f(x - e), f(x + e) - f(x)) = by(arith, f(x - e) < f(x), up)
        r5 = L.conjI(r4, r3)
        r6: any(0 < d and all(implies(abs(z - f(x)) < d, any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real)) for z in real) for d in real) = by(witness=min(f(x) - f(x - e), f(x + e) - f(x)))
    else:
        dn: f(x) < f(x - e) = by(arith, ~(f(x - e) < f(x)), na)
        dn2: f(x + e) < f(x) = by(arith, dn, nmin, nb)
        for z in real:
            if abs(z - f(x)) < min(f(x - e) - f(x), f(x) - f(x + e)):
                s1: f(x + e) <= z = by(arith, abs(z - f(x)) < min(f(x - e) - f(x), f(x) - f(x + e)))
                s2: z <= f(x - e) = by(arith, abs(z - f(x)) < min(f(x - e) - f(x), f(x) - f(x + e)))
                s3: any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real) = L.real_ivt_decreasing(l3, hc, s1, s2)
        s4: 0 < min(f(x - e) - f(x), f(x) - f(x + e)) = by(arith, dn, dn2)
        s5 = L.conjI(s4, s3)
        s6: any(0 < d and all(implies(abs(z - f(x)) < d, any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real)) for z in real) for d in real) = by(witness=min(f(x - e) - f(x), f(x) - f(x + e)))


@theorem(theory="realderivative")
def has_real_derivative_inverse_strong(f: Fn[real, real], f1: real, g: Fn[real, real], s: Set[real], x: real):
    given(hs=real_open(s), hx=x in s, hc=real_continuous_on(f, s), hg=all(implies(x1 in s, g(f(x1)) == x1) for x1 in real),
          hf=has_real_derivative(f, f1, atreal(x)), h0=~(f1 == 0))
    show(has_real_derivative(g, real_inverse(f1), atreal(f(x))))
    opn: all(implies(x in s, any(0 < r and all(implies(abs(x1 - x) < r, x1 in s) for x1 in real) for r in real)) for x in real) = by(L.real_open_def, hs)
    ball: any(0 < r and all(implies(abs(x1 - x) < r, x1 in s) for x1 in real) for r in real) = opn
    r = choose(ball)
    rpos: 0 < r = auto
    rin: all(implies(abs(x1 - x) < r, x1 in s) for x1 in real) = auto
    cw: all(implies(u in s, real_continuous(f, within(atreal(u), s))) for u in real) = by(L.real_continuous_on_eq_continuous_within, hc)
    gx: g(f(x)) == x = hg
    # every value near f x is taken within e of x, and g returns the point where it is taken
    for e in real:
        if 0 < e and e < r:
            epos: 0 < e = auto
            for u in real:
                if u in real_closed_interval(x - e, x + e):
                    m1: x - e <= u and u <= x + e = by(L.in_real_closed_interval)
                    m2: abs(u - x) < r = by(arith, m1, 0 < e and e < r)
                    us: u in s = rin
            sub: real_closed_interval(x - e, x + e) <= s = L.subsetI(us)
            for u in real:
                if u in real_closed_interval(x - e, x + e):
                    v1: u in s = us
                    v2: real_continuous(f, within(atreal(u), s)) = cw
                    v3: real_continuous(f, within(atreal(u), real_closed_interval(x - e, x + e))) = L.real_continuous_withinreal_subset(v2, sub)
            ci: real_continuous_on(f, real_closed_interval(x - e, x + e)) = by(L.real_continuous_on_eq_continuous_within, v3)
            for u in real:
                if u in real_closed_interval(x - e, x + e):
                    v4: u in s = us
                    gu: g(f(u)) == u = hg
            pre: any(0 < d and all(implies(abs(z - f(x)) < d, any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real)) for z in real) for d in real) = L.real_continuous_injective_preimage(epos, ci, gu)
            d = choose(pre)
            dpos: 0 < d = auto
            dbd: all(implies(abs(z - f(x)) < d, any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real)) for z in real) = auto
            for z in real:
                if abs(z - f(x)) < d:
                    ez: any(u in real_closed_interval(x - e, x + e) and f(u) == z for u in real) = dbd
                    u = choose(ez)
                    u_in: u in real_closed_interval(x - e, x + e) = auto
                    fu: f(u) == z = auto
                    gfu: g(f(u)) == u = gu
                    gz: g(z) == g(f(u)) == u = by(fu, gfu)
                    fgz: f(g(z)) == f(u) == z = by(gz, fu)
                    ub: x - e <= u and u <= x + e = by(L.in_real_closed_interval, u_in)
                    gzb: abs(g(z) - x) <= e = by(arith, ub, gz)
                    res: abs(g(z) - x) <= e and f(g(z)) == z = L.conjI(gzb, fgz)
            fin = L.conjI(dpos, res)
            near: any(0 < d and all(implies(abs(z - f(x)) < d, abs(g(z) - x) <= e and f(g(z)) == z) for z in real) for d in real) = by(witness=d)
    # g is continuous at f x
    for c in real:
        if 0 < c:
            c2: 0 < c / 2 = by(linarith, 0 < c)
            r2: 0 < r / 2 = by(linarith, rpos)
            k1: 0 < min(c / 2, r / 2) = by(arith, c2, r2)
            c3: min(c / 2, r / 2) <= c / 2 = by(L.real_min_le, auto)
            r3: min(c / 2, r / 2) <= r / 2 = by(L.real_min_le, auto)
            k2: min(c / 2, r / 2) < r = by(linarith, r3, rpos)
            k3: min(c / 2, r / 2) < c = by(linarith, c3, 0 < c)
            k0: 0 < min(c / 2, r / 2) and min(c / 2, r / 2) < r = L.conjI(k1, k2)
            k4: any(0 < d and all(implies(abs(z - f(x)) < d, abs(g(z) - x) <= min(c / 2, r / 2) and f(g(z)) == z) for z in real) for d in real) = near
            d = choose(k4)
            kpos: 0 < d = auto
            kb: all(implies(abs(z - f(x)) < d, abs(g(z) - x) <= min(c / 2, r / 2) and f(g(z)) == z) for z in real) = auto
            for z in real:
                if abs(z - f(x)) < d:
                    k5: abs(g(z) - x) <= min(c / 2, r / 2) and f(g(z)) == z = kb
                    k6: abs(g(z) - x) <= min(c / 2, r / 2) = L.conjD1(k5)
                    k7: abs(g(z) - x) < c = by(linarith, k6, k3)
                    k8: abs(g(z) - g(f(x))) < c = by(gx, k7)
            k9 = L.conjI(kpos, k8)
            gcx: any(0 < d and all(implies(abs(z - f(x)) < d, abs(g(z) - g(f(x))) < c) for z in real) for d in real) = by(witness=d)
    gc: real_continuous(g, atreal(f(x))) = by(L.real_continuous_atreal1, gcx)
    # f (g z) = z on an open interval around f x
    h1: 0 < r / 2 = by(linarith, rpos)
    h2: r / 2 < r = by(linarith, rpos)
    h4: 0 < r / 2 and r / 2 < r = L.conjI(h1, h2)
    h3: any(0 < d and all(implies(abs(z - f(x)) < d, abs(g(z) - x) <= r / 2 and f(g(z)) == z) for z in real) for d in real) = near
    d = choose(h3)
    hpos: 0 < d = auto
    hb: all(implies(abs(z - f(x)) < d, abs(g(z) - x) <= r / 2 and f(g(z)) == z) for z in real) = auto
    for z in real:
        if z in real_open_interval(f(x) - d, f(x) + d):
            t1: f(x) - d < z and z < f(x) + d = by(L.in_real_open_interval)
            t2: abs(z - f(x)) < d = by(arith, t1)
            t3: abs(g(z) - x) <= r / 2 and f(g(z)) == z = hb
            t4: f(g(z)) == z = L.conjD2(t3)
    op: real_open(real_open_interval(f(x) - d, f(x) + d)) = L.real_open_real_interval
    t5: f(x) - d < f(x) and f(x) < f(x) + d = by(arith, hpos)
    t6: f(x) in real_open_interval(f(x) - d, f(x) + d) = by(L.in_real_open_interval, t5)
    hf1: has_real_derivative(f, f1, atreal(g(f(x)))) = by(gx, hf)
    return L.has_real_derivative_inverse_basic(hf1, h0, gc, op, t6, t4)


@theorem(theory="realderivative")
def has_real_derivative_inverse_strong_x(f: Fn[real, real], f1: real, g: Fn[real, real], s: Set[real], y: real):
    given(hs=real_open(s), hy=g(y) in s, hc=real_continuous_on(f, s), hg=all(implies(x in s, g(f(x)) == x) for x in real),
          hf=has_real_derivative(f, f1, atreal(g(y))), h0=~(f1 == 0), fy=f(g(y)) == y)
    show(has_real_derivative(g, real_inverse(f1), atreal(y)))
    d: has_real_derivative(g, real_inverse(f1), atreal(f(g(y)))) = L.has_real_derivative_inverse_strong(hs, hy, hc, hg, hf, h0)
    return by(fy, d)


@theorem(theory="realderivative")
def real_differentiable_on_sqrt_compose(f: Fn[real, real], s: Set[real]):
    given(hf=real_differentiable_on(f, s), h=all(implies(x in s, 0 < f(x)) for x in real))
    show(real_differentiable_on(lambda x: sqrt(f(x)), s))
    for y in real:
        if y in image(f, s):
            ex: any(y == f(x) and x in s for x in real) = L.in_image
            x = choose(ex)
            xs: x in s = auto
            e: y == f(x) = auto
            fx: 0 < f(x) = h
            pos: 0 < y = by(linarith, e, fx)
            d0: has_real_derivative(sqrt, real_inverse(2 * sqrt(y)), atreal(y)) = L.has_real_derivative_sqrt
            d1: has_real_derivative(sqrt, real_inverse(2 * sqrt(y)), within(atreal(y), image(f, s))) = L.has_real_derivative_atreal_within
            d: any(has_real_derivative(sqrt, f1, within(atreal(y), image(f, s))) for f1 in real) = by(witness=real_inverse(2 * sqrt(y)))
    g: real_differentiable_on(sqrt, image(f, s)) = L.real_differentiable_on_def
    return L.real_differentiable_on_compose


# The derivative and continuity rules that the integral checker applies.

NEW += [
    ("has_real_derivative_differentiable", {
        "name": "real_derivative_compose_atreal", "ty": "thm",
        "vars": {"f": "real ⇒ real", "g": "real ⇒ real", "g1": "real", "x": "real"},
        "prop": "real_differentiable f (atreal x) ⟶ has_real_derivative g g1 (atreal (f x)) ⟶ real_derivative (λx1. g (f x1)) x = g1 * real_derivative f x"}),
    ("real_derivative_compose_atreal", {
        "name": "real_differentiable_compose_has_derivative", "ty": "thm",
        "vars": {"f": "real ⇒ real", "g": "real ⇒ real", "g1": "real", "x": "real"},
        "prop": "real_differentiable f (atreal x) ⟶ has_real_derivative g g1 (atreal (f x)) ⟶ real_differentiable (λx1. g (f x1)) (atreal x)"}),
]


@theorem(theory="realderivative")
def real_derivative_compose_atreal(f: Fn[real, real], g: Fn[real, real], g1: real, x: real):
    given(hf=real_differentiable(f, atreal(x)), hg=has_real_derivative(g, g1, atreal(f(x))))
    show(real_derivative(lambda x1: g(f(x1)), x) == g1 * real_derivative(f, x))
    d: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    c: has_real_derivative(lambda x1: g(f(x1)), g1 * real_derivative(f, x), atreal(x)) = L.real_diff_chain_atreal(d, hg)
    return L.has_real_derivative_derivative(c)


@theorem(theory="realderivative")
def real_differentiable_compose_has_derivative(f: Fn[real, real], g: Fn[real, real], g1: real, x: real):
    given(hf=real_differentiable(f, atreal(x)), hg=has_real_derivative(g, g1, atreal(f(x))))
    show(real_differentiable(lambda x1: g(f(x1)), atreal(x)))
    d: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    c: has_real_derivative(lambda x1: g(f(x1)), g1 * real_derivative(f, x), atreal(x)) = L.real_diff_chain_atreal(d, hg)
    e: any(has_real_derivative(lambda x1: g(f(x1)), h, atreal(x)) for h in real) = by(witness=g1 * real_derivative(f, x))
    return by(L.real_differentiable_def, e)


@theorem(theory="realderivative")
def real_derivative_neg(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_derivative(lambda x1: -f(x1), x) == -real_derivative(f, x))
    d: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    n: has_real_derivative(lambda x1: -f(x1), -real_derivative(f, x), atreal(x)) = L.has_real_derivative_neg(d)
    return L.has_real_derivative_derivative(n)


@theorem(theory="realderivative")
def real_derivative_uminus(x: real):
    show(real_derivative(uminus, x) == -1)
    i: has_real_derivative(lambda x1: x1, 1, atreal(x)) = L.has_real_derivative_id
    n: has_real_derivative(lambda x1: -x1, -1, atreal(x)) = L.has_real_derivative_neg(i)
    for t in real:
        r: -t == uminus(t) = L.eq_refl
    eq: Fn[real, real](lambda t: -t) == uminus = L.extension
    u: has_real_derivative(uminus, -1, atreal(x)) = by(eq, n)
    return L.has_real_derivative_derivative(u)


@theorem(theory="realderivative")
def real_derivative_sub(f: Fn[real, real], g: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), hg=real_differentiable(g, atreal(x)))
    show(real_derivative(lambda x1: f(x1) - g(x1), x) == real_derivative(f, x) - real_derivative(g, x))
    df: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    dg: has_real_derivative(g, real_derivative(g, x), atreal(x)) = by(L.has_real_derivative_differentiable, hg)
    d: has_real_derivative(lambda x1: f(x1) - g(x1), real_derivative(f, x) - real_derivative(g, x), atreal(x)) = L.has_real_derivative_sub(df, dg)
    return L.has_real_derivative_derivative(d)


@theorem(theory="realderivative")
def real_derivative_mul(f: Fn[real, real], g: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), hg=real_differentiable(g, atreal(x)))
    show(real_derivative(lambda x1: f(x1) * g(x1), x) == f(x) * real_derivative(g, x) + real_derivative(f, x) * g(x))
    df: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    dg: has_real_derivative(g, real_derivative(g, x), atreal(x)) = by(L.has_real_derivative_differentiable, hg)
    d: has_real_derivative(lambda x1: f(x1) * g(x1), f(x) * real_derivative(g, x) + real_derivative(f, x) * g(x), atreal(x)) = L.has_real_derivative_mul_atreal(df, dg)
    return L.has_real_derivative_derivative(d)


@theorem(theory="realderivative")
def real_derivative_pow(f: Fn[real, real], n: nat, x: real):
    given(hf=real_differentiable(f, atreal(x)))
    show(real_derivative(lambda x1: power(f(x1), n), x) == real(n) * power(f(x), n - 1) * real_derivative(f, x))
    df: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    d: has_real_derivative(lambda x1: power(f(x1), n), real(n) * power(f(x), n - 1) * real_derivative(f, x), atreal(x)) = L.has_real_derivative_pow_atreal(df)
    return L.has_real_derivative_derivative(d)


@theorem(theory="realderivative")
def real_derivative_div_atreal(f: Fn[real, real], g: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), hg=real_differentiable(g, atreal(x)), h0=~(g(x) == 0))
    show(real_derivative(lambda x1: f(x1) / g(x1), x) == (real_derivative(f, x) * g(x) - f(x) * real_derivative(g, x)) / power(g(x), 2))
    df: has_real_derivative(f, real_derivative(f, x), atreal(x)) = by(L.has_real_derivative_differentiable, hf)
    dg: has_real_derivative(g, real_derivative(g, x), atreal(x)) = by(L.has_real_derivative_differentiable, hg)
    d: has_real_derivative(lambda x1: f(x1) / g(x1), (real_derivative(f, x) * g(x) - f(x) * real_derivative(g, x)) / power(g(x), 2), atreal(x)) = L.has_real_derivative_div_atreal(df, dg, h0)
    return L.has_real_derivative_derivative(d)


@theorem(theory="realderivative")
def real_differentiable_uminus(net: "real net"):
    show(real_differentiable(uminus, net))
    i: has_real_derivative(lambda x: x, 1, net) = L.has_real_derivative_id
    n: has_real_derivative(lambda x: -x, -1, net) = L.has_real_derivative_neg(i)
    for t in real:
        r: -t == uminus(t) = L.eq_refl
    eq: Fn[real, real](lambda t: -t) == uminus = L.extension
    u: has_real_derivative(uminus, -1, net) = by(eq, n)
    e: any(has_real_derivative(uminus, h, net) for h in real) = by(witness=-1)
    return by(L.real_differentiable_def, e)


@theorem(theory="realderivative")
def real_differentiable_at_sqrt_compose(f: Fn[real, real], x: real):
    given(h0=0 < f(x), hf=real_differentiable(f, atreal(x)))
    show(real_differentiable(lambda x1: sqrt(f(x1)), atreal(x)))
    d: has_real_derivative(sqrt, real_inverse(2 * sqrt(f(x))), atreal(f(x))) = L.has_real_derivative_sqrt
    return L.real_differentiable_compose_has_derivative(hf, d)


@theorem(theory="realderivative")
def real_derivative_sqrt(x: real):
    given(h0=0 < x)
    show(real_derivative(sqrt, x) == 1 / (2 * sqrt(x)))
    d: has_real_derivative(sqrt, real_inverse(2 * sqrt(x)), atreal(x)) = L.has_real_derivative_sqrt
    e: real_derivative(sqrt, x) == real_inverse(2 * sqrt(x)) = L.has_real_derivative_derivative(d)
    q: real_inverse(2 * sqrt(x)) == 1 * real_inverse(2 * sqrt(x)) == 1 / (2 * sqrt(x)) = by(L.real_mul_lid, L.real_divide_def)
    return by(e, q)


@theorem(theory="realderivative")
def real_derivative_sqrt_compose(f: Fn[real, real], x: real):
    given(hf=real_differentiable(f, atreal(x)), h0=0 < f(x))
    show(real_derivative(lambda x1: sqrt(f(x1)), x) == real_derivative(f, x) / (2 * sqrt(f(x))))
    d: has_real_derivative(sqrt, real_inverse(2 * sqrt(f(x))), atreal(f(x))) = L.has_real_derivative_sqrt
    e: real_derivative(lambda x1: sqrt(f(x1)), x) == real_inverse(2 * sqrt(f(x))) * real_derivative(f, x) = L.real_derivative_compose_atreal(hf, d)
    q: (real_inverse(2 * sqrt(f(x))) * real_derivative(f, x) == real_derivative(f, x) * real_inverse(2 * sqrt(f(x)))
        == real_derivative(f, x) / (2 * sqrt(f(x)))) = by(ring, L.real_divide_def)
    return by(e, q)


@theorem(theory="realderivative")
def real_continuous_on_sqrt(s: Set[real]):
    given(h=all(implies(x in s, 0 <= x) for x in real))
    show(real_continuous_on(sqrt, s))
    for x in real:
        if x in s:
            x0: 0 <= x = h
            for e in real:
                if 0 < e:
                    he: 0 < e
                    for y in real:
                        if (y in s) & (abs(y - x) < e * e):
                            ys: y in s = auto
                            near: abs(y - x) < e * e = auto
                            y0: 0 <= y = h
                            u0: 0 <= sqrt(y) = L.sqrt_pos_le
                            v0: 0 <= sqrt(x) = L.sqrt_pos_le
                            u2: power(sqrt(y), 2) == y = L.sqrt_pow_2
                            v2: power(sqrt(x), 2) == x = L.sqrt_pow_2
                            if sqrt(y) - sqrt(x) < e:
                                a1: sqrt(y) - sqrt(x) < e
                                if sqrt(x) - sqrt(y) < e:
                                    a2: sqrt(x) - sqrt(y) < e
                                    res: abs(sqrt(y) - sqrt(x)) < e = by(arith, a1, a2)
                                else:
                                    a3: ~(sqrt(x) - sqrt(y) < e)
                                    big: e <= sqrt(x) - sqrt(y) = by(linarith, a3)
                                    se: e <= sqrt(x) + sqrt(y) = by(linarith, big, u0, v0)
                                    e0: 0 <= e = by(linarith, he)
                                    pm: e * e <= (sqrt(x) - sqrt(y)) * (sqrt(x) + sqrt(y)) = by(L.real_le_mul2, e0, big, e0, se)
                                    fac: (sqrt(x) - sqrt(y)) * (sqrt(x) + sqrt(y)) == power(sqrt(x), 2) - power(sqrt(y), 2) = ring
                                    m: e * e <= power(sqrt(x), 2) - power(sqrt(y), 2) = by(fac, pm)
                                    res: abs(sqrt(y) - sqrt(x)) < e = by(arith, m, u2, v2, near)
                            else:
                                a4: ~(sqrt(y) - sqrt(x) < e)
                                big: e <= sqrt(y) - sqrt(x) = by(linarith, a4)
                                se: e <= sqrt(y) + sqrt(x) = by(linarith, big, v0, u0)
                                e0: 0 <= e = by(linarith, he)
                                pm: e * e <= (sqrt(y) - sqrt(x)) * (sqrt(y) + sqrt(x)) = by(L.real_le_mul2, e0, big, e0, se)
                                fac: (sqrt(y) - sqrt(x)) * (sqrt(y) + sqrt(x)) == power(sqrt(y), 2) - power(sqrt(x), 2) = ring
                                m: e * e <= power(sqrt(y), 2) - power(sqrt(x), 2) = by(fac, pm)
                                res: abs(sqrt(y) - sqrt(x)) < e = by(arith, m, u2, v2, near)
                    dpos: 0 < e * e = by(nlinarith, he)
                    dall: all(implies((y in s) & (abs(y - x) < e * e), abs(sqrt(y) - sqrt(x)) < e) for y in real)
                    both: 0 < e * e and all(implies((y in s) & (abs(y - x) < e * e), abs(sqrt(y) - sqrt(x)) < e) for y in real) = by(L.conjI, dpos, dall)
                    g: any(0 < d and all(implies((y in s) & (abs(y - x) < d), abs(sqrt(y) - sqrt(x)) < e) for y in real) for d in real) = by(witness=e * e)
    return L.real_continuous_on_def


@theorem(theory="realderivative")
def real_continuous_on_sqrt_compose(f: Fn[real, real], s: Set[real]):
    given(h=all(implies(x in s, 0 <= f(x)) for x in real), hf=real_continuous_on(f, s))
    show(real_continuous_on(lambda x: sqrt(f(x)), s))
    for y in real:
        if y in image(f, s):
            ex: any(y == f(x) and x in s for x in real) = L.in_image
            x = choose(ex)
            xs: x in s = auto
            e: y == f(x) = auto
            fx: 0 <= f(x) = h
            pos: 0 <= y = by(linarith, e, fx)
    g: real_continuous_on(sqrt, image(f, s)) = L.real_continuous_on_sqrt
    return L.real_continuous_on_compose(hf, g)


# ---------------------------------------------------------------------------
# Differentiability on a set, Caratheodory's form, intervals
# ---------------------------------------------------------------------------

@theorem(theory="realderivative")
def real_differentiable_on_real_open(f: Fn[real, real], s: Set[real]):
    given(hs=real_open(s))
    show(real_differentiable_on(f, s) == all(implies(x in s, any(has_real_derivative(f, f1, atreal(x)) for f1 in real)) for x in real))
    for x in real:
        if x in s:
            for y in real:
                e: has_real_derivative(f, y, within(atreal(x), s)) == has_real_derivative(f, y, atreal(x)) = L.has_real_derivative_within_real_open(hs)
    if real_differentiable_on(f, s):
        d: all(implies(x in s, any(has_real_derivative(f, f1, within(atreal(x), s)) for f1 in real)) for x in real) = by(L.real_differentiable_on_def)
        for x in real:
            if x in s:
                ex: any(has_real_derivative(f, f1, within(atreal(x), s)) for f1 in real) = d
                y = choose(ex)
                yw: has_real_derivative(f, y, within(atreal(x), s)) = auto
                ya: has_real_derivative(f, y, atreal(x)) = by(L.has_real_derivative_within_real_open, hs, yw)
                r: any(has_real_derivative(f, f1, atreal(x)) for f1 in real) = by(witness=y)
    if all(implies(x in s, any(has_real_derivative(f, f1, atreal(x)) for f1 in real)) for x in real):
        h: all(implies(x in s, any(has_real_derivative(f, f1, atreal(x)) for f1 in real)) for x in real)
        for x in real:
            if x in s:
                ex2: any(has_real_derivative(f, f1, atreal(x)) for f1 in real) = h
                z = choose(ex2)
                za: has_real_derivative(f, z, atreal(x)) = auto
                zw: has_real_derivative(f, z, within(atreal(x), s)) = L.has_real_derivative_atreal_within(za)
                r2: any(has_real_derivative(f, f1, within(atreal(x), s)) for f1 in real) = by(witness=z)
        back: real_differentiable_on(f, s) = by(L.real_differentiable_on_def)
    return L.iffI


@theorem(theory="realderivative")
def real_differentiable_on_imp_differentiable_within(f: Fn[real, real], s: Set[real], x: real):
    given(h=real_differentiable_on(f, s), hx=x in s)
    show(real_differentiable(f, within(atreal(x), s)))
    d: all(implies(y in s, real_differentiable(f, within(atreal(y), s))) for y in real) = by(L.real_differentiable_on_differentiable, h)
    return d


@theorem(theory="realderivative")
def real_differentiable_on_imp_differentiable_atreal(f: Fn[real, real], s: Set[real], x: real):
    given(h=real_differentiable_on(f, s), hs=real_open(s), hx=x in s)
    show(real_differentiable(f, atreal(x)))
    d: all(implies(y in s, any(has_real_derivative(f, f1, atreal(y)) for f1 in real)) for y in real) = by(L.real_differentiable_on_real_open, hs, h)
    ex: any(has_real_derivative(f, f1, atreal(x)) for f1 in real) = d
    return by(L.real_differentiable_def, ex)


@theorem(theory="realderivative")
def has_real_derivative_caratheodory_withinreal(f: Fn[real, real], f1: real, s: Set[real], a: real):
    show(has_real_derivative(f, f1, within(atreal(a), s)) == any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, within(atreal(a), s)) and g(a) == f1) for g in type(f)))
    one: 0 < real(1) = linarith
    if has_real_derivative(f, f1, within(atreal(a), s)):
        lim: tendsto_real(lambda x: (f(x) - f(a)) / (x - a), f1, within(atreal(a), s)) = by(L.has_real_derivative_withinreal)
        ex: any(all(f(b) - f(a) == q(b) * (b - a) for b in real) and (q(a) == f1 and all(implies(~(b == a), q(b) == (f(b) - f(a)) / (b - a)) for b in real)) for q in type(f)) = L.real_slope_function
        q = choose(ex)
        q1: all(f(b) - f(a) == q(b) * (b - a) for b in real) = auto
        q2: q(a) == f1 = auto
        q3: all(implies(~(b == a), q(b) == (f(b) - f(a)) / (b - a)) for b in real) = auto
        for x in real:
            if x in s:
                if 0 < abs(x - a):
                    if abs(x - a) < 1:
                        ne: ~(x == a) = by(arith, 0 < abs(x - a))
                        e1: q(x) == (f(x) - f(a)) / (x - a) = q3
                        e2: (f(x) - f(a)) / (x - a) == q(x) = e1
        near: 0 < real(1) and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < 1, (f(x) - f(a)) / (x - a) == q(x)))) for x in real) = auto
        w: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, (f(x) - f(a)) / (x - a) == q(x)))) for x in real) for d in real) = by(witness=1)
        ev: eventually(lambda x: (f(x) - f(a)) / (x - a) == q(x), within(atreal(a), s)) = L.eventually_withinreal
        ql: tendsto_real(q, f1, within(atreal(a), s)) = L.reallim_transform_eventually(ev, lim)
        ql2: tendsto_real(q, q(a), within(atreal(a), s)) = by(q2, ql)
        qc: real_continuous(q, within(atreal(a), s)) = by(L.real_continuous_withinreal, ql2)
        al = L.conjI(q1, L.conjI(qc, q2))
        right: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, within(atreal(a), s)) and g(a) == f1) for g in type(f)) = by(witness=q)
    if any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, within(atreal(a), s)) and g(a) == f1) for g in type(f)):
        hyp: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, within(atreal(a), s)) and g(a) == f1) for g in type(f))
        g = choose(hyp)
        g1: all(f(b) - f(a) == g(b) * (b - a) for b in real) = auto
        gc: real_continuous(g, within(atreal(a), s)) = auto
        ga: g(a) == f1 = auto
        gl: tendsto_real(g, g(a), within(atreal(a), s)) = by(L.real_continuous_withinreal, gc)
        gl1: tendsto_real(g, f1, within(atreal(a), s)) = by(ga, gl)
        for x in real:
            if x in s:
                if 0 < abs(x - a):
                    if abs(x - a) < 1:
                        nz: ~(x - a == 0) = by(arith, 0 < abs(x - a))
                        i: real_inverse(x - a) * (x - a) == 1 = L.real_mul_linv(nz)
                        sl: f(x) - f(a) == g(x) * (x - a) = g1
                        r: (f(x) - f(a)) / (x - a) == g(x) * (x - a) * real_inverse(x - a) == g(x) * (real_inverse(x - a) * (x - a)) == g(x) * 1 == g(x) = by((sl, L.real_divide_def), ring, i, L.real_mul_rid)
                        r1: g(x) == (f(x) - f(a)) / (x - a) = r
        near2: 0 < real(1) and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < 1, g(x) == (f(x) - f(a)) / (x - a)))) for x in real) = auto
        w2: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, g(x) == (f(x) - f(a)) / (x - a)))) for x in real) for d in real) = by(witness=1)
        ev2: eventually(lambda x: g(x) == (f(x) - f(a)) / (x - a), within(atreal(a), s)) = L.eventually_withinreal
        l2: tendsto_real(lambda x: (f(x) - f(a)) / (x - a), f1, within(atreal(a), s)) = L.reallim_transform_eventually(ev2, gl1)
        left: has_real_derivative(f, f1, within(atreal(a), s)) = by(L.has_real_derivative_withinreal, l2)
    return L.iffI


@theorem(theory="realderivative")
def real_differentiable_caratheodory_atreal(f: Fn[real, real], a: real):
    show(real_differentiable(f, atreal(a)) == any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, atreal(a)) for g in type(f)))
    if real_differentiable(f, atreal(a)):
        ex: any(has_real_derivative(f, f1, atreal(a)) for f1 in real) = by(L.real_differentiable_def)
        y = choose(ex)
        yd: has_real_derivative(f, y, atreal(a)) = auto
        c: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, atreal(a)) and g(a) == y) for g in type(f)) = by(L.has_real_derivative_caratheodory_atreal, yd)
        g = choose(c)
        g1: all(f(b) - f(a) == g(b) * (b - a) for b in real) = auto
        g2: real_continuous(g, atreal(a)) = auto
        al = L.conjI(g1, g2)
        right: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, atreal(a)) for g in type(f)) = by(witness=g)
    if any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, atreal(a)) for g in type(f)):
        hyp: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, atreal(a)) for g in type(f))
        h = choose(hyp)
        h1: all(f(b) - f(a) == h(b) * (b - a) for b in real) = auto
        h2: real_continuous(h, atreal(a)) = auto
        ha: h(a) == h(a) = auto
        al2 = L.conjI(h1, L.conjI(h2, ha))
        w: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, atreal(a)) and g(a) == h(a)) for g in type(f)) = by(witness=h)
        d: has_real_derivative(f, h(a), atreal(a)) = by(L.has_real_derivative_caratheodory_atreal, w)
        e: any(has_real_derivative(f, f1, atreal(a)) for f1 in real) = by(witness=h(a))
        left: real_differentiable(f, atreal(a)) = by(L.real_differentiable_def, e)
    return L.iffI


@theorem(theory="realderivative")
def real_differentiable_caratheodory_withinreal(f: Fn[real, real], s: Set[real], a: real):
    show(real_differentiable(f, within(atreal(a), s)) == any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, within(atreal(a), s)) for g in type(f)))
    if real_differentiable(f, within(atreal(a), s)):
        ex: any(has_real_derivative(f, f1, within(atreal(a), s)) for f1 in real) = by(L.real_differentiable_def)
        y = choose(ex)
        yd: has_real_derivative(f, y, within(atreal(a), s)) = auto
        c: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, within(atreal(a), s)) and g(a) == y) for g in type(f)) = by(L.has_real_derivative_caratheodory_withinreal, yd)
        g = choose(c)
        g1: all(f(b) - f(a) == g(b) * (b - a) for b in real) = auto
        g2: real_continuous(g, within(atreal(a), s)) = auto
        al = L.conjI(g1, g2)
        right: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, within(atreal(a), s)) for g in type(f)) = by(witness=g)
    if any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, within(atreal(a), s)) for g in type(f)):
        hyp: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and real_continuous(g, within(atreal(a), s)) for g in type(f))
        h = choose(hyp)
        h1: all(f(b) - f(a) == h(b) * (b - a) for b in real) = auto
        h2: real_continuous(h, within(atreal(a), s)) = auto
        ha: h(a) == h(a) = auto
        al2 = L.conjI(h1, L.conjI(h2, ha))
        w: any(all(f(b) - f(a) == g(b) * (b - a) for b in real) and (real_continuous(g, within(atreal(a), s)) and g(a) == h(a)) for g in type(f)) = by(witness=h)
        d: has_real_derivative(f, h(a), within(atreal(a), s)) = by(L.has_real_derivative_caratheodory_withinreal, w)
        e: any(has_real_derivative(f, f1, within(atreal(a), s)) for f1 in real) = by(witness=h(a))
        left: real_differentiable(f, within(atreal(a), s)) = by(L.real_differentiable_def, e)
    return L.iffI


@theorem(theory="realderivative")
def is_realinterval_clauses_1(a: real):
    show(is_realinterval({x for x in real if a < x}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if a < x}:
                    if q in {x for x in real if a < x}:
                        if p <= r:
                            if r <= q:
                                i1: (p in {x for x in real if a < x}) == (a < p) = L.member_collect
                                m1: a < p = by(auto, i1)
                                m: a < r = by(linarith, m1, p <= r)
                                i3: (r in {x for x in real if a < x}) == (a < r) = L.member_collect
                                z: r in {x for x in real if a < x} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_realinterval_clauses_2(a: real):
    show(is_realinterval({x for x in real if a <= x}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if a <= x}:
                    if q in {x for x in real if a <= x}:
                        if p <= r:
                            if r <= q:
                                i1: (p in {x for x in real if a <= x}) == (a <= p) = L.member_collect
                                m1: a <= p = by(auto, i1)
                                m: a <= r = by(linarith, m1, p <= r)
                                i3: (r in {x for x in real if a <= x}) == (a <= r) = L.member_collect
                                z: r in {x for x in real if a <= x} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_realinterval_clauses_3(a: real):
    show(is_realinterval({x for x in real if x < a}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if x < a}:
                    if q in {x for x in real if x < a}:
                        if p <= r:
                            if r <= q:
                                i2: (q in {x for x in real if x < a}) == (q < a) = L.member_collect
                                m2: q < a = by(auto, i2)
                                m: r < a = by(linarith, m2, r <= q)
                                i3: (r in {x for x in real if x < a}) == (r < a) = L.member_collect
                                z: r in {x for x in real if x < a} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_realinterval_clauses_4(a: real):
    show(is_realinterval({x for x in real if x <= a}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if x <= a}:
                    if q in {x for x in real if x <= a}:
                        if p <= r:
                            if r <= q:
                                i2: (q in {x for x in real if x <= a}) == (q <= a) = L.member_collect
                                m2: q <= a = by(auto, i2)
                                m: r <= a = by(linarith, m2, r <= q)
                                i3: (r in {x for x in real if x <= a}) == (r <= a) = L.member_collect
                                z: r in {x for x in real if x <= a} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_realinterval_clauses_5(a: real, b: real):
    show(is_realinterval({x for x in real if a < x and x < b}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if a < x and x < b}:
                    if q in {x for x in real if a < x and x < b}:
                        if p <= r:
                            if r <= q:
                                i1: (p in {x for x in real if a < x and x < b}) == (a < p and p < b) = L.member_collect
                                i2: (q in {x for x in real if a < x and x < b}) == (a < q and q < b) = L.member_collect
                                m1: a < p and p < b = by(auto, i1)
                                m2: a < q and q < b = by(auto, i2)
                                c1: a < p = L.conjD1(m1)
                                c2: q < b = L.conjD2(m2)
                                l1: a < r = by(linarith, c1, p <= r)
                                l2: r < b = by(linarith, c2, r <= q)
                                m: a < r and r < b = L.conjI(l1, l2)
                                i3: (r in {x for x in real if a < x and x < b}) == (a < r and r < b) = L.member_collect
                                z: r in {x for x in real if a < x and x < b} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_realinterval_clauses_6(a: real, b: real):
    show(is_realinterval({x for x in real if a < x and x <= b}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if a < x and x <= b}:
                    if q in {x for x in real if a < x and x <= b}:
                        if p <= r:
                            if r <= q:
                                i1: (p in {x for x in real if a < x and x <= b}) == (a < p and p <= b) = L.member_collect
                                i2: (q in {x for x in real if a < x and x <= b}) == (a < q and q <= b) = L.member_collect
                                m1: a < p and p <= b = by(auto, i1)
                                m2: a < q and q <= b = by(auto, i2)
                                c1: a < p = L.conjD1(m1)
                                c2: q <= b = L.conjD2(m2)
                                l1: a < r = by(linarith, c1, p <= r)
                                l2: r <= b = by(linarith, c2, r <= q)
                                m: a < r and r <= b = L.conjI(l1, l2)
                                i3: (r in {x for x in real if a < x and x <= b}) == (a < r and r <= b) = L.member_collect
                                z: r in {x for x in real if a < x and x <= b} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_realinterval_clauses_7(a: real, b: real):
    show(is_realinterval({x for x in real if a <= x and x < b}))
    for p in real:
        for q in real:
            for r in real:
                if p in {x for x in real if a <= x and x < b}:
                    if q in {x for x in real if a <= x and x < b}:
                        if p <= r:
                            if r <= q:
                                i1: (p in {x for x in real if a <= x and x < b}) == (a <= p and p < b) = L.member_collect
                                i2: (q in {x for x in real if a <= x and x < b}) == (a <= q and q < b) = L.member_collect
                                m1: a <= p and p < b = by(auto, i1)
                                m2: a <= q and q < b = by(auto, i2)
                                c1: a <= p = L.conjD1(m1)
                                c2: q < b = L.conjD2(m2)
                                l1: a <= r = by(linarith, c1, p <= r)
                                l2: r < b = by(linarith, c2, r <= q)
                                m: a <= r and r < b = L.conjI(l1, l2)
                                i3: (r in {x for x in real if a <= x and x < b}) == (a <= r and r < b) = L.member_collect
                                z: r in {x for x in real if a <= x and x < b} = by(auto, i3, m)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def is_real_interval_cases(s: Set[real]):
    show(is_realinterval(s) == (s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real)))
    if is_realinterval(s):
        hi: is_realinterval(s)
        dd: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def, hi)
        if s == Set[real]():
            e0: s == Set[real]()
            r0: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, e0)
        else:
            ne: ~(s == Set[real]())
            if ~any(y in s for y in real):
                none: ~any(y in s for y in real)
                for y in real:
                    if y in s:
                        e9: any(t in s for t in real) = by(witness=y)
                        bad9: False = by(auto, e9, none)
                    ny: ~(y in s)
                    em: (y in Set[real]()) == False = L.member_empty_simp
                    w9: (y in s) == (y in Set[real]()) = by(auto, ny, em)
                se: s == Set[real]() = L.member_ext
                bad10: False = by(auto, se, ne)
            ex: any(y in s for y in real) = auto
            w0 = choose(ex)
            w0s: w0 in s = auto
            if any(all(implies(y in s, c <= y) for y in real) for c in real):
                if any(all(implies(y in s, y <= c) for y in real) for c in real):
                    lb0: any(all(implies(y in s, c <= y) for y in real) for c in real) = auto
                    c0 = choose(lb0)
                    c0l: all(implies(y in s, c0 <= y) for y in real) = auto
                    for z in real:
                        if z in s:
                            c0z: c0 <= z = c0l
                            lb: inf(s) <= z = L.real_inf_le
                        if inf(s) < z:
                            if ~any(y in s and y < z for y in real):
                                nn: ~any(y in s and y < z for y in real)
                                for y in real:
                                    if y in s:
                                        if y < z:
                                            e: any(t in s and t < z for t in real) = by(witness=y)
                                            bad: False = by(auto, e, nn)
                                        zy: z <= y = by(arith, ~(y < z))
                                gl: z <= inf(s) = L.real_le_inf(ne)
                                bad3: False = by(arith, gl, inf(s) < z)
                            belowz: any(y in s and y < z for y in real) = auto
                    linf: all(implies(y in s, inf(s) <= y) for y in real) = auto
                    linf2: all(implies(inf(s) < z, any(y in s and y < z for y in real)) for z in real) = auto
                    ub0: any(all(implies(y in s, y <= c) for y in real) for c in real) = auto
                    c1 = choose(ub0)
                    c1l: all(implies(y in s, y <= c1) for y in real) = auto
                    for z in real:
                        if z in s:
                            c1z: z <= c1 = c1l
                            ub: z <= sup(s) = L.real_le_sup
                        if z < sup(s):
                            if ~any(y in s and z < y for y in real):
                                nn2: ~any(y in s and z < y for y in real)
                                for y in real:
                                    if y in s:
                                        if z < y:
                                            e3: any(t in s and z < t for t in real) = by(witness=y)
                                            bad5: False = by(auto, e3, nn2)
                                        yz: y <= z = by(arith, ~(z < y))
                                gu: sup(s) <= z = L.real_sup_le(ne)
                                bad6: False = by(arith, gu, z < sup(s))
                            abovez: any(y in s and z < y for y in real) = auto
                    usup: all(implies(y in s, y <= sup(s)) for y in real) = auto
                    usup2: all(implies(z < sup(s), any(y in s and z < y for y in real)) for z in real) = auto
                    if inf(s) in s:
                        lin: inf(s) in s
                        if sup(s) in s:
                            sin: sup(s) in s
                            for z in real:
                                m: (z in {x for x in real if inf(s) <= x and x <= sup(s)}) == (inf(s) <= z and z <= sup(s)) = L.member_collect
                                if z in s:
                                    hz: z in s
                                    l1: inf(s) <= z = lb
                                    u1: z <= sup(s) = ub
                                    c: inf(s) <= z and z <= sup(s) = L.conjI(l1, u1)
                                    r: z in {x for x in real if inf(s) <= x and x <= sup(s)} = by(auto, m, c)
                                if z in {x for x in real if inf(s) <= x and x <= sup(s)}:
                                    h0: z in {x for x in real if inf(s) <= x and x <= sup(s)}
                                    h1: inf(s) <= z and z <= sup(s) = by(auto, m, h0)
                                    cl: inf(s) <= z = L.conjD1(h1)
                                    cu: z <= sup(s) = L.conjD2(h1)
                                    p: any(y in s and y <= z for y in real) = by(witness=inf(s))
                                    qq: any(y in s and z <= y for y in real) = by(witness=sup(s))
                                    pp = choose(p)
                                    pps: pp in s = auto
                                    ppz: pp <= z = auto
                                    qc = choose(qq)
                                    qcs: qc in s = auto
                                    qcz: z <= qc = auto
                                    zs: z in s = dd
                                w: (z in s) == (z in {x for x in real if inf(s) <= x and x <= sup(s)}) = L.iffI
                            eq: s == {x for x in real if inf(s) <= x and x <= sup(s)} = L.member_ext
                            ei: any(s == {x for x in real if inf(s) <= x and x <= b} for b in real) = by(witness=sup(s))
                            ee: any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(witness=inf(s))
                            res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                        else:
                            nup: ~(sup(s) in s)
                            for z in real:
                                m: (z in {x for x in real if inf(s) <= x and x < sup(s)}) == (inf(s) <= z and z < sup(s)) = L.member_collect
                                if z in s:
                                    hz: z in s
                                    l1: inf(s) <= z = lb
                                    u0: z <= sup(s) = ub
                                    if z == sup(s):
                                        zz2: z == sup(s)
                                        zi2: sup(s) in s = by(zz2, hz)
                                        bad2: False = by(auto, zi2, nup)
                                    zn2: ~(z == sup(s)) = L.negI
                                    u1: z < sup(s) = by(arith, u0, zn2)
                                    c: inf(s) <= z and z < sup(s) = L.conjI(l1, u1)
                                    r: z in {x for x in real if inf(s) <= x and x < sup(s)} = by(auto, m, c)
                                if z in {x for x in real if inf(s) <= x and x < sup(s)}:
                                    h0: z in {x for x in real if inf(s) <= x and x < sup(s)}
                                    h1: inf(s) <= z and z < sup(s) = by(auto, m, h0)
                                    cl: inf(s) <= z = L.conjD1(h1)
                                    cu: z < sup(s) = L.conjD2(h1)
                                    p: any(y in s and y <= z for y in real) = by(witness=inf(s))
                                    lt2: z < sup(s) = cu
                                    q0: any(y in s and z < y for y in real) = abovez
                                    y2 = choose(q0)
                                    y2s: y2 in s = auto
                                    y2z: z < y2 = auto
                                    y2z2: z <= y2 = by(linarith, y2z)
                                    qq: any(y in s and z <= y for y in real) = by(witness=y2)
                                    pp = choose(p)
                                    pps: pp in s = auto
                                    ppz: pp <= z = auto
                                    qc = choose(qq)
                                    qcs: qc in s = auto
                                    qcz: z <= qc = auto
                                    zs: z in s = dd
                                w: (z in s) == (z in {x for x in real if inf(s) <= x and x < sup(s)}) = L.iffI
                            eq: s == {x for x in real if inf(s) <= x and x < sup(s)} = L.member_ext
                            ei: any(s == {x for x in real if inf(s) <= x and x < b} for b in real) = by(witness=sup(s))
                            ee: any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) = by(witness=inf(s))
                            res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                    else:
                        nlo: ~(inf(s) in s)
                        if sup(s) in s:
                            sin: sup(s) in s
                            for z in real:
                                m: (z in {x for x in real if inf(s) < x and x <= sup(s)}) == (inf(s) < z and z <= sup(s)) = L.member_collect
                                if z in s:
                                    hz: z in s
                                    l0: inf(s) <= z = lb
                                    if z == inf(s):
                                        zz: z == inf(s)
                                        zi: inf(s) in s = by(zz, hz)
                                        bad: False = by(auto, zi, nlo)
                                    zn: ~(z == inf(s)) = L.negI
                                    l1: inf(s) < z = by(arith, l0, zn)
                                    u1: z <= sup(s) = ub
                                    c: inf(s) < z and z <= sup(s) = L.conjI(l1, u1)
                                    r: z in {x for x in real if inf(s) < x and x <= sup(s)} = by(auto, m, c)
                                if z in {x for x in real if inf(s) < x and x <= sup(s)}:
                                    h0: z in {x for x in real if inf(s) < x and x <= sup(s)}
                                    h1: inf(s) < z and z <= sup(s) = by(auto, m, h0)
                                    cl: inf(s) < z = L.conjD1(h1)
                                    cu: z <= sup(s) = L.conjD2(h1)
                                    lt1: inf(s) < z = cl
                                    p0: any(y in s and y < z for y in real) = belowz
                                    y1 = choose(p0)
                                    y1s: y1 in s = auto
                                    y1z: y1 < z = auto
                                    y1z2: y1 <= z = by(linarith, y1z)
                                    p: any(y in s and y <= z for y in real) = by(witness=y1)
                                    qq: any(y in s and z <= y for y in real) = by(witness=sup(s))
                                    pp = choose(p)
                                    pps: pp in s = auto
                                    ppz: pp <= z = auto
                                    qc = choose(qq)
                                    qcs: qc in s = auto
                                    qcz: z <= qc = auto
                                    zs: z in s = dd
                                w: (z in s) == (z in {x for x in real if inf(s) < x and x <= sup(s)}) = L.iffI
                            eq: s == {x for x in real if inf(s) < x and x <= sup(s)} = L.member_ext
                            ei: any(s == {x for x in real if inf(s) < x and x <= b} for b in real) = by(witness=sup(s))
                            ee: any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) = by(witness=inf(s))
                            res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                        else:
                            nup: ~(sup(s) in s)
                            for z in real:
                                m: (z in {x for x in real if inf(s) < x and x < sup(s)}) == (inf(s) < z and z < sup(s)) = L.member_collect
                                if z in s:
                                    hz: z in s
                                    l0: inf(s) <= z = lb
                                    if z == inf(s):
                                        zz: z == inf(s)
                                        zi: inf(s) in s = by(zz, hz)
                                        bad: False = by(auto, zi, nlo)
                                    zn: ~(z == inf(s)) = L.negI
                                    l1: inf(s) < z = by(arith, l0, zn)
                                    u0: z <= sup(s) = ub
                                    if z == sup(s):
                                        zz2: z == sup(s)
                                        zi2: sup(s) in s = by(zz2, hz)
                                        bad2: False = by(auto, zi2, nup)
                                    zn2: ~(z == sup(s)) = L.negI
                                    u1: z < sup(s) = by(arith, u0, zn2)
                                    c: inf(s) < z and z < sup(s) = L.conjI(l1, u1)
                                    r: z in {x for x in real if inf(s) < x and x < sup(s)} = by(auto, m, c)
                                if z in {x for x in real if inf(s) < x and x < sup(s)}:
                                    h0: z in {x for x in real if inf(s) < x and x < sup(s)}
                                    h1: inf(s) < z and z < sup(s) = by(auto, m, h0)
                                    cl: inf(s) < z = L.conjD1(h1)
                                    cu: z < sup(s) = L.conjD2(h1)
                                    lt1: inf(s) < z = cl
                                    p0: any(y in s and y < z for y in real) = belowz
                                    y1 = choose(p0)
                                    y1s: y1 in s = auto
                                    y1z: y1 < z = auto
                                    y1z2: y1 <= z = by(linarith, y1z)
                                    p: any(y in s and y <= z for y in real) = by(witness=y1)
                                    lt2: z < sup(s) = cu
                                    q0: any(y in s and z < y for y in real) = abovez
                                    y2 = choose(q0)
                                    y2s: y2 in s = auto
                                    y2z: z < y2 = auto
                                    y2z2: z <= y2 = by(linarith, y2z)
                                    qq: any(y in s and z <= y for y in real) = by(witness=y2)
                                    pp = choose(p)
                                    pps: pp in s = auto
                                    ppz: pp <= z = auto
                                    qc = choose(qq)
                                    qcs: qc in s = auto
                                    qcz: z <= qc = auto
                                    zs: z in s = dd
                                w: (z in s) == (z in {x for x in real if inf(s) < x and x < sup(s)}) = L.iffI
                            eq: s == {x for x in real if inf(s) < x and x < sup(s)} = L.member_ext
                            ei: any(s == {x for x in real if inf(s) < x and x < b} for b in real) = by(witness=sup(s))
                            ee: any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) = by(witness=inf(s))
                            res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                else:
                    nub: ~any(all(implies(y in s, y <= c) for y in real) for c in real)
                    lb0: any(all(implies(y in s, c <= y) for y in real) for c in real) = auto
                    c0 = choose(lb0)
                    c0l: all(implies(y in s, c0 <= y) for y in real) = auto
                    for z in real:
                        if z in s:
                            c0z: c0 <= z = c0l
                            lb: inf(s) <= z = L.real_inf_le
                        if inf(s) < z:
                            if ~any(y in s and y < z for y in real):
                                nn: ~any(y in s and y < z for y in real)
                                for y in real:
                                    if y in s:
                                        if y < z:
                                            e: any(t in s and t < z for t in real) = by(witness=y)
                                            bad: False = by(auto, e, nn)
                                        zy: z <= y = by(arith, ~(y < z))
                                gl: z <= inf(s) = L.real_le_inf(ne)
                                bad3: False = by(arith, gl, inf(s) < z)
                            belowz: any(y in s and y < z for y in real) = auto
                    linf: all(implies(y in s, inf(s) <= y) for y in real) = auto
                    linf2: all(implies(inf(s) < z, any(y in s and y < z for y in real)) for z in real) = auto
                    for z in real:
                        if ~any(y in s and z <= y for y in real):
                            nn2: ~any(y in s and z <= y for y in real)
                            for y in real:
                                if y in s:
                                    if z <= y:
                                        e3: any(t in s and z <= t for t in real) = by(witness=y)
                                        bad5: False = by(auto, e3, nn2)
                                    yz: y <= z = by(arith, ~(z <= y))
                            e4: any(all(implies(y in s, y <= c) for y in real) for c in real) = by(witness=z)
                            bad7: False = by(auto, e4, nub)
                        allabove: any(y in s and z <= y for y in real) = auto
                    above: all(any(y in s and z <= y for y in real) for z in real) = auto
                    if inf(s) in s:
                        lin: inf(s) in s
                        for z in real:
                            m: (z in {x for x in real if inf(s) <= x}) == (inf(s) <= z) = L.member_collect
                            if z in s:
                                hz: z in s
                                l1: inf(s) <= z = lb
                                c: inf(s) <= z = by(auto, l1)
                                r: z in {x for x in real if inf(s) <= x} = by(auto, m, c)
                            if z in {x for x in real if inf(s) <= x}:
                                h0: z in {x for x in real if inf(s) <= x}
                                h1: inf(s) <= z = by(auto, m, h0)
                                cl: inf(s) <= z = h1
                                p: any(y in s and y <= z for y in real) = by(witness=inf(s))
                                qq: any(y in s and z <= y for y in real) = allabove
                                pp = choose(p)
                                pps: pp in s = auto
                                ppz: pp <= z = auto
                                qc = choose(qq)
                                qcs: qc in s = auto
                                qcz: z <= qc = auto
                                zs: z in s = dd
                            w: (z in s) == (z in {x for x in real if inf(s) <= x}) = L.iffI
                        eq: s == {x for x in real if inf(s) <= x} = L.member_ext
                        ee: any(s == {x for x in real if a <= x} for a in real) = by(witness=inf(s))
                        res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                    else:
                        nlo: ~(inf(s) in s)
                        for z in real:
                            m: (z in {x for x in real if inf(s) < x}) == (inf(s) < z) = L.member_collect
                            if z in s:
                                hz: z in s
                                l0: inf(s) <= z = lb
                                if z == inf(s):
                                    zz: z == inf(s)
                                    zi: inf(s) in s = by(zz, hz)
                                    bad: False = by(auto, zi, nlo)
                                zn: ~(z == inf(s)) = L.negI
                                l1: inf(s) < z = by(arith, l0, zn)
                                c: inf(s) < z = by(auto, l1)
                                r: z in {x for x in real if inf(s) < x} = by(auto, m, c)
                            if z in {x for x in real if inf(s) < x}:
                                h0: z in {x for x in real if inf(s) < x}
                                h1: inf(s) < z = by(auto, m, h0)
                                cl: inf(s) < z = h1
                                lt1: inf(s) < z = cl
                                p0: any(y in s and y < z for y in real) = belowz
                                y1 = choose(p0)
                                y1s: y1 in s = auto
                                y1z: y1 < z = auto
                                y1z2: y1 <= z = by(linarith, y1z)
                                p: any(y in s and y <= z for y in real) = by(witness=y1)
                                qq: any(y in s and z <= y for y in real) = allabove
                                pp = choose(p)
                                pps: pp in s = auto
                                ppz: pp <= z = auto
                                qc = choose(qq)
                                qcs: qc in s = auto
                                qcz: z <= qc = auto
                                zs: z in s = dd
                            w: (z in s) == (z in {x for x in real if inf(s) < x}) = L.iffI
                        eq: s == {x for x in real if inf(s) < x} = L.member_ext
                        ee: any(s == {x for x in real if a < x} for a in real) = by(witness=inf(s))
                        res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
            else:
                nlb: ~any(all(implies(y in s, c <= y) for y in real) for c in real)
                if any(all(implies(y in s, y <= c) for y in real) for c in real):
                    for z in real:
                        if ~any(y in s and y <= z for y in real):
                            nn: ~any(y in s and y <= z for y in real)
                            for y in real:
                                if y in s:
                                    if y <= z:
                                        e: any(t in s and t <= z for t in real) = by(witness=y)
                                        bad: False = by(auto, e, nn)
                                    zy: z <= y = by(arith, ~(y <= z))
                            e2: any(all(implies(y in s, c <= y) for y in real) for c in real) = by(witness=z)
                            bad4: False = by(auto, e2, nlb)
                        allbelow: any(y in s and y <= z for y in real) = auto
                    below: all(any(y in s and y <= z for y in real) for z in real) = auto
                    ub0: any(all(implies(y in s, y <= c) for y in real) for c in real) = auto
                    c1 = choose(ub0)
                    c1l: all(implies(y in s, y <= c1) for y in real) = auto
                    for z in real:
                        if z in s:
                            c1z: z <= c1 = c1l
                            ub: z <= sup(s) = L.real_le_sup
                        if z < sup(s):
                            if ~any(y in s and z < y for y in real):
                                nn2: ~any(y in s and z < y for y in real)
                                for y in real:
                                    if y in s:
                                        if z < y:
                                            e3: any(t in s and z < t for t in real) = by(witness=y)
                                            bad5: False = by(auto, e3, nn2)
                                        yz: y <= z = by(arith, ~(z < y))
                                gu: sup(s) <= z = L.real_sup_le(ne)
                                bad6: False = by(arith, gu, z < sup(s))
                            abovez: any(y in s and z < y for y in real) = auto
                    usup: all(implies(y in s, y <= sup(s)) for y in real) = auto
                    usup2: all(implies(z < sup(s), any(y in s and z < y for y in real)) for z in real) = auto
                    if sup(s) in s:
                        sin: sup(s) in s
                        for z in real:
                            m: (z in {x for x in real if x <= sup(s)}) == (z <= sup(s)) = L.member_collect
                            if z in s:
                                hz: z in s
                                u1: z <= sup(s) = ub
                                c: z <= sup(s) = by(auto, u1)
                                r: z in {x for x in real if x <= sup(s)} = by(auto, m, c)
                            if z in {x for x in real if x <= sup(s)}:
                                h0: z in {x for x in real if x <= sup(s)}
                                h1: z <= sup(s) = by(auto, m, h0)
                                cu: z <= sup(s) = h1
                                p: any(y in s and y <= z for y in real) = allbelow
                                qq: any(y in s and z <= y for y in real) = by(witness=sup(s))
                                pp = choose(p)
                                pps: pp in s = auto
                                ppz: pp <= z = auto
                                qc = choose(qq)
                                qcs: qc in s = auto
                                qcz: z <= qc = auto
                                zs: z in s = dd
                            w: (z in s) == (z in {x for x in real if x <= sup(s)}) = L.iffI
                        eq: s == {x for x in real if x <= sup(s)} = L.member_ext
                        ee: any(s == {x for x in real if x <= b} for b in real) = by(witness=sup(s))
                        res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                    else:
                        nup: ~(sup(s) in s)
                        for z in real:
                            m: (z in {x for x in real if x < sup(s)}) == (z < sup(s)) = L.member_collect
                            if z in s:
                                hz: z in s
                                u0: z <= sup(s) = ub
                                if z == sup(s):
                                    zz2: z == sup(s)
                                    zi2: sup(s) in s = by(zz2, hz)
                                    bad2: False = by(auto, zi2, nup)
                                zn2: ~(z == sup(s)) = L.negI
                                u1: z < sup(s) = by(arith, u0, zn2)
                                c: z < sup(s) = by(auto, u1)
                                r: z in {x for x in real if x < sup(s)} = by(auto, m, c)
                            if z in {x for x in real if x < sup(s)}:
                                h0: z in {x for x in real if x < sup(s)}
                                h1: z < sup(s) = by(auto, m, h0)
                                cu: z < sup(s) = h1
                                p: any(y in s and y <= z for y in real) = allbelow
                                lt2: z < sup(s) = cu
                                q0: any(y in s and z < y for y in real) = abovez
                                y2 = choose(q0)
                                y2s: y2 in s = auto
                                y2z: z < y2 = auto
                                y2z2: z <= y2 = by(linarith, y2z)
                                qq: any(y in s and z <= y for y in real) = by(witness=y2)
                                pp = choose(p)
                                pps: pp in s = auto
                                ppz: pp <= z = auto
                                qc = choose(qq)
                                qcs: qc in s = auto
                                qcz: z <= qc = auto
                                zs: z in s = dd
                            w: (z in s) == (z in {x for x in real if x < sup(s)}) = L.iffI
                        eq: s == {x for x in real if x < sup(s)} = L.member_ext
                        ee: any(s == {x for x in real if x < b} for b in real) = by(witness=sup(s))
                        res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, ee)
                else:
                    nub: ~any(all(implies(y in s, y <= c) for y in real) for c in real)
                    for z in real:
                        if ~any(y in s and y <= z for y in real):
                            nn: ~any(y in s and y <= z for y in real)
                            for y in real:
                                if y in s:
                                    if y <= z:
                                        e: any(t in s and t <= z for t in real) = by(witness=y)
                                        bad: False = by(auto, e, nn)
                                    zy: z <= y = by(arith, ~(y <= z))
                            e2: any(all(implies(y in s, c <= y) for y in real) for c in real) = by(witness=z)
                            bad4: False = by(auto, e2, nlb)
                        allbelow: any(y in s and y <= z for y in real) = auto
                    below: all(any(y in s and y <= z for y in real) for z in real) = auto
                    for z in real:
                        if ~any(y in s and z <= y for y in real):
                            nn2: ~any(y in s and z <= y for y in real)
                            for y in real:
                                if y in s:
                                    if z <= y:
                                        e3: any(t in s and z <= t for t in real) = by(witness=y)
                                        bad5: False = by(auto, e3, nn2)
                                    yz: y <= z = by(arith, ~(z <= y))
                            e4: any(all(implies(y in s, y <= c) for y in real) for c in real) = by(witness=z)
                            bad7: False = by(auto, e4, nub)
                        allabove: any(y in s and z <= y for y in real) = auto
                    above: all(any(y in s and z <= y for y in real) for z in real) = auto
                    for z in real:
                        pz: any(y in s and y <= z for y in real) = below
                        pp = choose(pz)
                        pps: pp in s = auto
                        ppz: pp <= z = auto
                        qz: any(y in s and z <= y for y in real) = above
                        qc = choose(qz)
                        qcs: qc in s = auto
                        qcz: z <= qc = auto
                        zs: z in s = dd
                        u1: (z in Set[real].univ) == True = L.member_univ_simp
                        w: (z in s) == (z in Set[real].univ) = by(auto, zs, u1)
                    eu: s == Set[real].univ = L.member_ext
                    res: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real) = by(auto, eu)
    if s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real):
        hw: s == Set[real]() or s == Set[real].univ or any(s == {x for x in real if a < x} for a in real) or any(s == {x for x in real if a <= x} for a in real) or any(s == {x for x in real if x < b} for b in real) or any(s == {x for x in real if x <= b} for b in real) or any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real) or any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real)
        if s == Set[real]():
            i0: is_realinterval(s) = by(L.is_realinterval_empty, s == Set[real]())
        if s == Set[real].univ:
            for p in real:
                for q in real:
                    for r in real:
                        u: (r in Set[real].univ) == True = L.member_univ_simp
                        rs: r in s = by(auto, u, s == Set[real].univ)
                        ri: implies(p in s, implies(q in s, implies(p <= r, implies(r <= q, r in s)))) = by(auto, rs)
            al: all(all(all(implies(p in s, implies(q in s, implies(p <= r, implies(r <= q, r in s)))) for r in real) for q in real) for p in real) = auto
            i1: is_realinterval(s) = by(L.is_realinterval_def, al)
        if any(s == {x for x in real if a < x} for a in real):
            e: any(s == {x for x in real if a < x} for a in real)
            a = choose(e)
            eq: s == {x for x in real if a < x} = auto
            c: is_realinterval({x for x in real if a < x}) = L.is_realinterval_clauses_1
            i2: is_realinterval(s) = by(eq, c)
        if any(s == {x for x in real if a <= x} for a in real):
            e: any(s == {x for x in real if a <= x} for a in real)
            a = choose(e)
            eq: s == {x for x in real if a <= x} = auto
            c: is_realinterval({x for x in real if a <= x}) = L.is_realinterval_clauses_2
            i3: is_realinterval(s) = by(eq, c)
        if any(s == {x for x in real if x < b} for b in real):
            e: any(s == {x for x in real if x < b} for b in real)
            b = choose(e)
            eq: s == {x for x in real if x < b} = auto
            c: is_realinterval({x for x in real if x < b}) = L.is_realinterval_clauses_3
            i4: is_realinterval(s) = by(eq, c)
        if any(s == {x for x in real if x <= b} for b in real):
            e: any(s == {x for x in real if x <= b} for b in real)
            b = choose(e)
            eq: s == {x for x in real if x <= b} = auto
            c: is_realinterval({x for x in real if x <= b}) = L.is_realinterval_clauses_4
            i5: is_realinterval(s) = by(eq, c)
        if any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real):
            e: any(any(s == {x for x in real if a < x and x < b} for b in real) for a in real)
            a = choose(e)
            eb: any(s == {x for x in real if a < x and x < b} for b in real) = auto
            b = choose(eb)
            eq: s == {x for x in real if a < x and x < b} = auto
            c: is_realinterval({x for x in real if a < x and x < b}) = L.is_realinterval_clauses_5
            i6: is_realinterval(s) = by(eq, c)
        if any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real):
            e: any(any(s == {x for x in real if a < x and x <= b} for b in real) for a in real)
            a = choose(e)
            eb: any(s == {x for x in real if a < x and x <= b} for b in real) = auto
            b = choose(eb)
            eq: s == {x for x in real if a < x and x <= b} = auto
            c: is_realinterval({x for x in real if a < x and x <= b}) = L.is_realinterval_clauses_6
            i7: is_realinterval(s) = by(eq, c)
        if any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real):
            e: any(any(s == {x for x in real if a <= x and x < b} for b in real) for a in real)
            a = choose(e)
            eb: any(s == {x for x in real if a <= x and x < b} for b in real) = auto
            b = choose(eb)
            eq: s == {x for x in real if a <= x and x < b} = auto
            c: is_realinterval({x for x in real if a <= x and x < b}) = L.is_realinterval_clauses_7
            i8: is_realinterval(s) = by(eq, c)
        if any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real):
            e: any(any(s == {x for x in real if a <= x and x <= b} for b in real) for a in real)
            a = choose(e)
            eb: any(s == {x for x in real if a <= x and x <= b} for b in real) = auto
            b = choose(eb)
            eq: s == {x for x in real if a <= x and x <= b} = auto
            c: is_realinterval({x for x in real if a <= x and x <= b}) = L.is_realinterval_clauses_8
            i9: is_realinterval(s) = by(eq, c)
        neg: is_realinterval(s) = by(blast, hw, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9)
    return L.iffI


# ---------------------------------------------------------------------------
# Trivial limits, convexity, images of intervals
# ---------------------------------------------------------------------------

@theorem(theory="realderivative")
def trivial_limit_within_realinterval(s: Set[real], x: real):
    given(hi=is_realinterval(s), hx=x in s)
    show(trivial_limit(within(atreal(x), s)) == (s == {x}))
    dd: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def, hi)
    ev: eventually(lambda y: False, within(atreal(x), s)) == any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, False))) for y in real) for d in real) = L.eventually_withinreal
    if s == {x}:
        for y in real:
            if y in s:
                if 0 < abs(y - x):
                    ys: (y in {x}) == (y == x) = L.member_singleton
                    if abs(y - x) < 1:
                        yx: y == x = by(auto, ys, s == {x}, y in s)
                        bad: False = by(arith, yx, 0 < abs(y - x))
        one: 0 < real(1) = linarith
        al0: 0 < real(1) and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < 1, False))) for y in real) = auto
        w: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, False))) for y in real) for d in real) = by(witness=1)
        e1: eventually(lambda y: False, within(atreal(x), s)) = by(auto, ev, w)
        r1: trivial_limit(within(atreal(x), s)) = by(L.trivial_limit_def, e1)
    if trivial_limit(within(atreal(x), s)):
        e2: eventually(lambda y: False, within(atreal(x), s)) = by(L.trivial_limit_def)
        w2: any(0 < d and all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, False))) for y in real) for d in real) = by(auto, ev, e2)
        d = choose(w2)
        d0: 0 < d = auto
        dh: all(implies(y in s, implies(0 < abs(y - x), implies(abs(y - x) < d, False))) for y in real) = auto
        for y in real:
            ys: (y in {x}) == (y == x) = L.member_singleton
            if y in s:
                if ~(y == x):
                    if x < y:
                        mn: any(0 < m and (m < d and m < y - x) for m in real) = by(L.real_down2, d0)
                        m = choose(mn)
                        m0: 0 < m = auto
                        md: m < d = auto
                        my: m < y - x = auto
                        c1: x <= x + m / 2 = by(linarith, m0)
                        c2: x + m / 2 <= y = by(linarith, m0, my)
                        zs: x + m / 2 in s = dd
                        a1: abs(x + m / 2 - x) == m / 2 = by(arith, m0)
                        a2: 0 < abs(x + m / 2 - x) = by(arith, a1, m0)
                        a3: abs(x + m / 2 - x) < d = by(arith, a1, m0, md)
                        f1: False = dh
                    else:
                        yx: y < x = by(arith, ~(y == x), ~(x < y))
                        pos: 0 < x - y = by(linarith, yx)
                        mn2: any(0 < m and (m < d and m < x - y) for m in real) = by(L.real_down2, d0, pos)
                        k = choose(mn2)
                        k0: 0 < k = auto
                        kd: k < d = auto
                        ky: k < x - y = auto
                        c3: y <= x - k / 2 = by(linarith, k0, ky)
                        c4: x - k / 2 <= x = by(linarith, k0)
                        zs2: x - k / 2 in s = dd
                        b1: abs(x - k / 2 - x) == k / 2 = by(arith, k0)
                        b2: 0 < abs(x - k / 2 - x) = by(arith, b1, k0)
                        b3: abs(x - k / 2 - x) < d = by(arith, b1, k0, kd)
                        f2: False = dh
                yx2: y == x = auto
                yin: y in {x} = by(auto, ys, yx2)
            if y in {x}:
                h: y in {x}
                yx3: y == x = by(auto, ys, h)
                yin2: y in s = by(yx3, hx)
            eq: (y in s) == (y in {x}) = L.iffI
        r2: s == {x} = L.member_ext
    return L.iffI


@theorem(theory="realderivative")
def real_convex(s: Set[real]):
    show(is_realinterval(s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, u * x + v * y in s))))) for v in real) for u in real) for y in real) for x in real))
    if is_realinterval(s):
        dd: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def)
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            v1: v == 1 - u = by(arith, u + v == 1)
                                            u1: u == 1 - v = by(arith, u + v == 1)
                                            e1: u * x + v * y == (1 - v) * x + v * y == x + v * (y - x) = by(u1, ring)
                                            e2: u * x + v * y == u * x + (1 - u) * y == y - u * (y - x) = by(v1, ring)
                                            if x <= y:
                                                d0: 0 <= y - x = by(linarith, x <= y)
                                                p1: 0 <= v * (y - x) = by(L.real_le_mul, 0 <= v, d0)
                                                p2: 0 <= u * (y - x) = by(L.real_le_mul, 0 <= u, d0)
                                                l1: x <= u * x + v * y = by(linarith, e1, p1)
                                                l2: u * x + v * y <= y = by(linarith, e2, p2)
                                                r1: u * x + v * y in s = dd
                                            else:
                                                d1: 0 <= x - y = by(linarith, ~(x <= y))
                                                p3: 0 <= v * (x - y) = by(L.real_le_mul, 0 <= v, d1)
                                                p4: 0 <= u * (x - y) = by(L.real_le_mul, 0 <= u, d1)
                                                n3: v * (x - y) == -(v * (y - x)) = ring
                                                n4: u * (x - y) == -(u * (y - x)) = ring
                                                l3: y <= u * x + v * y = by(linarith, e2, p4, n4)
                                                l4: u * x + v * y <= x = by(linarith, e1, p3, n3)
                                                r2: u * x + v * y in s = dd
    if all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, u * x + v * y in s))))) for v in real) for u in real) for y in real) for x in real):
        h: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, u * x + v * y in s))))) for v in real) for u in real) for y in real) for x in real)
        for a in real:
            for b in real:
                for c in real:
                    if a in s:
                        if b in s:
                            if a <= c:
                                if c <= b:
                                    if a == b:
                                        ca: c == a = by(arith, a == b, a <= c, c <= b)
                                        t1: c in s = by(ca, a in s)
                                    else:
                                        pos: 0 < b - a = by(arith, ~(a == b), a <= c, c <= b)
                                        nz: ~(b - a == 0) = by(arith, pos)
                                        i: real_inverse(b - a) * (b - a) == 1 = L.real_mul_linv(nz)
                                        ip: 0 < real_inverse(b - a) = L.real_lt_inv(pos)
                                        ipl: 0 <= real_inverse(b - a) = by(linarith, ip)
                                        k: any(v == (c - a) * real_inverse(b - a) for v in real) = by(witness=(c - a) * real_inverse(b - a))
                                        v = choose(k)
                                        vd: v == (c - a) * real_inverse(b - a) = auto
                                        ca0: 0 <= c - a = by(linarith, a <= c)
                                        cb0: 0 <= b - c = by(linarith, c <= b)
                                        m1: 0 <= (c - a) * real_inverse(b - a) = by(L.real_le_mul, ca0, ipl)
                                        v0: 0 <= v = by(vd, m1)
                                        m2: 0 <= (b - c) * real_inverse(b - a) = by(L.real_le_mul, cb0, ipl)
                                        o4: 1 - v == real_inverse(b - a) * (b - a) - (c - a) * real_inverse(b - a) == (b - c) * real_inverse(b - a) = by((i, vd), ring)
                                        u0: 0 <= 1 - v = by(o4, m2)
                                        sm: (1 - v) + v == 1 = ring
                                        vb: v * (b - a) == (c - a) * real_inverse(b - a) * (b - a) == (c - a) * (real_inverse(b - a) * (b - a)) == (c - a) * 1 == c - a = by(vd, ring, i, ring)
                                        val: (1 - v) * a + v * b == a + v * (b - a) == a + (c - a) == c = by(ring, vb, ring)
                                        t2: (1 - v) * a + v * b in s = h
                                        t3: c in s = by(val, t2)
        r3: is_realinterval(s) = by(L.is_realinterval_def)
    return L.iffI


@theorem(theory="realderivative")
def real_convex_alt(s: Set[real]):
    show(is_realinterval(s) == all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(u <= 1, (1 - u) * x + u * y in s)))) for u in real) for y in real) for x in real))
    conv: is_realinterval(s) == all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, u * x + v * y in s))))) for v in real) for u in real) for y in real) for x in real) = L.real_convex
    if is_realinterval(s):
        h: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, u * x + v * y in s))))) for v in real) for u in real) for y in real) for x in real) = by(L.real_convex)
        for x in real:
            for y in real:
                for u in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if u <= 1:
                                    u0: 0 <= 1 - u = by(linarith, u <= 1)
                                    sm: (1 - u) + u == 1 = ring
                                    r1: (1 - u) * x + u * y in s = h
    if all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(u <= 1, (1 - u) * x + u * y in s)))) for u in real) for y in real) for x in real):
        g: all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(u <= 1, (1 - u) * x + u * y in s)))) for u in real) for y in real) for x in real)
        for x in real:
            for y in real:
                for u in real:
                    for v in real:
                        if x in s:
                            if y in s:
                                if 0 <= u:
                                    if 0 <= v:
                                        if u + v == 1:
                                            v1: v <= 1 = by(arith, 0 <= u, u + v == 1)
                                            u1: u == 1 - v = by(arith, u + v == 1)
                                            t: (1 - v) * x + v * y in s = g
                                            t2: u * x + v * y in s = by(u1, t)
        r2: is_realinterval(s) = by(L.real_convex)
    return L.iffI


@theorem(theory="realderivative")
def real_midpoint_in_convex(s: Set[real], x: real, y: real):
    given(hi=is_realinterval(s), hx=x in s, hy=y in s)
    show((x + y) / 2 in s)
    h: all(all(all(implies(a in s, implies(b in s, implies(0 <= u, implies(u <= 1, (1 - u) * a + u * b in s)))) for u in real) for b in real) for a in real) = by(L.real_convex_alt, hi)
    half: 0 <= 1 / real(2) = linarith
    half1: 1 / real(2) <= 1 = linarith
    t: (1 - 1 / real(2)) * x + 1 / real(2) * y in s = h
    e: (1 - 1 / real(2)) * x + 1 / real(2) * y == (x + y) / 2 = by(ring)
    return by(e, t)


@theorem(theory="realderivative")
def image_affinity_real_interval(a: real, b: real, c: real, m: real):
    show(image(lambda x: m * x + c, real_closed_interval(a, b)) == (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c))))
    for y in real:
        im: (y in image(lambda x: m * x + c, real_closed_interval(a, b))) == any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = L.in_image
    if real_closed_interval(a, b) == Set[real]():
        r1: (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c))) == Set[real]() = L.if_P1
        im0: image(lambda x: m * x + c, Set[real]()) == Set[real]() = L.image_empty
        im1: image(lambda x: m * x + c, real_closed_interval(a, b)) == image(lambda x: m * x + c, Set[real]()) = by(auto, real_closed_interval(a, b) == Set[real]())
        g1: image(lambda x: m * x + c, real_closed_interval(a, b)) == (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c))) = by((im1, im0, r1))
    else:
        ne: ~(real_closed_interval(a, b) == Set[real]())
        if ~(a <= b):
            for x in real:
                xi: (x in real_closed_interval(a, b)) == (a <= x and x <= b) = L.in_real_closed_interval
                em: (x in Set[real]()) == False = L.member_empty_simp
                if x in real_closed_interval(a, b):
                    q: a <= x and x <= b = by(auto, xi, x in real_closed_interval(a, b))
                    q1: a <= x = L.conjD1(q)
                    q2: x <= b = L.conjD2(q)
                    bad: False = by(linarith, q1, q2, ~(a <= b))
                nx: ~(x in real_closed_interval(a, b)) = L.negI
                eqe: (x in real_closed_interval(a, b)) == (x in Set[real]()) = by(auto, nx, em)
            ee: real_closed_interval(a, b) == Set[real]() = L.member_ext
            bad2: False = by(auto, ee, ne)
        ab: a <= b = auto
        r2: (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c))) == (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c)) = L.if_not_P1
        if 0 <= m:
            r3: (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c)) == real_closed_interval(m * a + c, m * b + c) = L.if_P1
            for y in real:
                im2: (y in image(lambda x: m * x + c, real_closed_interval(a, b))) == any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = L.in_image
                yi: (y in real_closed_interval(m * a + c, m * b + c)) == (m * a + c <= y and y <= m * b + c) = L.in_real_closed_interval
                if y in image(lambda x: m * x + c, real_closed_interval(a, b)):
                    h: any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = by(auto, im2)
                    x = choose(h)
                    hx1: y == m * x + c = auto
                    hx2: x in real_closed_interval(a, b) = auto
                    q: a <= x and x <= b = by(L.in_real_closed_interval, hx2)
                    q1: a <= x = L.conjD1(q)
                    q2: x <= b = L.conjD2(q)
                    d1: 0 <= x - a = by(linarith, q1)
                    d2: 0 <= b - x = by(linarith, q2)
                    p1: 0 <= m * (x - a) = by(L.real_le_mul, 0 <= m, d1)
                    p2: 0 <= m * (b - x) = by(L.real_le_mul, 0 <= m, d2)
                    n1: m * (x - a) == (m * x + c) - (m * a + c) = ring
                    n2: m * (b - x) == (m * b + c) - (m * x + c) = ring
                    l1: m * a + c <= y = by(linarith, hx1, p1, n1)
                    l2: y <= m * b + c = by(linarith, hx1, p2, n2)
                    l: m * a + c <= y and y <= m * b + c = L.conjI(l1, l2)
                    f1: y in real_closed_interval(m * a + c, m * b + c) = by(auto, yi, l)
                if y in real_closed_interval(m * a + c, m * b + c):
                    k: m * a + c <= y and y <= m * b + c = by(L.in_real_closed_interval)
                    k1: m * a + c <= y = L.conjD1(k)
                    k2: y <= m * b + c = L.conjD2(k)
                    if m == 0:
                        z1: m * a == 0 * a == 0 = by(m == 0, ring)
                        z2: m * b == 0 * b == 0 = by(m == 0, ring)
                        yc: y == c = by(arith, k1, k2, z1, z2)
                        e1: y == m * a + c = by(arith, yc, z1)
                        aa: (a in real_closed_interval(a, b)) == (a <= a and a <= b) = L.in_real_closed_interval
                        le: a <= a = linarith
                        ai: a in real_closed_interval(a, b) = by(auto, aa, le, ab)
                        al = L.conjI(e1, ai)
                        w: any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = by(witness=a)
                        f2: y in image(lambda x: m * x + c, real_closed_interval(a, b)) = by(auto, im2, w)
                    else:
                        mp: 0 < m = by(arith, 0 <= m, ~(m == 0))
                        nz: ~(m == 0) = by(arith, mp)
                        i: real_inverse(m) * m == 1 = L.real_mul_linv(nz)
                        ip: 0 < real_inverse(m) = L.real_lt_inv(mp)
                        ipl: 0 <= real_inverse(m) = by(linarith, ip)
                        xx: any(t == real_inverse(m) * (y - c) for t in real) = by(witness=real_inverse(m) * (y - c))
                        t = choose(xx)
                        td: t == real_inverse(m) * (y - c) = auto
                        e3: m * t + c == m * (real_inverse(m) * (y - c)) + c == real_inverse(m) * m * (y - c) + c == 1 * (y - c) + c == y = by(td, ring, i, ring)
                        u1: 0 <= y - (m * a + c) = by(linarith, k1)
                        u2: 0 <= (m * b + c) - y = by(linarith, k2)
                        s1: 0 <= real_inverse(m) * (y - (m * a + c)) = by(L.real_le_mul, ipl, u1)
                        s2: 0 <= real_inverse(m) * ((m * b + c) - y) = by(L.real_le_mul, ipl, u2)
                        v1: real_inverse(m) * (y - (m * a + c)) == real_inverse(m) * (y - c) - real_inverse(m) * m * a == t - 1 * a == t - a = by(ring, (td, i), ring)
                        v2: real_inverse(m) * ((m * b + c) - y) == real_inverse(m) * m * b - real_inverse(m) * (y - c) == 1 * b - t == b - t = by(ring, (i, td), ring)
                        t1: a <= t = by(linarith, s1, v1)
                        t2: t <= b = by(linarith, s2, v2)
                        ti: (t in real_closed_interval(a, b)) == (a <= t and t <= b) = L.in_real_closed_interval
                        tt: a <= t and t <= b = L.conjI(t1, t2)
                        tin: t in real_closed_interval(a, b) = by(auto, ti, tt)
                        e4: y == m * t + c = by(auto, e3)
                        al2 = L.conjI(e4, tin)
                        w2: any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = by(witness=t)
                        f3: y in image(lambda x: m * x + c, real_closed_interval(a, b)) = by(auto, im2, w2)
                eqy: (y in image(lambda x: m * x + c, real_closed_interval(a, b))) == (y in real_closed_interval(m * a + c, m * b + c)) = L.iffI
            s1: image(lambda x: m * x + c, real_closed_interval(a, b)) == real_closed_interval(m * a + c, m * b + c) = L.member_ext
            g2: image(lambda x: m * x + c, real_closed_interval(a, b)) == (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c))) = by((s1, r3, r2))
        else:
            mn: m < 0 = by(arith, ~(0 <= m))
            r4: (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c)) == real_closed_interval(m * b + c, m * a + c) = L.if_not_P1
            nm: 0 <= -m = by(linarith, mn)
            nz2: ~(m == 0) = by(arith, mn)
            npos: 0 < -m = by(linarith, mn)
            iq: 0 < real_inverse(-m) = L.real_lt_inv(npos)
            iql: 0 <= real_inverse(-m) = by(linarith, iq)
            mz: ~(-m == 0) = by(arith, mn)
            j: real_inverse(-m) * -m == 1 = by(L.real_mul_linv, mz)
            for y in real:
                im3: (y in image(lambda x: m * x + c, real_closed_interval(a, b))) == any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = L.in_image
                yi3: (y in real_closed_interval(m * b + c, m * a + c)) == (m * b + c <= y and y <= m * a + c) = L.in_real_closed_interval
                if y in image(lambda x: m * x + c, real_closed_interval(a, b)):
                    h3: any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = by(auto, im3)
                    z = choose(h3)
                    z1: y == m * z + c = auto
                    z2: z in real_closed_interval(a, b) = auto
                    qz: a <= z and z <= b = by(L.in_real_closed_interval, z2)
                    qz1: a <= z = L.conjD1(qz)
                    qz2: z <= b = L.conjD2(qz)
                    d3: 0 <= z - a = by(linarith, qz1)
                    d4: 0 <= b - z = by(linarith, qz2)
                    p3: 0 <= -m * (z - a) = by(L.real_le_mul, nm, d3)
                    p4: 0 <= -m * (b - z) = by(L.real_le_mul, nm, d4)
                    n3: -m * (z - a) == (m * a + c) - (m * z + c) = ring
                    n4: -m * (b - z) == (m * z + c) - (m * b + c) = ring
                    l3: m * b + c <= y = by(linarith, z1, p4, n4)
                    l4: y <= m * a + c = by(linarith, z1, p3, n3)
                    l5: m * b + c <= y and y <= m * a + c = L.conjI(l3, l4)
                    f4: y in real_closed_interval(m * b + c, m * a + c) = by(auto, yi3, l5)
                if y in real_closed_interval(m * b + c, m * a + c):
                    k3: m * b + c <= y and y <= m * a + c = by(L.in_real_closed_interval)
                    k4: m * b + c <= y = L.conjD1(k3)
                    k5: y <= m * a + c = L.conjD2(k3)
                    xx3: any(t == real_inverse(-m) * (c - y) for t in real) = by(witness=real_inverse(-m) * (c - y))
                    w5 = choose(xx3)
                    wd: w5 == real_inverse(-m) * (c - y) = auto
                    e5: m * w5 + c == m * (real_inverse(-m) * (c - y)) + c == -(real_inverse(-m) * -m) * (c - y) + c == -1 * (c - y) + c == y = by(wd, ring, j, ring)
                    u3: 0 <= (m * a + c) - y = by(linarith, k5)
                    u4: 0 <= y - (m * b + c) = by(linarith, k4)
                    s3: 0 <= real_inverse(-m) * ((m * a + c) - y) = by(L.real_le_mul, iql, u3)
                    s4: 0 <= real_inverse(-m) * (y - (m * b + c)) = by(L.real_le_mul, iql, u4)
                    v3: real_inverse(-m) * ((m * a + c) - y) == real_inverse(-m) * (c - y) - (real_inverse(-m) * -m) * a == w5 - 1 * a == w5 - a = by(ring, (wd, j), ring)
                    v4: real_inverse(-m) * (y - (m * b + c)) == (real_inverse(-m) * -m) * b - real_inverse(-m) * (c - y) == 1 * b - w5 == b - w5 = by(ring, (j, wd), ring)
                    w1a: a <= w5 = by(linarith, s3, v3)
                    w1b: w5 <= b = by(linarith, s4, v4)
                    wi: (w5 in real_closed_interval(a, b)) == (a <= w5 and w5 <= b) = L.in_real_closed_interval
                    ww: a <= w5 and w5 <= b = L.conjI(w1a, w1b)
                    win: w5 in real_closed_interval(a, b) = by(auto, wi, ww)
                    e6: y == m * w5 + c = by(auto, e5)
                    al3 = L.conjI(e6, win)
                    w6: any(y == m * x + c and x in real_closed_interval(a, b) for x in real) = by(witness=w5)
                    f5: y in image(lambda x: m * x + c, real_closed_interval(a, b)) = by(auto, im3, w6)
                eqy2: (y in image(lambda x: m * x + c, real_closed_interval(a, b))) == (y in real_closed_interval(m * b + c, m * a + c)) = L.iffI
            s5: image(lambda x: m * x + c, real_closed_interval(a, b)) == real_closed_interval(m * b + c, m * a + c) = L.member_ext
            g3: image(lambda x: m * x + c, real_closed_interval(a, b)) == (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + c, m * b + c) if 0 <= m else real_closed_interval(m * b + c, m * a + c))) = by((s5, r4, r2))


@theorem(theory="realderivative")
def image_stretch_real_interval(a: real, b: real, m: real):
    show(image(lambda x: m * x, real_closed_interval(a, b)) == (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a, m * b) if 0 <= m else real_closed_interval(m * b, m * a))))
    h: image(lambda x: m * x + 0, real_closed_interval(a, b)) == (Set[real]() if real_closed_interval(a, b) == Set[real]() else (real_closed_interval(m * a + 0, m * b + 0) if 0 <= m else real_closed_interval(m * b + 0, m * a + 0))) = L.image_affinity_real_interval
    z1: m * a + 0 == m * a = ring
    z2: m * b + 0 == m * b = ring
    for x in real:
        z3: m * x + 0 == m * x = ring
    z4: Fn[real, real](lambda x: m * x + 0) == (lambda x: m * x) = L.extension
    g1: image(lambda x: m * x, real_closed_interval(a, b)) == image(lambda x: m * x + 0, real_closed_interval(a, b)) = by(z4)
    return by(g1, z1, z2, h)


@theorem(theory="realderivative")
def real_closed_interval_translation(a: real, b: real, c: real):
    show(real_closed_interval(c + a, c + b) == image(lambda x: c + x, real_closed_interval(a, b)))
    for y in real:
        im: (y in image(lambda x: c + x, real_closed_interval(a, b))) == any(y == c + x and x in real_closed_interval(a, b) for x in real) = L.in_image
        yi: (y in real_closed_interval(c + a, c + b)) == (c + a <= y and y <= c + b) = L.in_real_closed_interval
        if y in image(lambda x: c + x, real_closed_interval(a, b)):
            h: any(y == c + x and x in real_closed_interval(a, b) for x in real) = by(auto, im)
            x = choose(h)
            h1: y == c + x = auto
            h2: x in real_closed_interval(a, b) = auto
            q: a <= x and x <= b = by(L.in_real_closed_interval, h2)
            q1: a <= x = L.conjD1(q)
            q2: x <= b = L.conjD2(q)
            l1: c + a <= y = by(linarith, h1, q1)
            l2: y <= c + b = by(linarith, h1, q2)
            l: c + a <= y and y <= c + b = L.conjI(l1, l2)
            f1: y in real_closed_interval(c + a, c + b) = by(auto, yi, l)
        if y in real_closed_interval(c + a, c + b):
            k: c + a <= y and y <= c + b = by(L.in_real_closed_interval)
            k1: c + a <= y = L.conjD1(k)
            k2: y <= c + b = L.conjD2(k)
            a1: a <= y - c = by(linarith, k1)
            a2: y - c <= b = by(linarith, k2)
            ti: (y - c in real_closed_interval(a, b)) == (a <= y - c and y - c <= b) = L.in_real_closed_interval
            tt: a <= y - c and y - c <= b = L.conjI(a1, a2)
            tin: y - c in real_closed_interval(a, b) = by(auto, ti, tt)
            e: y == c + (y - c) = by(ring)
            al = L.conjI(e, tin)
            w: any(y == c + x and x in real_closed_interval(a, b) for x in real) = by(witness=y - c)
            f2: y in image(lambda x: c + x, real_closed_interval(a, b)) = by(auto, im, w)
        eqy: (y in real_closed_interval(c + a, c + b)) == (y in image(lambda x: c + x, real_closed_interval(a, b))) = L.iffI
    return L.member_ext


@theorem(theory="realderivative")
def real_open_interval_translation(a: real, b: real, c: real):
    show(real_open_interval(c + a, c + b) == image(lambda x: c + x, real_open_interval(a, b)))
    for y in real:
        im: (y in image(lambda x: c + x, real_open_interval(a, b))) == any(y == c + x and x in real_open_interval(a, b) for x in real) = L.in_image
        yi: (y in real_open_interval(c + a, c + b)) == (c + a < y and y < c + b) = L.in_real_open_interval
        if y in image(lambda x: c + x, real_open_interval(a, b)):
            h: any(y == c + x and x in real_open_interval(a, b) for x in real) = by(auto, im)
            x = choose(h)
            h1: y == c + x = auto
            h2: x in real_open_interval(a, b) = auto
            q: a < x and x < b = by(L.in_real_open_interval, h2)
            q1: a < x = L.conjD1(q)
            q2: x < b = L.conjD2(q)
            l1: c + a < y = by(linarith, h1, q1)
            l2: y < c + b = by(linarith, h1, q2)
            l: c + a < y and y < c + b = L.conjI(l1, l2)
            f1: y in real_open_interval(c + a, c + b) = by(auto, yi, l)
        if y in real_open_interval(c + a, c + b):
            k: c + a < y and y < c + b = by(L.in_real_open_interval)
            k1: c + a < y = L.conjD1(k)
            k2: y < c + b = L.conjD2(k)
            a1: a < y - c = by(linarith, k1)
            a2: y - c < b = by(linarith, k2)
            ti: (y - c in real_open_interval(a, b)) == (a < y - c and y - c < b) = L.in_real_open_interval
            tt: a < y - c and y - c < b = L.conjI(a1, a2)
            tin: y - c in real_open_interval(a, b) = by(auto, ti, tt)
            e: y == c + (y - c) = by(ring)
            al = L.conjI(e, tin)
            w: any(y == c + x and x in real_open_interval(a, b) for x in real) = by(witness=y - c)
            f2: y in image(lambda x: c + x, real_open_interval(a, b)) = by(auto, im, w)
        eqy: (y in real_open_interval(c + a, c + b)) == (y in image(lambda x: c + x, real_open_interval(a, b))) = L.iffI
    return L.member_ext


# ---------------------------------------------------------------------------
# Square roots, limits of sequences, fractional part, polynomials, extrema
# ---------------------------------------------------------------------------

@theorem(theory="realderivative")
def real_continuous_transform_withinreal_set_imp(f: Fn[real, real], s: Set[real], t: Set[real], a: real):
    given(h=eventually(lambda x: implies(x in t, x in s), atreal(a)), hc=real_continuous(f, within(atreal(a), s)))
    show(real_continuous(f, within(atreal(a), t)))
    ev: any(0 < d and all(implies(0 < abs(x - a), implies(abs(x - a) < d, implies(x in t, x in s))) for x in real) for d in real) = by(L.eventually_atreal, h)
    d1 = choose(ev)
    d10: 0 < d1 = auto
    d1h: all(implies(0 < abs(x - a), implies(abs(x - a) < d1, implies(x in t, x in s))) for x in real) = auto
    tl: tendsto_real(f, f(a), within(atreal(a), s)) = by(L.real_continuous_withinreal, hc)
    lim: all(implies(0 < e, any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - f(a)) < e))) for x in real) for d in real)) for e in real) = by(L.reallim_withinreal, tl)
    for e in real:
        if 0 < e:
            ex: any(0 < d and all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - f(a)) < e))) for x in real) for d in real) = lim
            d2 = choose(ex)
            d20: 0 < d2 = auto
            d2h: all(implies(x in s, implies(0 < abs(x - a), implies(abs(x - a) < d2, abs(f(x) - f(a)) < e))) for x in real) = auto
            mn: any(0 < m and (m < d1 and m < d2) for m in real) = by(L.real_down2, d10)
            m = choose(mn)
            m0: 0 < m = auto
            m1: m < d1 = auto
            m2: m < d2 = auto
            for x in real:
                if x in t:
                    if 0 < abs(x - a):
                        if abs(x - a) < m:
                            l1: abs(x - a) < d1 = by(linarith, abs(x - a) < m, m1)
                            l2: abs(x - a) < d2 = by(linarith, abs(x - a) < m, m2)
                            xs: x in s = d1h
                            r: abs(f(x) - f(a)) < e = d2h
            al: 0 < m and all(implies(x in t, implies(0 < abs(x - a), implies(abs(x - a) < m, abs(f(x) - f(a)) < e))) for x in real) = auto
            w: any(0 < d and all(implies(x in t, implies(0 < abs(x - a), implies(abs(x - a) < d, abs(f(x) - f(a)) < e))) for x in real) for d in real) = by(witness=m)
    tl2: tendsto_real(f, f(a), within(atreal(a), t)) = by(L.reallim_withinreal)
    return by(L.real_continuous_withinreal, tl2)


@theorem(theory="realderivative")
def real_differentiable_on_sqrt(s: Set[real]):
    given(h=all(implies(x in s, 0 < x) for x in real))
    show(real_differentiable_on(sqrt, s))
    for x in real:
        if x in s:
            p: 0 < x = h
            d: has_real_derivative(sqrt, real_inverse(2 * sqrt(x)), atreal(x)) = L.has_real_derivative_sqrt(p)
            dw: has_real_derivative(sqrt, real_inverse(2 * sqrt(x)), within(atreal(x), s)) = L.has_real_derivative_atreal_within(d)
            r: any(has_real_derivative(sqrt, f1, within(atreal(x), s)) for f1 in real) = by(witness=real_inverse(2 * sqrt(x)))
    return by(L.real_differentiable_on_def)


@theorem(theory="realderivative")
def real_continuous_atreal_sqrt_all(y: real):
    show(real_continuous(sqrt, atreal(y)))
    if 0 < y:
        r1: real_continuous(sqrt, atreal(y)) = L.real_continuous_at_sqrt
    else:
        for e in real:
            if 0 < e:
                if y == 0:
                    e2: 0 < power(e, 2) = L.real_pow_lt
                    for x in real:
                        if 0 < abs(x - y):
                            if abs(x - y) < power(e, 2):
                                ax: abs(x) < power(e, 2) = by(arith, abs(x - y) < power(e, 2), y == 0)
                                sq: power(sqrt(x), 2) == abs(x) = L.sqrt_works_gen_2
                                sa: power(abs(sqrt(x)), 2) == abs(power(sqrt(x), 2)) == abs(abs(x)) == abs(x) = by(L.real_abs_pow, sq, L.real_abs_abs)
                                if ~(abs(sqrt(x)) < e):
                                    le: e <= abs(sqrt(x)) = by(arith, ~(abs(sqrt(x)) < e))
                                    e0: 0 <= e = by(linarith, 0 < e)
                                    pl: power(e, 2) <= power(abs(sqrt(x)), 2) = by(L.real_pow_le2, e0, le)
                                    bad: False = by(arith, pl, sa, ax)
                                lt: abs(sqrt(x)) < e = auto
                                s0: sqrt(y) == sqrt(0) == 0 = by(y == 0, L.sqrt_0)
                                g: abs(sqrt(x) - sqrt(y)) < e = by(arith, lt, s0)
                    al: 0 < power(e, 2) and all(implies(0 < abs(x - y), implies(abs(x - y) < power(e, 2), abs(sqrt(x) - sqrt(y)) < e)) for x in real) = auto
                    w: any(0 < d and all(implies(0 < abs(x - y), implies(abs(x - y) < d, abs(sqrt(x) - sqrt(y)) < e)) for x in real) for d in real) = by(witness=power(e, 2))
                else:
                    ny: 0 < -y = by(arith, ~(0 < y), ~(y == 0))
                    cn: real_continuous(sqrt, atreal(-y)) = L.real_continuous_at_sqrt(ny)
                    tl: tendsto_real(sqrt, sqrt(-y), atreal(-y)) = by(L.real_continuous_atreal, cn)
                    lim: all(implies(0 < k, any(0 < d and all(implies(0 < abs(x - -y), implies(abs(x - -y) < d, abs(sqrt(x) - sqrt(-y)) < k)) for x in real) for d in real)) for k in real) = by(L.reallim_atreal, tl)
                    ex: any(0 < d and all(implies(0 < abs(x - -y), implies(abs(x - -y) < d, abs(sqrt(x) - sqrt(-y)) < e)) for x in real) for d in real) = lim
                    d = choose(ex)
                    d0: 0 < d = auto
                    dh: all(implies(0 < abs(x - -y), implies(abs(x - -y) < d, abs(sqrt(x) - sqrt(-y)) < e)) for x in real) = auto
                    for x in real:
                        if 0 < abs(x - y):
                            if abs(x - y) < d:
                                a1: 0 < abs(-x - -y) = by(arith, 0 < abs(x - y))
                                a2: abs(-x - -y) < d = by(arith, abs(x - y) < d)
                                r: abs(sqrt(-x) - sqrt(-y)) < e = dh
                                n1: sqrt(-x) == -sqrt(x) = L.sqrt_neg
                                n2: sqrt(-y) == -sqrt(y) = L.sqrt_neg
                                g2: abs(sqrt(x) - sqrt(y)) < e = by(arith, r, n1, n2)
                    al2: 0 < d and all(implies(0 < abs(x - y), implies(abs(x - y) < d, abs(sqrt(x) - sqrt(y)) < e)) for x in real) = auto
                    w2: any(0 < d0 and all(implies(0 < abs(x - y), implies(abs(x - y) < d0, abs(sqrt(x) - sqrt(y)) < e)) for x in real) for d0 in real) = by(witness=d)
        tl3: tendsto_real(sqrt, sqrt(y), atreal(y)) = by(L.reallim_atreal)
        r2: real_continuous(sqrt, atreal(y)) = by(L.real_continuous_atreal, tl3)


@theorem(theory="realderivative")
def reallim_1_over_n_offset(a: real):
    show(tendsto_real(lambda n: real_inverse(real(n) + a), 0, sequentially))
    for e in real:
        if 0 < e:
            ie: 0 < real_inverse(e) = L.real_lt_inv
            ar: any(real_inverse(e) + abs(a) + 1 <= real(n) for n in nat) = L.real_arch_simple
            N = choose(ar)
            Nh: real_inverse(e) + abs(a) + 1 <= real(N) = auto
            for n in nat:
                if N <= n:
                    le: real(N) <= real(n) = by(L.real_of_nat_le)
                    big: real_inverse(e) + 1 <= real(n) + a = by(arith, le, Nh)
                    pos: 0 < real(n) + a = by(linarith, big, ie)
                    ip: 0 < real_inverse(real(n) + a) = L.real_lt_inv(pos)
                    ei: real_inverse(e) <= real(n) + a = by(linarith, big)
                    le2: real_inverse(real(n) + a) <= real_inverse(real_inverse(e)) = by(L.real_le_inv2, ie, ei)
                    ii: real_inverse(real_inverse(e)) == e = L.real_inv_inv
                    if real_inverse(real(n) + a) == e:
                        eq: real_inverse(real(n) + a) == e
                        inv2: real(n) + a == real_inverse(real_inverse(real(n) + a)) == real_inverse(e) = by(L.real_inv_inv, eq)
                        bad: False = by(arith, inv2, big)
                    ne: ~(real_inverse(real(n) + a) == e) = L.negI
                    lt: real_inverse(real(n) + a) < e = by(arith, le2, ii, ne)
                    g: abs(real_inverse(real(n) + a) - 0) < e = by(arith, lt, ip)
            al: all(implies(N <= n, abs(real_inverse(real(n) + a) - 0) < e) for n in nat) = auto
            w: any(all(implies(M <= n, abs(real_inverse(real(n) + a) - 0) < e) for n in nat) for M in nat) = by(witness=N)
    return by(L.reallim_sequentially)


@theorem(theory="realderivative")
def reallim_1_over_pow(k: nat):
    given(h=1 <= k)
    show(tendsto_real(lambda n: real_inverse(power(real(n), k)), 0, sequentially))
    base: tendsto_real(lambda n: real_inverse(real(n)), 0, sequentially) = L.reallim_1_over_n
    for n in nat:
        if n == 0:
            z: real(n) == 0 = by(auto, n == 0)
            kn: ~(k == 0) = by(arith, h)
            pz: power(real(n), k) == 0 = by(L.real_pow_eq_0, z, kn)
            i0: real_inverse(power(real(n), k)) == real_inverse(0) == 0 = by(pz, L.real_inv_0)
            i1: real_inverse(real(n)) == real_inverse(0) == 0 = by(z, L.real_inv_0)
            r0: abs(real_inverse(power(real(n), k))) <= real_inverse(real(n)) = by(arith, i0, i1)
        else:
            n1: 1 <= n = by(arith, ~(n == 0))
            ex: any(n == Suc(j) for j in nat) = by(witness=n - 1)
            j = choose(ex)
            jd: n == Suc(j) = auto
            r1: real(Suc(j)) == real(j) + 1 = by(L.real_of_nat_suc)
            jz: 0 <= real(j) = by(auto)
            rn: real(n) == real(Suc(j)) = by(jd)
            rn1: 1 <= real(n) = by(arith, rn, r1, jz)
            pm: power(real(n), 1) <= power(real(n), k) = by(L.real_pow_mono, rn1, h)
            p1: power(real(n), 1) == real(n) = L.real_pow_1
            le: real(n) <= power(real(n), k) = by(arith, pm, p1)
            pos: 0 < real(n) = by(linarith, rn1)
            inv: real_inverse(power(real(n), k)) <= real_inverse(real(n)) = by(L.real_le_inv2, pos, le)
            pp: 0 < power(real(n), k) = L.real_pow_lt(pos)
            ip: 0 < real_inverse(power(real(n), k)) = L.real_lt_inv(pp)
            r1: abs(real_inverse(power(real(n), k))) <= real_inverse(real(n)) = by(arith, inv, ip)
    al: all(abs(real_inverse(power(real(n), k))) <= real_inverse(real(n)) for n in nat) = auto
    ev: eventually(lambda n: abs(real_inverse(power(real(n), k))) <= real_inverse(real(n)), sequentially) = L.always_eventually
    return L.reallim_null_comparison(ev, base)


@theorem(theory="realderivative")
def reallim_pown(x: real):
    given(h=abs(x) < 1)
    show(tendsto_real(lambda n: power(x, n), 0, sequentially))
    for e in real:
        if 0 < e:
            ar: any(power(abs(x), n) < e for n in nat) = by(L.real_arch_pow_inv, h)
            N = choose(ar)
            Nh: power(abs(x), N) < e = auto
            for n in nat:
                if N <= n:
                    ax: 0 <= abs(x) = by(auto)
                    ax1: abs(x) <= 1 = by(linarith, h)
                    mono: power(abs(x), n) <= power(abs(x), N) = by(L.real_pow_mono_inv, ax, ax1)
                    ab: abs(power(x, n)) == power(abs(x), n) = L.real_abs_pow
                    g: abs(power(x, n) - 0) < e = by(arith, mono, ab, Nh)
            al: all(implies(N <= n, abs(power(x, n) - 0) < e) for n in nat) = auto
            w: any(all(implies(M <= n, abs(power(x, n) - 0) < e) for n in nat) for M in nat) = by(witness=N)
    return by(L.reallim_sequentially)


@theorem(theory="realderivative")
def reallim_null_pow_eq(f: Fn[a, real], n: nat, net: "'a net"):
    given(hn=~(n == 0))
    show(tendsto_real(lambda x: power(f(x), n), 0, net) == tendsto_real(f, 0, net))
    if tendsto_real(lambda x: power(f(x), n), 0, net):
        d: all(implies(0 < e, eventually(lambda x: abs(power(f(x), n) - 0) < e, net)) for e in real) = by(L.tendsto_real_def)
        for e in real:
            if 0 < e:
                en: 0 < power(e, n) = L.real_pow_lt
                ev: eventually(lambda x: abs(power(f(x), n) - 0) < power(e, n), net) = d
                for x in a:
                    if abs(power(f(x), n) - 0) < power(e, n):
                        if ~(abs(f(x) - 0) < e):
                            le: e <= abs(f(x)) = by(arith, ~(abs(f(x) - 0) < e))
                            e0: 0 <= e = by(linarith, 0 < e)
                            pl: power(e, n) <= power(abs(f(x)), n) = by(L.real_pow_le2, e0, le)
                            ab: abs(power(f(x), n)) == power(abs(f(x)), n) = L.real_abs_pow
                            bad: False = by(arith, pl, ab, abs(power(f(x), n) - 0) < power(e, n))
                        r: abs(f(x) - 0) < e = auto
                al: all(implies(abs(power(f(x), n) - 0) < power(e, n), abs(f(x) - 0) < e) for x in a) = auto
                ev2: eventually(lambda x: abs(f(x) - 0) < e, net) = L.eventually_mono(al, ev)
        r1: tendsto_real(f, 0, net) = by(L.tendsto_real_def)
    if tendsto_real(f, 0, net):
        t0: tendsto_real(f, 0, net)
        r2: tendsto_real(lambda x: power(f(x), n), 0, net) = by(L.reallim_null_pow, t0, hn)
    return L.iffI


@theorem(theory="realderivative")
def has_real_derivative_frac(x: real):
    given(h=~(integer(x)))
    show(has_real_derivative(frac, 1, atreal(x)))
    f1: integer(floor(x)) = L.floor_frac_1
    f2: x == floor(x) + frac(x) = L.floor_frac_4
    f3: 0 < frac(x) = by(L.real_frac_pos_lt, h)
    f4: frac(x) < 1 = L.floor_frac_3
    pos: 0 < 1 - frac(x) = by(linarith, f4)
    mn: any(0 < m and (m < frac(x) and m < 1 - frac(x)) for m in real) = by(L.real_down2, f3)
    d = choose(mn)
    d0: 0 < d = auto
    d1: d < frac(x) = auto
    d2: d < 1 - frac(x) = auto
    i1: has_real_derivative(lambda y: y, 1, atreal(x)) = L.has_real_derivative_id
    i2: has_real_derivative(lambda y: floor(x), 0, atreal(x)) = L.has_real_derivative_const
    i3: has_real_derivative(lambda y: y - floor(x), 1 - 0, atreal(x)) = L.has_real_derivative_sub(i1, i2)
    one: 1 - 0 == real(1) = by(arith)
    i4: has_real_derivative(lambda y: y - floor(x), 1, atreal(x)) = by(one, i3)
    for y in real:
        if abs(y - x) < d:
            lo: floor(x) <= y = by(arith, abs(y - x) < d, d1, f2)
            hi: y < floor(x) + 1 = by(arith, abs(y - x) < d, d2, f2)
            cj: integer(floor(x)) and (floor(x) <= y and y < floor(x) + 1) = L.conjI(f1, L.conjI(lo, hi))
            fy: floor(y) == floor(x) = by(L.floor_unique, cj)
            fr: frac(y) == y - floor(y) = L.frac_floor
            e: y - floor(x) == frac(y) = by(fr, fy)
    al: all(implies(abs(y - x) < d, y - floor(x) == frac(y)) for y in real) = auto
    return L.has_real_derivative_transform_atreal(d0, al, i4)


@theorem(theory="realderivative")
def real_differentiable_frac(x: real):
    given(h=~(integer(x)))
    show(real_differentiable(frac, atreal(x)))
    d: has_real_derivative(frac, 1, atreal(x)) = L.has_real_derivative_frac(h)
    e: any(has_real_derivative(frac, f1, atreal(x)) for f1 in real) = by(witness=1)
    return by(L.real_differentiable_def, e)


@theorem(theory="realderivative")
def real_differentiable_polynomial_function_atreal(p: Fn[real, real], x: real):
    given(h=polynomial_function(p))
    show(real_differentiable(p, atreal(x)))
    ex: any(any(all(p(y) == sum(nat_interval(0, m), lambda i: c(i) * power(y, i)) for y in real) for c in Fn[nat, real]) for m in nat) = by(L.polynomial_function_def, h)
    m = choose(ex)
    ex2: any(all(p(y) == sum(nat_interval(0, m), lambda i: c(i) * power(y, i)) for y in real) for c in Fn[nat, real]) = auto
    c = choose(ex2)
    ch: all(p(y) == sum(nat_interval(0, m), lambda i: c(i) * power(y, i)) for y in real) = auto
    fin: finite(nat_interval(0, m)) = L.finite_natseg
    for i in nat:
        if i in nat_interval(0, m):
            d1: has_real_derivative(lambda y: y, 1, atreal(x)) = L.has_real_derivative_id
            d2: has_real_derivative(lambda y: power(y, i), real(i) * power(x, i - 1) * 1, atreal(x)) = L.has_real_derivative_pow_atreal(d1)
            d3: has_real_derivative(lambda y: c(i) * power(y, i), c(i) * (real(i) * power(x, i - 1) * 1), atreal(x)) = L.has_real_derivative_lmul_atreal(d2)
    each: all(implies(i in nat_interval(0, m), has_real_derivative(lambda y: c(i) * power(y, i), c(i) * (real(i) * power(x, i - 1) * 1), atreal(x))) for i in nat) = auto
    s: has_real_derivative(lambda y: sum(nat_interval(0, m), lambda i: c(i) * power(y, i)), sum(nat_interval(0, m), lambda i: c(i) * (real(i) * power(x, i - 1) * 1)), atreal(x)) = L.has_real_derivative_sum(fin, each)
    pe: p == (lambda y: sum(nat_interval(0, m), lambda i: c(i) * power(y, i))) = L.extension
    s2: has_real_derivative(p, sum(nat_interval(0, m), lambda i: c(i) * (real(i) * power(x, i - 1) * 1)), atreal(x)) = by(pe, s)
    e: any(has_real_derivative(p, f1, atreal(x)) for f1 in real) = by(witness=sum(nat_interval(0, m), lambda i: c(i) * (real(i) * power(x, i - 1) * 1)))
    return by(L.real_differentiable_def, e)


@theorem(theory="realderivative")
def real_differentiable_polynomial_function_within(p: Fn[real, real], s: Set[real], x: real):
    given(h=polynomial_function(p))
    show(real_differentiable(p, within(atreal(x), s)))
    d: real_differentiable(p, atreal(x)) = L.real_differentiable_polynomial_function_atreal(h)
    return L.real_differentiable_atreal_within(d)


@theorem(theory="realderivative")
def real_differentiable_on_polynomial_function(p: Fn[real, real], s: Set[real]):
    given(h=polynomial_function(p))
    show(real_differentiable_on(p, s))
    for x in real:
        if x in s:
            d: real_differentiable(p, within(atreal(x), s)) = L.real_differentiable_polynomial_function_within(h)
    al: all(implies(x in s, real_differentiable(p, within(atreal(x), s))) for x in real) = auto
    return by(L.real_differentiable_on_differentiable, al)


@theorem(theory="realderivative")
def real_continuous_polynomial_function_atreal(p: Fn[real, real], x: real):
    given(h=polynomial_function(p))
    show(real_continuous(p, atreal(x)))
    d: real_differentiable(p, atreal(x)) = L.real_differentiable_polynomial_function_atreal(h)
    return L.real_differentiable_imp_continuous_atreal(d)


@theorem(theory="realderivative")
def real_continuous_polynomial_function_within(p: Fn[real, real], s: Set[real], x: real):
    given(h=polynomial_function(p))
    show(real_continuous(p, within(atreal(x), s)))
    d: real_differentiable(p, within(atreal(x), s)) = L.real_differentiable_polynomial_function_within(h)
    return L.real_differentiable_imp_continuous_withinreal(d)


@theorem(theory="realderivative")
def real_continuous_on_polynomial_function(p: Fn[real, real], s: Set[real]):
    given(h=polynomial_function(p))
    show(real_continuous_on(p, s))
    d: real_differentiable_on(p, s) = L.real_differentiable_on_polynomial_function(h)
    return L.real_differentiable_on_imp_real_continuous_on(d)


@theorem(theory="realderivative")
def is_realinterval_continuous_image(f: Fn[real, real], s: Set[real]):
    given(hc=real_continuous_on(f, s), hi=is_realinterval(s))
    show(is_realinterval(image(f, s)))
    dd: all(all(all(implies(a in s, implies(b in s, implies(a <= c, implies(c <= b, c in s)))) for c in real) for b in real) for a in real) = by(L.is_realinterval_def, hi)
    for a in real:
        for b in real:
            for c in real:
                if a in image(f, s):
                    if b in image(f, s):
                        if a <= c:
                            if c <= b:
                                ea: any(a == f(x) and x in s for x in real) = by(L.in_image)
                                p = choose(ea)
                                pa: a == f(p) = auto
                                ps: p in s = auto
                                eb: any(b == f(x) and x in s for x in real) = by(L.in_image)
                                q = choose(eb)
                                qb: b == f(q) = auto
                                qs: q in s = auto
                                if p <= q:
                                    for t in real:
                                        if t in real_closed_interval(p, q):
                                            k: p <= t and t <= q = by(L.in_real_closed_interval)
                                            k1: p <= t = L.conjD1(k)
                                            k2: t <= q = L.conjD2(k)
                                            ts: t in s = dd
                                    sb: real_closed_interval(p, q) <= s = L.subsetI
                                    cn: real_continuous_on(f, real_closed_interval(p, q)) = L.real_continuous_on_subset(hc, sb)
                                    l1: f(p) <= c = by(arith, pa, a <= c)
                                    l2: c <= f(q) = by(arith, qb, c <= b)
                                    iv: any(x in real_closed_interval(p, q) and f(x) == c for x in real) = by(L.real_ivt_increasing, p <= q, cn, l1, l2)
                                    z = choose(iv)
                                    zi: z in real_closed_interval(p, q) = auto
                                    zc: f(z) == c = auto
                                    zs: z in s = L.subsetE(sb)
                                    cz: c == f(z) and z in s = by(auto, zc, zs)
                                    w: any(c == f(x) and x in s for x in real) = by(witness=z)
                                    r1: c in image(f, s) = by(L.in_image, w)
                                else:
                                    qp: q <= p = by(arith, ~(p <= q))
                                    for t in real:
                                        if t in real_closed_interval(q, p):
                                            k3: q <= t and t <= p = by(L.in_real_closed_interval)
                                            k4: q <= t = L.conjD1(k3)
                                            k5: t <= p = L.conjD2(k3)
                                            ts2: t in s = dd
                                    sb2: real_closed_interval(q, p) <= s = L.subsetI
                                    cn2: real_continuous_on(f, real_closed_interval(q, p)) = L.real_continuous_on_subset(hc, sb2)
                                    l3: f(p) <= c = by(arith, pa, a <= c)
                                    l4: c <= f(q) = by(arith, qb, c <= b)
                                    iv2: any(x in real_closed_interval(q, p) and f(x) == c for x in real) = by(L.real_ivt_decreasing, qp, cn2, l3, l4)
                                    z2 = choose(iv2)
                                    zi2: z2 in real_closed_interval(q, p) = auto
                                    zc2: f(z2) == c = auto
                                    zs2: z2 in s = L.subsetE(sb2)
                                    cz2: c == f(z2) and z2 in s = by(auto, zc2, zs2)
                                    w3: any(c == f(x) and x in s for x in real) = by(witness=z2)
                                    r2: c in image(f, s) = by(L.in_image, w3)
    return by(L.is_realinterval_def)


@theorem(theory="realderivative")
def real_derivative_neg_left_maximum(a: real, b: real, e: real, f: Fn[real, real], f1: real):
    given(hab=a < b, he=0 < e, hd=has_real_derivative(f, f1, within(atreal(a), real_closed_interval(a, b))), hm=all(implies(x in real_closed_interval(a, b) and abs(x - a) < e, f(x) <= f(a)) for x in real))
    show(f1 <= 0)
    n: has_real_derivative(lambda x: -f(x), -f1, within(atreal(a), real_closed_interval(a, b))) = L.has_real_derivative_neg(hd)
    for x in real:
        if x in real_closed_interval(a, b) and abs(x - a) < e:
            le: f(x) <= f(a) = hm
            r: -f(a) <= -f(x) = by(linarith, le)
    al: all(implies(x in real_closed_interval(a, b) and abs(x - a) < e, -f(a) <= -f(x)) for x in real) = auto
    r2: 0 <= -f1 = L.real_derivative_pos_left_minimum(hab, he, n, al)
    return by(linarith, r2)


@theorem(theory="realderivative")
def real_derivative_pos_right_maximum(a: real, b: real, e: real, f: Fn[real, real], f1: real):
    given(hab=a < b, he=0 < e, hd=has_real_derivative(f, f1, within(atreal(b), real_closed_interval(a, b))), hm=all(implies(x in real_closed_interval(a, b) and abs(x - b) < e, f(x) <= f(b)) for x in real))
    show(0 <= f1)
    n: has_real_derivative(lambda x: -f(x), -f1, within(atreal(b), real_closed_interval(a, b))) = L.has_real_derivative_neg(hd)
    for x in real:
        if x in real_closed_interval(a, b) and abs(x - b) < e:
            le: f(x) <= f(b) = hm
            r: -f(b) <= -f(x) = by(linarith, le)
    al: all(implies(x in real_closed_interval(a, b) and abs(x - b) < e, -f(b) <= -f(x)) for x in real) = auto
    r2: -f1 <= 0 = L.real_derivative_neg_right_minimum(hab, he, n, al)
    return by(linarith, r2)


NEW += [
    ("real_continuous_within_sqrt", {
        "name": "real_continuous_atreal_sqrt_all", "ty": "thm", "vars": {"y": "real"},
        "prop": "real_continuous sqrt (atreal y)"}),
]


@theorem(theory="realderivative")
def real_continuous_withinreal_sqrt_compose(f: Fn[real, real], s: Set[real], x: real):
    given(h=real_continuous(f, within(atreal(x), s)))
    show(real_continuous(lambda x1: sqrt(f(x1)), within(atreal(x), s)))
    g: real_continuous(sqrt, atreal(f(x))) = L.real_continuous_atreal_sqrt_all
    gw: real_continuous(sqrt, within(atreal(f(x)), image(f, s))) = L.real_continuous_atreal_withinreal(g)
    return L.real_continuous_withinreal_compose(h, gw)


@theorem(theory="realderivative")
def real_continuous_atreal_sqrt_compose(f: Fn[real, real], s: Set[real], x: real):
    given(h=real_continuous(f, atreal(x)))
    show(real_continuous(lambda x1: sqrt(f(x1)), atreal(x)))
    g: real_continuous(sqrt, atreal(f(x))) = L.real_continuous_atreal_sqrt_all
    return L.real_continuous_atreal_compose(h, g)
