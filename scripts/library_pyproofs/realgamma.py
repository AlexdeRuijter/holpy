# ruff: noqa: F821, F841
"""Proofs of ``realgamma`` theorems: the Gaussian integral.

``gaussian_has_real_integral`` follows from Euler's integral for ``gamma (1 / 2)`` with the
substitution ``t = x * x`` on each side of 0. The helpers do the steps on bounded intervals."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = [
    ("wallis", {
     "name": "gaussian_subst_value", "ty": "thm",
     "vars": {"x": "real"},
     "prop": "0 < x ⟶ (x * x) ^ (1 / 2 - 1) / exp (x * x) * (2 * x) = 2 * exp (-(x * x))"}),
    ("gaussian_subst_value", {
     "name": "has_real_integral_square_subst", "ty": "thm",
     "vars": {"b": "real", "f": "real ⇒ real"},
     "prop": "0 ≤ b ⟶ real_integrable_on f (real_closed_interval 0 (b * b)) ⟶ (∀x. 0 < x ⟶ "
             "real_continuous f (within (atreal x) (real_closed_interval 0 (b * b)))) ⟶ "
             "has_real_integral (λx. f (x * x) * (2 * x)) (real_integral (real_closed_interval 0 (b * "
             "b)) f) (real_closed_interval 0 b)"}),
    ("has_real_integral_square_subst", {
     "name": "gaussian_half", "ty": "thm",
     "vars": {"b": "real"},
     "prop": "0 ≤ b ⟶ has_real_integral (λx. exp (-(x * x))) (1 / 2 * real_integral "
             "(real_closed_interval 0 (b * b)) (λt. t ^ (1 / 2 - 1) / exp t)) (real_closed_interval 0 "
             "b)"}),
    ("gaussian_half", {
     "name": "gaussian_restrict", "ty": "thm",
     "vars": {"c": "real"},
     "prop": "0 ≤ c ⟶ real_integral (real_closed_interval (-c) c) (λt. if t ∈ {t. 0 ≤ t} then t ^ (1 "
             "/ 2 - 1) / exp t else 0) = real_integral (real_closed_interval 0 (c)) (λt. t ^ (1 / 2 - "
             "1) / exp t)"}),
    ("gaussian_restrict", {
     "name": "gaussian_interval", "ty": "thm",
     "vars": {"a": "real", "b": "real"},
     "prop": "a ≤ 0 ⟶ 0 ≤ b ⟶ has_real_integral (λx. exp (-(x ^ (2::nat)))) (1 / 2 * real_integral "
             "(real_closed_interval 0 (-a * -a)) (λt. t ^ (1 / 2 - 1) / exp t) + 1 / 2 * "
             "real_integral (real_closed_interval 0 (b * b)) (λt. t ^ (1 / 2 - 1) / exp t)) "
             "(real_closed_interval a b)"}),
    ("gaussian_interval", {
     "name": "abs_average_lt", "ty": "thm",
     "vars": {"e": "real", "s": "real", "x": "real", "y": "real"},
     "prop": "abs (x - s) < e ⟶ abs (y - s) < e ⟶ abs (1 / 2 * x + 1 / 2 * y - s) < e"}),
    ("abs_average_lt", {
     "name": "euler_half_tail", "ty": "thm",
     "vars": {"e": "real"},
     "prop": "0 < e ⟶ (∃B. 0 < B ∧ (∀c. B ≤ c ⟶ abs (real_integral (real_closed_interval 0 (c)) (λt. "
             "t ^ (1 / 2 - 1) / exp t) - sqrt pi) < e))"}),
    ("euler_half_tail", {
     "name": "gaussian_on_total", "ty": "thm",
     "vars": {"U": "real set"},
     "prop": "(∀x. x ∈ U) ⟶ has_real_integral (λx. exp (-(x ^ (2::nat)))) (sqrt pi) U"}),
]


@theorem(theory="realgamma")
def gaussian_subst_value(x: real):
    given(hx=0 < x)
    show(power(x * x, 1 / 2 - 1) / exp(x * x) * (2 * x) == 2 * exp(-(x * x)))
    p: 0 < x * x = L.real_lt_mul
    xx: x * x == exp(log(x * x)) = L.exp_log
    l: log(x * x) == log(x) + log(x) = L.log_mul
    tw: 2 * (1 / 2) == real(1) = linarith
    for h in real:
        g: (log(x) + log(x)) * (h - 1) == log(x) * (2 * h) - (log(x) + log(x)) = ring
    a1: (log(x) + log(x)) * (1 / 2 - 1) == log(x) * (2 * (1 / 2)) - (log(x) + log(x)) = g
    a2: log(x) * real(1) - (log(x) + log(x)) == -log(x) = linarith
    a: (log(x) + log(x)) * (1 / 2 - 1) == log(x) * (2 * (1 / 2)) - (log(x) + log(x)) == log(x) * real(1) - (log(x) + log(x)) == -log(x) = by(a1, tw, a2)
    e: exp(-log(x)) == real_inverse(exp(log(x))) == real_inverse(x) = by(L.real_exp_neg, L.exp_log)
    q0: power(exp(log(x * x)), 1 / 2 - 1) == exp(log(x * x) * (1 / 2 - 1)) = L.rpow_exp
    q: power(x * x, 1 / 2 - 1) == exp(log(x * x) * (1 / 2 - 1)) == exp((log(x) + log(x)) * (1 / 2 - 1)) == exp(-log(x)) == real_inverse(x) = by((L.exp_log, q0), l, a, e)
    n: exp(-(x * x)) == real_inverse(exp(x * x)) = L.real_exp_neg
    nz: ~(x == 0) = by(arith, hx)
    c: real_inverse(x) * x == 1 = L.real_mul_linv
    r1: power(x * x, 1 / 2 - 1) / exp(x * x) * (2 * x) == real_inverse(x) / exp(x * x) * (2 * x) == real_inverse(x) * real_inverse(exp(x * x)) * (2 * x) = by(q, L.real_divide_def)
    r2: real_inverse(x) * real_inverse(exp(x * x)) * (2 * x) == (real_inverse(x) * x) * (2 * real_inverse(exp(x * x))) = ring
    r3: (real_inverse(x) * x) * (2 * real_inverse(exp(x * x))) == 1 * (2 * real_inverse(exp(x * x))) == 2 * real_inverse(exp(x * x)) == 2 * exp(-(x * x)) = by(c, L.real_mul_lid, n)
    fin: power(x * x, 1 / 2 - 1) / exp(x * x) * (2 * x) == real_inverse(x) * real_inverse(exp(x * x)) * (2 * x) == (real_inverse(x) * x) * (2 * real_inverse(exp(x * x))) == 2 * exp(-(x * x)) = by(r1, r2, r3)
    return fin


@theorem(theory="realgamma")
def has_real_integral_square_subst(b: real, f: Fn[real, real]):
    given(hb=0 <= b, fc=real_integrable_on(f, real_closed_interval(0, b * b)), hf=all(implies(0 < x, real_continuous(f, within(atreal(x), real_closed_interval(0, b * b)))) for x in real))
    show(has_real_integral(lambda x: f(x * x) * (2 * x), real_integral(real_closed_interval(0, b * b), f), real_closed_interval(0, b)))
    bb: 0 <= b * b = L.real_le_square
    for x in real:
        r1: (lambda y: y * y)(x) == x * x = auto
    eg: any(all(g(x) == x * x for x in real) for g in type(f)) = by(witness=lambda y: y * y)
    g = choose(eg)
    gv: all(g(y) == y * y for y in real) = auto
    ge: g == (lambda y: y * y) = by(L.extension)
    for x in real:
        r2: (lambda y: 2 * y)(x) == 2 * x = auto
    eg1: any(all(g1(x) == 2 * x for x in real) for g1 in type(f)) = by(witness=lambda y: 2 * y)
    g1 = choose(eg1)
    g1v: all(g1(y) == 2 * y for y in real) = auto
    ge1: g1 == (lambda y: 2 * y) = by(L.extension)
    for x in real:
        d1: has_real_derivative(lambda y: y, 1, atreal(x)) = L.has_real_derivative_id
        d2: has_real_derivative(lambda y: y * y, x * 1 + 1 * x, atreal(x)) = L.has_real_derivative_mul_atreal
        d3: x * 1 + 1 * x == 2 * x = linarith
        dx: has_real_derivative(lambda y: y * y, 2 * x, atreal(x)) = by(d3, d2)
        dw: has_real_derivative(lambda y: y * y, 2 * x, within(atreal(x), real_closed_interval(0, b))) = L.has_real_derivative_atreal_within
        cw: real_continuous(lambda y: y * y, within(atreal(x), real_closed_interval(0, b))) = L.has_real_derivative_imp_continuous_withinreal
        if x in real_closed_interval(0, b):
            bx: 0 <= x and x <= b = L.in_real_closed_interval
            x0: 0 <= x = auto
            xb: x <= b = auto
            m1: x * x <= b * b = L.real_le_mul2(x0, xb, x0, xb)
            m0: 0 <= x * x = L.real_le_square
            mj = L.conjI(m0, m1)
            mm: x * x in real_closed_interval(0, b * b) = by(L.in_real_closed_interval, mj)
    for x in real:
        if x in real_closed_interval(0, b):
            cx: real_continuous(lambda y: y * y, within(atreal(x), real_closed_interval(0, b))) = cw
    co: real_continuous_on(lambda y: y * y, real_closed_interval(0, b)) = L.real_continuous_on_eq_continuous_within
    for y in real:
        if y in image(lambda y: y * y, real_closed_interval(0, b)):
            ix: any(y == x * x and x in real_closed_interval(0, b) for x in real) = L.in_image
            x = choose(ix)
            xi: x in real_closed_interval(0, b) = auto
            yx: y == x * x = auto
            sq: x * x in real_closed_interval(0, b * b) = mm
            yi: y in real_closed_interval(0, b * b) = by(yx, sq)
    im: image(lambda y: y * y, real_closed_interval(0, b)) <= real_closed_interval(0, b * b) = L.subsetI
    for x in real:
        if x in real_closed_interval(0, b) - {real(0)}:
            xd: x in real_closed_interval(0, b) and ~(x in {real(0)}) = L.member_diff
            xi: x in real_closed_interval(0, b) = auto
            xn: ~(x in {real(0)}) = auto
            xn2: ~(x == 0) = by(L.member_singleton, xn)
            bx: 0 <= x and x <= b = L.in_real_closed_interval
            x0: 0 <= x = auto
            xp: 0 < x = by(arith, x0, xn2)
    for x in real:
        if x in real_closed_interval(0, b) - {real(0)}:
            xq: 0 < x = xp
            xxp: 0 < x * x = L.real_lt_mul
            fcx: real_continuous(f, within(atreal(x * x), real_closed_interval(0, b * b))) = hf
            dy: has_real_derivative(lambda y: y * y, 2 * x, within(atreal(x), real_closed_interval(0, b))) = dw
            dg: has_real_derivative(g, g1(x), within(atreal(x), real_closed_interval(0, b))) = by(ge, g1v, dy)
            fg: real_continuous(f, within(atreal(g(x)), real_closed_interval(0, b * b))) = by(gv, fcx)
            both = L.conjI(dg, fg)
    ck: countable({real(0)}) = L.countable_sing
    cg: real_continuous_on(g, real_closed_interval(0, b)) = by(ge, co)
    ig: image(g, real_closed_interval(0, b)) <= real_closed_interval(0, b * b) = by(ge, im)
    z0: 0 * 0 == real(0) = linarith
    g0: g(0) == 0 * 0 == real(0) = by(gv, z0)
    gb: g(b) == b * b = gv
    ends: g(0) <= g(b) = by(g0, gb, bb)
    I0: has_real_integral(lambda x: f(g(x)) * g1(x), real_integral(real_closed_interval(g(0), g(b)), f), real_closed_interval(0, b)) = L.has_real_integral_substitution_strong
    I1: has_real_integral(lambda x: f(g(x)) * g1(x), real_integral(real_closed_interval(0, b * b), f), real_closed_interval(0, b)) = by(g0, gb, I0)
    for x in real:
        if x in real_closed_interval(0, b):
            gg: f(g(x)) * g1(x) == f(x * x) * g1(x) == f(x * x) * (2 * x) = by(gv, g1v)
    return L.has_real_integral_eq


@theorem(theory="realgamma")
def gaussian_half(b: real):
    given(hb=0 <= b)
    show(has_real_integral(lambda x: exp(-(x * x)), 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, b)))
    hp: 0 < 1 / 2 = linarith
    fi: real_integrable_on(lambda t: power(t, 1 / 2 - 1) / exp(t), {t for t in real if 0 <= t}) = L.euler_real_integrable
    bb: 0 <= b * b = L.real_le_square
    for t in real:
        if t in real_closed_interval(0, b * b):
            t0: 0 <= t and t <= b * b = L.in_real_closed_interval
            t1: 0 <= t = auto
            t2: t in {t for t in real if 0 <= t} = by(L.member_collect, t1)
    sub: real_closed_interval(0, b * b) <= {t for t in real if 0 <= t} = L.subsetI
    fc: real_integrable_on(lambda t: power(t, 1 / 2 - 1) / exp(t), real_closed_interval(0, b * b)) = L.real_integrable_on_subinterval
    for x in real:
        if 0 < x:
            xz: implies(x == 0, 0 <= 1 / 2 - 1) = arith
            rc: real_continuous(lambda t: power(t, 1 / 2 - 1), within(atreal(x), real_closed_interval(0, b * b))) = L.real_continuous_within_rpow
            ec: real_continuous(exp, within(atreal(x), real_closed_interval(0, b * b))) = L.real_continuous_within_exp
            en: ~(exp(x) == 0) = L.real_exp_nz
            fcx: real_continuous(lambda t: power(t, 1 / 2 - 1) / exp(t), within(atreal(x), real_closed_interval(0, b * b))) = L.real_continuous_div_withinreal
    for x in real:
        if x in real_closed_interval(0, b) - {real(0)}:
            xd: x in real_closed_interval(0, b) and ~(x in {real(0)}) = L.member_diff
            xi: x in real_closed_interval(0, b) = auto
            xn: ~(x in {real(0)}) = auto
            xn2: ~(x == 0) = by(L.member_singleton, xn)
            bx: 0 <= x and x <= b = L.in_real_closed_interval
            x0: 0 <= x = auto
            xp: 0 < x = by(arith, x0, xn2)
    for x in real:
        if x in real_closed_interval(0, b) - {real(0)}:
            xq: 0 < x = xp
            v: 2 * exp(-(x * x)) == power(x * x, 1 / 2 - 1) / exp(x * x) * (2 * x) = L.gaussian_subst_value
    I1: has_real_integral(lambda x: power(x * x, 1 / 2 - 1) / exp(x * x) * (2 * x), real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, b)) = L.has_real_integral_square_subst
    fs: finite({real(0)}) = L.finite_sing
    I2: has_real_integral(lambda x: 2 * exp(-(x * x)), real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, b)) = L.has_real_integral_spike_finite
    I3: has_real_integral(lambda x: 1 / 2 * (2 * exp(-(x * x))), 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, b)) = L.has_real_integral_lmul
    hh: 1 / 2 * 2 == real(1) = linarith
    for x in real:
        if x in real_closed_interval(0, b):
            h: 1 / 2 * (2 * exp(-(x * x))) == 1 / 2 * 2 * exp(-(x * x)) == 1 * exp(-(x * x)) == exp(-(x * x)) = by(L.real_mult_assoc, hh, L.real_mul_lid)
    return L.has_real_integral_eq


@theorem(theory="realgamma")
def gaussian_restrict(c: real):
    given(hc=0 <= c)
    show(real_integral(real_closed_interval(-c, c), lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0)) == real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)))
    fi: real_integrable_on(lambda t: power(t, 1 / 2 - 1) / exp(t), {t for t in real if 0 <= t}) = L.euler_real_integrable
    for t in real:
        if t in real_closed_interval(0, c):
            t0: 0 <= t and t <= c = L.in_real_closed_interval
            t1: 0 <= t = auto
            t2: t in {t for t in real if 0 <= t} = by(L.member_collect, t1)
            t1b: t <= c = auto
            t1a: -c <= t = linarith
            t3 = L.conjI(t1a, t1b)
            t4: t in real_closed_interval(-c, c) = by(L.in_real_closed_interval, t3)
            t5 = L.conjI(t2, t4)
            t6: t in {t for t in real if 0 <= t} & real_closed_interval(-c, c) = L.member_inter_iff
        if t in {t for t in real if 0 <= t} & real_closed_interval(-c, c):
            u0: t in {t for t in real if 0 <= t} and t in real_closed_interval(-c, c) = L.member_inter_iff
            u1: t in {t for t in real if 0 <= t} = auto
            u2: 0 <= t = by(L.member_collect, u1)
            u3: t in real_closed_interval(-c, c) = auto
            u4: -c <= t and t <= c = by(L.in_real_closed_interval, u3)
            u4b: t <= c = auto
            u5 = L.conjI(u2, u4b)
            u6: t in real_closed_interval(0, c) = by(L.in_real_closed_interval, u5)
    s1: {t for t in real if 0 <= t} & real_closed_interval(-c, c) <= real_closed_interval(0, c) = L.subsetI
    s2: real_closed_interval(0, c) <= {t for t in real if 0 <= t} & real_closed_interval(-c, c) = L.subsetI
    se: {t for t in real if 0 <= t} & real_closed_interval(-c, c) == real_closed_interval(0, c) = L.subset_antisym
    for t in real:
        if t in real_closed_interval(0, c):
            w0: 0 <= t and t <= c = L.in_real_closed_interval
            w1: 0 <= t = auto
            w: t in {t for t in real if 0 <= t} = by(L.member_collect, w1)
    sb: real_closed_interval(0, c) <= {t for t in real if 0 <= t} = L.subsetI
    ic: real_integrable_on(lambda t: power(t, 1 / 2 - 1) / exp(t), real_closed_interval(0, c)) = L.real_integrable_on_subinterval
    h: has_real_integral(lambda t: power(t, 1 / 2 - 1) / exp(t), real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, c)) = L.real_integrable_integral
    h1: has_real_integral(lambda t: power(t, 1 / 2 - 1) / exp(t), real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)), {t for t in real if 0 <= t} & real_closed_interval(-c, c)) = by(se, h)
    h2: has_real_integral(lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0), real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(-c, c)) = by(L.has_real_integral_restrict_inter, h1)
    return L.real_integral_unique


@theorem(theory="realgamma")
def gaussian_interval(a: real, b: real):
    given(ha=a <= 0, hb=0 <= b)
    show(has_real_integral(lambda x: exp(-power(x, 2)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) + 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(a, b)))
    na: 0 <= -a = linarith
    h1: has_real_integral(lambda x: exp(-(x * x)), 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, b)) = L.gaussian_half
    h2: has_real_integral(lambda x: exp(-(x * x)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(0, -a)) = L.gaussian_half
    h3: has_real_integral(lambda x: exp(-(-x * -x)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(-(-a), -0)) = by(L.has_real_integral_reflect, h2)
    n1: -(-a) == a = L.real_neg_neg
    n0: -real(0) == 0 = L.real_neg_0
    h4: has_real_integral(lambda x: exp(-(-x * -x)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(a, 0)) = by(n1, n0, h3)
    for x in real:
        if x in real_closed_interval(a, 0):
            sq: -x * -x == x * x = ring
            ex: exp(-(-x * -x)) == exp(-(x * x)) == exp(-(x * x)) = by(sq, L.eq_refl)
    h5: has_real_integral(lambda x: exp(-(x * x)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(a, 0)) = L.has_real_integral_eq
    h6: has_real_integral(lambda x: exp(-(x * x)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) + 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(a, b)) = L.has_real_integral_combine
    for x in real:
        if x in real_closed_interval(a, b):
            p2: x * x == power(x, 2) = L.real_pow_2
            e2: exp(-(x * x)) == exp(-power(x, 2)) == exp(-power(x, 2)) = by(p2, L.eq_refl)
    return L.has_real_integral_eq


@theorem(theory="realgamma")
def abs_average_lt(e: real, s: real, x: real, y: real):
    given(h1=abs(x - s) < e, h2=abs(y - s) < e)
    show(abs(1 / 2 * x + 1 / 2 * y - s) < e)
    tw: 2 * (1 / 2) == real(1) = linarith
    for z in real:
        d: 2 * (1 / 2 * z) == 2 * (1 / 2) * z == 1 * z == z = by(L.real_mult_assoc, tw, L.real_mul_lid)
    dx: 2 * (1 / 2 * x) == x = d
    dy: 2 * (1 / 2 * y) == y = d
    return linarith


@theorem(theory="realgamma")
def euler_half_tail(e: real):
    given(he=0 < e)
    show(any(0 < B and all(implies(B <= c, abs(real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e) for c in real) for B in real))
    hp: 0 < 1 / 2 = linarith
    hg0: has_real_integral(lambda t: power(t, 1 / 2 - 1) / exp(t), gamma(1 / 2), {t for t in real if 0 <= t}) = L.euler_has_real_integral_gamma
    hg: has_real_integral(lambda t: power(t, 1 / 2 - 1) / exp(t), sqrt(pi), {t for t in real if 0 <= t}) = by(L.gamma_half, hg0)
    al: all(all(real_integrable_on(lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0), real_closed_interval(a, b)) for b in real) for a in real) and all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0)) - sqrt(pi)) < e) for b in real) for a in real) for B in real)) for e in real) = by(L.has_real_integral_alt, hg)
    A: all(implies(0 < e, any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0)) - sqrt(pi)) < e) for b in real) for a in real) for B in real)) for e in real) = auto
    ex: any(0 < B and all(all(implies(real_closed_interval(-B, B) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0)) - sqrt(pi)) < e) for b in real) for a in real) for B in real) = A
    B = choose(ex)
    Bp: 0 < B = auto
    for c in real:
        if B <= c:
            for t in real:
                if t in real_closed_interval(-B, B):
                    i0: -B <= t and t <= B = L.in_real_closed_interval
                    i1: -B <= t = auto
                    i2: t <= B = auto
                    j1: -c <= t = linarith
                    j2: t <= c = linarith
                    j = L.conjI(j1, j2)
                    k: t in real_closed_interval(-c, c) = by(L.in_real_closed_interval, j)
            sb: real_closed_interval(-B, B) <= real_closed_interval(-c, c) = L.subsetI
            q: abs(real_integral(real_closed_interval(-c, c), lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0)) - sqrt(pi)) < e = auto
            c0: 0 <= c = linarith
            r: real_integral(real_closed_interval(-c, c), lambda t: IF(t in {t for t in real if 0 <= t}, power(t, 1 / 2 - 1) / exp(t), 0)) == real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)) = L.gaussian_restrict
            q2: abs(real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e = by(r, q)
    cj = L.conjI(Bp, q2)
    return by(witness=B)


@theorem(theory="realgamma")
def gaussian_on_total(U: Set[real]):
    given(hU=all(x in U for x in real))
    show(has_real_integral(lambda x: exp(-power(x, 2)), sqrt(pi), U))
    for x in real:
        xu: x in U = hU
        iu: IF(x in U, exp(-power(x, 2)), 0) == exp(-power(x, 2)) = L.if_P
    for a in real:
        for b in real:
            c1: real_continuous_on(lambda x: x, real_closed_interval(a, b)) = L.real_continuous_on_id
            c2: real_continuous_on(lambda x: power(x, 2), real_closed_interval(a, b)) = L.real_continuous_on_pow
            c3: real_continuous_on(lambda x: -power(x, 2), real_closed_interval(a, b)) = L.real_continuous_on_neg
            c4: real_continuous_on(lambda x: exp(-power(x, 2)), real_closed_interval(a, b)) = L.real_continuous_on_exp_compose
            c5: real_integrable_on(lambda x: exp(-power(x, 2)), real_closed_interval(a, b)) = L.real_integrable_continuous
            for x in real:
                if x in real_closed_interval(a, b):
                    w: exp(-power(x, 2)) == IF(x in U, exp(-power(x, 2)), 0) = iu
            P1: real_integrable_on(lambda x: IF(x in U, exp(-power(x, 2)), 0), real_closed_interval(a, b)) = L.real_integrable_eq
    for e in real:
        if 0 < e:
            eh: any(0 < B and all(implies(B <= c, abs(real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e) for c in real) for B in real) = L.euler_half_tail
            B = choose(eh)
            Bp: 0 < B = auto
            Bt: all(implies(B <= c, abs(real_integral(real_closed_interval(0, c), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e) for c in real) = auto
            for a in real:
                for b in real:
                    if real_closed_interval(-(B + 1), B + 1) <= real_closed_interval(a, b):
                        m1: -(B + 1) <= -(B + 1) = linarith
                        m2: -(B + 1) <= B + 1 = linarith
                        m3: B + 1 <= B + 1 = linarith
                        n1 = L.conjI(m1, m2)
                        n2 = L.conjI(m2, m3)
                        k1: -(B + 1) in real_closed_interval(-(B + 1), B + 1) = by(L.in_real_closed_interval, n1)
                        k2: B + 1 in real_closed_interval(-(B + 1), B + 1) = by(L.in_real_closed_interval, n2)
                        l1: -(B + 1) in real_closed_interval(a, b) = L.subsetE
                        l2: B + 1 in real_closed_interval(a, b) = L.subsetE
                        o1: a <= -(B + 1) and -(B + 1) <= b = by(L.in_real_closed_interval, l1)
                        o2: a <= B + 1 and B + 1 <= b = by(L.in_real_closed_interval, l2)
                        o3: a <= -(B + 1) = auto
                        o4: B + 1 <= b = auto
                        a0: a <= 0 = linarith
                        b0: 0 <= b = linarith
                        na0: 0 <= -a = linarith
                        na1: 1 <= -a = linarith
                        b1: 1 <= b = linarith
                        sa: (-a) * 1 <= (-a) * (-a) = L.real_le_lmul
                        sb: b * 1 <= b * b = L.real_le_lmul
                        ga: B <= (-a) * (-a) = linarith
                        gb: B <= b * b = linarith
                        ea: abs(real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e = Bt
                        eb: abs(real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e = Bt
                        av: abs(1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) + 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)) - sqrt(pi)) < e = L.abs_average_lt
                        gi: has_real_integral(lambda x: exp(-power(x, 2)), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) + 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(a, b)) = L.gaussian_interval
                        for x in real:
                            if x in real_closed_interval(a, b):
                                w: exp(-power(x, 2)) == IF(x in U, exp(-power(x, 2)), 0) = iu
                        gj: has_real_integral(lambda x: IF(x in U, exp(-power(x, 2)), 0), 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) + 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)), real_closed_interval(a, b)) = L.has_real_integral_eq
                        gu: real_integral(real_closed_interval(a, b), lambda x: IF(x in U, exp(-power(x, 2)), 0)) == 1 / 2 * real_integral(real_closed_interval(0, (-a) * (-a)), lambda t: power(t, 1 / 2 - 1) / exp(t)) + 1 / 2 * real_integral(real_closed_interval(0, b * b), lambda t: power(t, 1 / 2 - 1) / exp(t)) = L.real_integral_unique
                        gz: abs(real_integral(real_closed_interval(a, b), lambda x: IF(x in U, exp(-power(x, 2)), 0)) - sqrt(pi)) < e = by(gu, av)
            B1: 0 < B + 1 = linarith
            cj = L.conjI(B1, gz)
            P2: any(0 < C and all(all(implies(real_closed_interval(-C, C) <= real_closed_interval(a, b), abs(real_integral(real_closed_interval(a, b), lambda x: IF(x in U, exp(-power(x, 2)), 0)) - sqrt(pi)) < e) for b in real) for a in real) for C in real) = by(witness=B + 1)
    cc = L.conjI(P1, P2)
    return by(L.has_real_integral_alt, cc)


@theorem(theory="realgamma")
def gaussian_has_real_integral():
    show(has_real_integral(lambda x: exp(-power(x, 2)), sqrt(pi), univ))
    # `x in univ` cannot be written for a real x, so go through {x. true}
    t: True = L.trueI
    for x in real:
        m: x in {x for x in real if True} = by(L.member_collect, t)
    h: has_real_integral(lambda x: exp(-power(x, 2)), sqrt(pi), {x for x in real if True}) = L.gaussian_on_total
    return by(L.univ_def, h)


# From the HOL Light imports of this theory (see holpy/library/meta/imports.json).

@theorem(theory="realgamma")
def real_differentiable_at_gamma(x: real):
    given(h=all(~(x + of_nat(n) == 0) for n in nat))
    show(real_differentiable(gamma, atreal(x)))
    r: real_differentiable(comp_fun(real_inverse, gamma), atreal(x)) = L.real_differentiable_atreal_recip_gamma
    z: (gamma(x) == 0) == any(x + of_nat(n) == 0 for n in nat) = L.gamma_eq_0
    if gamma(x) == 0:
        g0: gamma(x) == 0
        ex: any(x + of_nat(n) == 0 for n in nat) = by(auto, z, g0)
        n0 = choose(ex)
        hn: x + of_nat(n0) == 0
        nn: ~(x + of_nat(n0) == 0) = by(h)
        assert False, by(auto, hn, nn)
    nz: ~(gamma(x) == 0) = auto
    e: comp_fun(real_inverse, gamma)(x) == real_inverse(gamma(x)) = L.comp_fun_eval
    iz: (real_inverse(gamma(x)) == 0) == (gamma(x) == 0) = L.real_inv_eq_0
    nz2: ~(comp_fun(real_inverse, gamma)(x) == 0) = by(auto, e, iz, nz)
    d: real_differentiable(lambda t: real_inverse(comp_fun(real_inverse, gamma)(t)), atreal(x)) = by(L.real_differentiable_inv_atreal, r, nz2)
    for t in real:
        e1: comp_fun(real_inverse, gamma)(t) == real_inverse(gamma(t)) = L.comp_fun_eval
        assert real_inverse(comp_fun(real_inverse, gamma)(t)) == real_inverse(real_inverse(gamma(t))) == gamma(t), by(e1, L.real_inv_inv)
    fe: Fn[real, real](lambda t: real_inverse(comp_fun(real_inverse, gamma)(t))) == gamma = L.extension
    assert real_differentiable(gamma, atreal(x)), by(fe, d)


@theorem(theory="realgamma")
def real_continuous_atreal_gamma(x: real):
    given(h=all(~(x + of_nat(n) == 0) for n in nat))
    show(real_continuous(gamma, atreal(x)))
    d: real_differentiable(gamma, atreal(x)) = by(L.real_differentiable_at_gamma, h)
    assert real_continuous(gamma, atreal(x)), by(L.real_differentiable_imp_continuous_atreal, d)


@theorem(theory="realgamma")
def gamma_legendre_lt(x: real):
    show(gamma(x) * gamma(x + 1 / 2) == power(real(2), 1 - 2 * x) * gamma(1 / 2) * gamma(2 * x))
    a: gamma(x) * gamma(x + 1 / 2) == power(real(2), 1 - 2 * x) * (gamma(1 / 2) * gamma(2 * x)) = L.gamma_legendre_alt
    b: power(real(2), 1 - 2 * x) * (gamma(1 / 2) * gamma(2 * x)) == power(real(2), 1 - 2 * x) * gamma(1 / 2) * gamma(2 * x) = by(ring)
    assert gamma(x) * gamma(x + 1 / 2) == power(real(2), 1 - 2 * x) * (gamma(1 / 2) * gamma(2 * x)) == power(real(2), 1 - 2 * x) * gamma(1 / 2) * gamma(2 * x), by(a, b)


@theorem(theory="realgamma")
def gamma_pos_le(x: real):
    given(h=0 <= x)
    show(0 <= gamma(x))
    z: (gamma(x) == 0) == any(x + of_nat(n) == 0 for n in nat) = L.gamma_eq_0
    if 0 == x:
        x0: 0 == x
        o: of_nat(nat(0)) == real(0) = by(compute)
        w: x + of_nat(nat(0)) == 0 = by(linarith, x0, o)
        ex: any(x + of_nat(n) == 0 for n in nat) = by(witness=nat(0))
        g: gamma(x) == 0 = by(auto, z, ex)
        assert 0 <= gamma(x), by(linarith, g)
    if 0 < x:
        px: 0 < x
        e: has_real_integral(lambda t: power(t, x - 1) / exp(t), gamma(x), {t for t in real if 0 <= t}) = by(L.euler_has_real_integral_gamma, px)
        for t in real:
            if t in {t for t in real if 0 <= t}:
                tm: t in {t for t in real if 0 <= t}
                t0: 0 <= t = by(L.member_collect, tm)
                p1: 0 <= power(t, x - 1) = by(L.rpow_pos_le, t0)
                p2: 0 < exp(t) = L.real_exp_pos_lt
                p3: 0 < real_inverse(exp(t)) = by(L.real_lt_inv, p2)
                p4: 0 <= real_inverse(exp(t)) = by(linarith, p3)
                p5: 0 <= power(t, x - 1) * real_inverse(exp(t)) = by(L.real_le_mul, p1, p4)
                assert 0 <= power(t, x - 1) / exp(t), by(L.real_divide_def, p5)
        assert 0 <= gamma(x), by(L.has_real_integral_pos, e)
    c0: (0 <= x) == ((0 < x) | (0 == x)) = L.real_le_lt
    c: (0 < x) | (0 == x) = by(auto, c0, h)
    assert 0 <= gamma(x), by(L.disjE, c)


# The gamma function facts. Helpers: products and limits over ``sequentially``.

NEW += [
    ("product_natseg_snoc", {
     "name": "product_natseg_zero", "ty": "thm",
     "vars": {"f": "nat ⇒ real"},
     "prop": "product ({0..0}) f = f 0"}),
    ("euler_mascheroni", {
     "name": "product_natseg_snoc", "ty": "thm",
     "vars": {"f": "nat ⇒ real", "m": "nat", "n": "nat"},
     "prop": "m ≤ Suc n ⟶ product ({m..Suc n}) f = product ({m..n}) f * f (Suc n)"}),
]


@theorem(theory="realgamma")
def euler_original_real_integrable(x: real):
    given(hx=0 < x)
    show(real_integrable_on(lambda t: power(-log(t), x - 1), real_closed_interval(0, 1)))
    h: has_real_integral(lambda t: power(-log(t), x - 1), gamma(x), real_closed_interval(0, 1)) = L.euler_original_has_real_integral_gamma
    return by(L.has_real_integral_integrable, h)


@theorem(theory="realgamma")
def euler_original_real_integral(x: real):
    given(hx=0 < x)
    show(real_integral(real_closed_interval(0, 1), lambda t: power(-log(t), x - 1)) == gamma(x))
    h: has_real_integral(lambda t: power(-log(t), x - 1), gamma(x), real_closed_interval(0, 1)) = L.euler_original_has_real_integral_gamma
    return L.real_integral_unique


@theorem(theory="realgamma")
def gamma_poles(n: nat):
    show(gamma(-real(n)) == 0)
    z: -real(n) + real(n) == real(0) = linarith
    e: any(-real(n) + real(m) == real(0) for m in nat) = by(z, witness=n)
    return by(L.gamma_eq_0, e)


@theorem(theory="realgamma")
def product_natseg_snoc(f: Fn[nat, real], m: nat, n: nat):
    given(h=m <= Suc(n))
    show(product(nat_interval(m, Suc(n)), f) == product(nat_interval(m, n), f) * f(Suc(n)))
    s: nat_interval(m, Suc(n)) == insert(Suc(n), nat_interval(m, n)) = by(L.natseg_Suc, L.if_P)
    fin: finite(nat_interval(m, n)) = L.finite_natseg
    for k in nat:
        if k in nat_interval(m, n):
            r: m <= k and k <= n = L.member_natseg
    mem: (Suc(n) in nat_interval(m, n)) == (m <= Suc(n) and Suc(n) <= n) = L.member_natseg
    nn: ~(Suc(n) <= n) = by(arith)
    ni: ~(Suc(n) in nat_interval(m, n)) = by(auto, mem, nn)
    p: product(insert(Suc(n), nat_interval(m, n)), f) == f(Suc(n)) * product(nat_interval(m, n), f) = by(L.product_insert, L.if_not_P)
    q: f(Suc(n)) * product(nat_interval(m, n), f) == product(nat_interval(m, n), f) * f(Suc(n)) = ring
    return by(s, p, q)


NEW += [
    ("product_natseg_snoc", {
     "name": "seq_eventually_eq", "ty": "thm",
     "vars": {"f": "nat ⇒ real", "g": "nat ⇒ real", "l": "real", "N": "nat"},
     "prop": "(∀n. N ≤ n ⟶ f n = g n) ⟶ tendsto_real f l sequentially ⟶ tendsto_real g l sequentially"}),
    ("seq_eventually_eq", {
     "name": "seq_of_nat_ratio", "ty": "thm",
     "vars": {"a": "real"},
     "prop": "tendsto_real (λn. of_nat n * real_inverse (of_nat n + a)) 1 sequentially"}),
]


@theorem(theory="realgamma")
def seq_eventually_eq(f: Fn[nat, real], g: Fn[nat, real], l: real, N: nat):
    given(h=all(implies(N <= n, f(n) == g(n)) for n in nat), hf=tendsto_real(f, l, sequentially))
    show(tendsto_real(g, l, sequentially))
    ex: any(all(implies(M <= n, f(n) == g(n)) for n in nat) for M in nat) = by(witness=N)
    ev: eventually(lambda n: f(n) == g(n), sequentially) = by(L.eventually_sequentially, ex)
    return L.reallim_transform_eventually(ev, hf)


@theorem(theory="realgamma")
def seq_of_nat_ratio(a: real):
    show(tendsto_real(lambda n: real(n) * real_inverse(real(n) + a), 1, sequentially))
    z: tendsto_real(lambda n: real_inverse(real(n) + a), 0, sequentially) = L.reallim_1_over_n_offset
    m: tendsto_real(lambda n: a * real_inverse(real(n) + a), a * 0, sequentially) = L.reallim_lmul
    c: tendsto_real(lambda n: real(1), 1, sequentially) = L.reallim_const
    d: tendsto_real(lambda n: 1 - a * real_inverse(real(n) + a), 1 - a * 0, sequentially) = L.reallim_sub
    v: 1 - a * 0 == real(1) = ring
    e: tendsto_real(lambda n: 1 - a * real_inverse(real(n) + a), 1, sequentially) = by(v, d)
    big: any(abs(a) < real(N) for N in nat) = L.real_arch_lt
    N = choose(big)
    hN: abs(a) < real(N) = auto
    for n in nat:
        if N <= n:
            le: real(N) - abs(a) <= real(n) - abs(a) = by(arith)
            ab: -real(N) < a and a < real(N) = by(L.real_abs_lt, hN)
            pos: 0 < real(n) + a = by(arith, ab, le)
            nz: ~(real(n) + a == 0) = by(arith, pos)
            inv: real_inverse(real(n) + a) * (real(n) + a) == 1 = L.real_mul_linv
            r: real(n) * real_inverse(real(n) + a) == real_inverse(real(n) + a) * (real(n) + a) - a * real_inverse(real(n) + a) = ring
            q: 1 - a * real_inverse(real(n) + a) == real(n) * real_inverse(real(n) + a) = by(r, inv)
    return L.seq_eventually_eq(q, e)


@theorem(theory="realgamma")
def euler_mascheroni():
    show(tendsto_real(lambda n: sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)), euler_mascheroni, sequentially))
    for n in nat:
        hstep: sum(nat_interval(1, Suc(n)), lambda k: real_inverse(real(k))) == sum(nat_interval(1, n), lambda k: real_inverse(real(k))) + real_inverse(real(Suc(n))) = by(L.sum_Suc_natseg, L.if_P, arith)
    for n in nat:
        if 1 <= n:
            pn: real(0) < real(n) = by(arith)
            ps: real(0) < real(Suc(n)) = by(arith)
            es: real(Suc(n)) == real(n) + real(1) = L.real_of_nat_Suc
            iS: real_inverse(real(Suc(n))) * real(Suc(n)) == 1 = by(L.real_mul_linv, arith)
            i1: real_inverse(real(n)) * real(n) == 1 = by(L.real_mul_linv, arith)
            Ip: 0 < real_inverse(real(Suc(n))) = by(L.real_lt_inv, ps)
            Jp: 0 < real_inverse(real(n)) = by(L.real_lt_inv, pn)
            qd: log(real(n) * real_inverse(real(Suc(n)))) == log(real(n)) + log(real_inverse(real(Suc(n)))) = L.log_mul
            qi: log(real_inverse(real(Suc(n)))) == -log(real(Suc(n))) = L.log_inv
            q0: real(n) == real(Suc(n)) - real(1) = by(linarith, es)
            q1: real(n) * real_inverse(real(Suc(n))) == (real(Suc(n)) - real(1)) * real_inverse(real(Suc(n))) = by(q0)
            q2: (real(Suc(n)) - real(1)) * real_inverse(real(Suc(n))) == real_inverse(real(Suc(n))) * real(Suc(n)) - real_inverse(real(Suc(n))) = ring
            q3: real(n) * real_inverse(real(Suc(n))) == 1 + -real_inverse(real(Suc(n))) = by(linarith, q1, q2, iS)
            qpos: 0 < real(n) * real_inverse(real(Suc(n))) = L.real_lt_mul
            qp2: 0 < 1 + -real_inverse(real(Suc(n))) = by(q3, qpos)
            ub0: log(1 + -real_inverse(real(Suc(n)))) <= -real_inverse(real(Suc(n))) = L.log_le_strong
            ub0x: log(real(n) * real_inverse(real(Suc(n)))) <= -real_inverse(real(Suc(n))) = by(q3, ub0)
            lower: real_inverse(real(Suc(n))) <= log(real(Suc(n))) - log(real(n)) = by(linarith, ub0x, qd, qi)
            rd: log(real(Suc(n)) * real_inverse(real(n))) == log(real(Suc(n))) + log(real_inverse(real(n))) = L.log_mul
            ri: log(real_inverse(real(n))) == -log(real(n)) = L.log_inv
            s1: real(Suc(n)) * real_inverse(real(n)) == (real(n) + 1) * real_inverse(real(n)) = by(es)
            s2: (real(n) + 1) * real_inverse(real(n)) == real_inverse(real(n)) * real(n) + real_inverse(real(n)) = ring
            r1: real(Suc(n)) * real_inverse(real(n)) == 1 + real_inverse(real(n)) = by(linarith, s1, s2, i1)
            ip: 0 <= real_inverse(real(n)) = by(arith, Jp)
            ub1: log(1 + real_inverse(real(n))) <= real_inverse(real(n)) = L.log_le
            ub1x: log(real(Suc(n)) * real_inverse(real(n))) <= real_inverse(real(n)) = by(r1, ub1)
            upper: log(real(Suc(n))) - log(real(n)) <= real_inverse(real(n)) = by(linarith, ub1x, rd, ri)
            both = L.conjI(lower, upper)

    def low(n):
        return log(real(Suc(n))) <= sum(nat_interval(1, n), lambda k: real_inverse(real(k)))

    for n in nat:
        if low(n):
            if 1 <= Suc(n):
                u: log(real(Suc(Suc(n)))) - log(real(Suc(n))) <= real_inverse(real(Suc(n))) = by(both)
                hs: sum(nat_interval(1, Suc(n)), lambda k: real_inverse(real(k))) == sum(nat_interval(1, n), lambda k: real_inverse(real(k))) + real_inverse(real(Suc(n))) = hstep
                st: low(Suc(n)) = by(linarith, u, low(n), hs)
            one: 1 <= Suc(n) = by(arith)
            st2: low(Suc(n)) = by(st, one)
    lt01: 0 < 1 = by(arith)
    e0: nat_interval(1, 0) == Set[nat]() = L.natseg_emptyI
    se: sum(Set[nat](), lambda k: real_inverse(real(k))) == real(0) = L.sum_empty
    s0: sum(nat_interval(1, 0), lambda k: real_inverse(real(k))) == real(0) = by(e0, se)
    n1: real(Suc(0)) == real(1) = by(arith)
    l0: log(real(Suc(0))) == log(real(1)) = by(n1)
    lg1: log(real(1)) == 0 = L.log_1
    l1: log(real(Suc(0))) == 0 = by(linarith, l0, lg1)
    b0: low(0) = by(linarith, l1, s0)
    for n in nat:
        assert low(n), by(induct(n))
    lows: all(low(n) for n in nat) = auto

    def a(n):
        return sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n))

    for n in nat:
        if 1 <= n:
            u: real_inverse(real(Suc(n))) <= log(real(Suc(n))) - log(real(n)) = by(both)
            hs: sum(nat_interval(1, Suc(n)), lambda k: real_inverse(real(k))) == sum(nat_interval(1, n), lambda k: real_inverse(real(k))) + real_inverse(real(Suc(n))) = hstep
            dec: a(Suc(n)) <= a(n) = by(linarith, u, hs)
            v: log(real(Suc(n))) - log(real(n)) <= real_inverse(real(n)) = by(both)
            lo: low(n) = lows
            pn: real(0) < real(n) = by(arith)
            lm: log(real(n)) <= log(real(Suc(n))) = by(L.log_mono_le_imp, pn)
            nn: 0 <= a(n) = by(linarith, lm, lo)
    es: any(all(s(n) == a(Suc(n)) for n in nat) for s in Fn[nat, real]) = by(witness=lambda n: a(Suc(n)))
    s = choose(es)
    sv: all(s(n) == a(Suc(n)) for n in nat) = auto
    for n in nat:
        one: 1 <= Suc(n) = by(arith)
        d: a(Suc(Suc(n))) <= a(Suc(n)) = dec
        v1: s(Suc(n)) == a(Suc(Suc(n))) = sv
        v2: s(n) == a(Suc(n)) = sv
        mono: s(Suc(n)) <= s(n) = by(v1, v2, d)
        nn1: 0 <= a(Suc(n)) = nn

    def le1(n):
        return a(Suc(n)) <= 1

    s1: sum(nat_interval(1, Suc(0)), lambda k: real_inverse(real(k))) == 0 + real_inverse(real(Suc(0))) = by(hstep, s0)
    i0: real_inverse(real(Suc(0))) == real_inverse(real(1)) = by(n1)
    ig: real_inverse(real(1)) == 1 = L.real_inv_1
    i1: real_inverse(real(Suc(0))) == 1 = by(linarith, i0, ig)
    c0: le1(0) = by(linarith, s1, i1, l1)
    for n in nat:
        if le1(n):
            one: 1 <= Suc(n) = by(arith)
            d: a(Suc(Suc(n))) <= a(Suc(n)) = dec
            c1: le1(Suc(n)) = by(linarith, d, le1(n))
    for n in nat:
        assert le1(n), by(induct(n))
    les: all(le1(n) for n in nat) = auto
    for x in real:
        if x in image(s, univ):
            ix: any(x == s(n) and n in univ for n in nat) = L.in_image
            n = choose(ix)
            xs: x == s(n) = auto
            h0: 0 <= a(Suc(n)) = nn1
            h1: a(Suc(n)) <= 1 = les
            xe: x == a(Suc(n)) = by(xs, sv)
            x0: 0 <= x = by(xe, h0)
            x1: x <= 1 = by(xe, h1)
            bb: -2 < x and x < 2 = by(arith, x0, x1)
            xb: abs(x) < 2 = by(L.real_abs_lt, bb)
    for x in real:
        if x in image(s, univ):
            xs2: abs(x) < 2 = xb
            xl: abs(x) <= 2 = by(linarith, xs2)
    bd1: any(all(implies(x in image(s, univ), abs(x) <= b) for x in real) for b in real) = by(witness=2)
    bd: real_bounded(image(s, univ)) = by(L.real_bounded_def, bd1)
    md: all(s(Suc(n)) <= s(n) for n in nat) = mono
    mo: all(s(n) <= s(Suc(n)) for n in nat) or all(s(Suc(n)) <= s(n) for n in nat) = by(auto, md)
    cv: any(tendsto_real(s, l, sequentially) for l in real) = L.convergent_real_bounded_monotone
    l = choose(cv)
    ls: tendsto_real(s, l, sequentially) = auto
    E: all(implies(0 < e, any(all(implies(N <= n, abs(s(n) - l) < e) for n in nat) for N in nat)) for e in real) = by(L.reallim_sequentially, ls)
    for e in real:
        if 0 < e:
            ex: any(all(implies(N <= n, abs(s(n) - l) < e) for n in nat) for N in nat) = E
            N = choose(ex)
            hN: all(implies(N <= n, abs(s(n) - l) < e) for n in nat) = auto
            for n in nat:
                if Suc(N) <= n:
                    nm: n == Suc(n - 1) = by(arith)
                    Nm: N <= n - 1 = by(arith)
                    near: abs(s(n - 1) - l) < e = hN
                    sm: s(n - 1) == a(Suc(n - 1)) = sv
                    sm2: s(n - 1) == a(n) = by(sm, nm)
                    fin: abs(a(n) - l) < e = by(sm2, near)
            res: any(all(implies(M <= n, abs(a(n) - l) < e) for n in nat) for M in nat) = by(witness=Suc(N))
    la: tendsto_real(lambda n: sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)), l, sequentially) = by(L.reallim_sequentially, res)
    for l1 in real:
        if tendsto_real(lambda n: sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)), l1, sequentially):
            nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
            u1: l1 == l = L.reallim_unique
    d: euler_mascheroni == l = by(L.euler_mascheroni_def, L.reallim_def, L.the_equality, la, u1)
    return by(d, la)


NEW += [
    ("seq_of_nat_ratio", {
     "name": "gamma_prod_shift", "ty": "thm",
     "vars": {"n": "nat", "x": "real"},
     "prop": "x * product ({0..n}) (λm. x + 1 + of_nat m) = product ({0..n}) (λm. x + of_nat m) * (x + of_nat (Suc n))"}),
    ("gamma_eq_0", {
     "name": "gamma_shift_limit", "ty": "thm",
     "vars": {"x": "real"},
     "prop": "¬(x = 0) ⟶ gamma (x + 1) = x * gamma x"}),
]


@theorem(theory="realgamma")
def gamma_prod_shift(n: nat, x: real):
    show(x * product(nat_interval(0, n), lambda m: x + 1 + real(m)) == product(nat_interval(0, n), lambda m: x + real(m)) * (x + real(Suc(n))))
    def A(n):
        return product(nat_interval(0, n), lambda m: x + 1 + real(m))

    def B(n):
        return product(nat_interval(0, n), lambda m: x + real(m))

    def q(n):
        return x * A(n) == B(n) * (x + real(Suc(n)))

    ek: any(k == 0 for k in nat) = by(witness=0)
    k = choose(ek)
    kz: k == 0 = auto
    ko: real(k) == 0 = by(arith, kz)
    a0: A(0) == x + 1 + real(k) = by(L.product_natseg_zero, kz)
    b0: B(0) == x + real(k) = by(L.product_natseg_zero, kz)
    s1: real(Suc(0)) == 1 = by(arith)
    a1: A(0) == x + 1 = by(linarith, a0, ko)
    b1: B(0) == x = by(linarith, b0, ko)
    l0: x * A(0) == x * (x + 1) = by(a1)
    r1: B(0) * (x + real(Suc(0))) == x * (x + real(Suc(0))) = by(b1)
    r2: x + real(Suc(0)) == x + 1 = by(linarith, s1)
    r0: B(0) * (x + real(Suc(0))) == x * (x + 1) = by(r1, r2)
    q0: q(0) = by(l0, r0)
    for n in nat:
        if q(n):
            le: 0 <= Suc(n) = by(arith)
            sa: A(Suc(n)) == A(n) * (x + 1 + real(Suc(n))) = L.product_natseg_snoc
            sb: B(Suc(n)) == B(n) * (x + real(Suc(n))) = L.product_natseg_snoc
            es: real(Suc(Suc(n))) == real(Suc(n)) + real(1) = L.real_of_nat_Suc
            l1a: x * A(Suc(n)) == x * (A(n) * (x + 1 + real(Suc(n)))) = by(sa)
            l1b: x * (A(n) * (x + 1 + real(Suc(n)))) == x * A(n) * (x + 1 + real(Suc(n))) = ring
            l1: x * A(Suc(n)) == x * A(n) * (x + 1 + real(Suc(n))) = by(l1a, l1b)
            l2: x * A(n) * (x + 1 + real(Suc(n))) == B(n) * (x + real(Suc(n))) * (x + 1 + real(Suc(n))) = by(q(n))
            c: x + 1 + real(Suc(n)) == x + real(Suc(Suc(n))) = by(linarith, es)
            l3: B(n) * (x + real(Suc(n))) * (x + 1 + real(Suc(n))) == B(Suc(n)) * (x + real(Suc(Suc(n)))) = by(sb, c)
            nx: q(Suc(n)) = by(l1, l2, l3)
    for n in nat:
        assert q(n), by(induct(n))
    qs: all(q(n) for n in nat) = auto
    return qs


@theorem(theory="realgamma")
def gamma_shift_limit(x: real):
    given(hx=~(x == 0))
    show(gamma(x + 1) == x * gamma(x))

    def G(n):
        return power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m))

    lx: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)), gamma(x), sequentially) = L.gamma
    l1: tendsto_real(lambda n: power(real(n), x + 1) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(1) + real(m)), gamma(x + 1), sequentially) = L.gamma
    r: tendsto_real(lambda n: real(n) * real_inverse(real(n) + (x + 1)), 1, sequentially) = L.seq_of_nat_ratio
    rx: tendsto_real(lambda n: x * (real(n) * real_inverse(real(n) + (x + 1))), x * 1, sequentially) = L.reallim_lmul
    pr: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * (x * (real(n) * real_inverse(real(n) + (x + 1)))), gamma(x) * (x * 1), sequentially) = L.reallim_mul
    big: any(abs(x) + 1 < real(N) for N in nat) = L.real_arch_lt
    N = choose(big)
    hN: abs(x) + 1 < real(N) = auto
    for n in nat:
        if N + 1 <= n:
            ab: -abs(x) <= x and x <= abs(x) = by(L.real_abs_bounds, arith)
            le: real(N) - abs(x) <= real(n) - abs(x) = by(arith)
            ep: any(q == real(n) for q in real) = by(witness=real(n))
            p = choose(ep)
            pe: p == real(n) = auto
            pn0: real(0) < real(n) = by(arith)
            pn: 0 < p = by(arith, pe, pn0)
            cpos: 0 < real(n) + (x + 1) = by(arith, ab, le, hN)
            es: real(Suc(n)) == real(n) + real(1) = L.real_of_nat_Suc
            cnz: ~(x + real(Suc(n)) == 0) = by(arith, cpos, es)
            P = product(nat_interval(0, n), lambda m: x + real(m))
            Q = product(nat_interval(0, n), lambda m: x + real(1) + real(m))
            sh: x * Q == P * (x + real(Suc(n))) = L.gamma_prod_shift
            xi: real_inverse(x) * x == 1 = L.real_mul_linv
            q1a: real_inverse(x) * x * Q == 1 * Q = by(xi)
            q1b: 1 * Q == Q = L.real_mul_lid
            q1: Q == real_inverse(x) * x * Q = by(q1a, q1b)
            q2: real_inverse(x) * x * Q == real_inverse(x) * (x * Q) = ring
            q3: Q == real_inverse(x) * (P * (x + real(Suc(n)))) = by(q1, q2, sh)
            i1: real_inverse(real_inverse(x) * (P * (x + real(Suc(n))))) == real_inverse(real_inverse(x)) * real_inverse(P * (x + real(Suc(n)))) = L.real_inv_mul
            i2: real_inverse(real_inverse(x)) == x = L.real_inv_inv
            i3: real_inverse(P * (x + real(Suc(n)))) == real_inverse(P) * real_inverse(x + real(Suc(n))) = L.real_inv_mul
            iq: real_inverse(Q) == x * (real_inverse(P) * real_inverse(x + real(Suc(n)))) = by(q3, i1, i2, i3)
            ad: power(p, x + 1) == power(p, x) * power(p, real(1)) = by(L.rpow_add, pn)
            p1: power(p, real(1)) == p = L.rpow_1
            pw: power(real(n), x + 1) == power(real(n), x) * real(n) = by(pe, ad, p1)
            ic: x + real(Suc(n)) == real(n) + (x + 1) = by(linarith, es)
            ii: real_inverse(x + real(Suc(n))) == real_inverse(real(n) + (x + 1)) = by(ic)
            d1: power(real(n), x + 1) * real(fact(n)) / Q == power(real(n), x) * real(n) * real(fact(n)) * real_inverse(Q) = by(L.real_divide_def, pw)
            d2: power(real(n), x) * real(n) * real(fact(n)) * real_inverse(Q) == power(real(n), x) * real(n) * real(fact(n)) * (x * (real_inverse(P) * real_inverse(real(n) + (x + 1)))) = by(iq, ii)
            d3: power(real(n), x) * real(n) * real(fact(n)) * (x * (real_inverse(P) * real_inverse(real(n) + (x + 1)))) == power(real(n), x) * real(fact(n)) * real_inverse(P) * (x * (real(n) * real_inverse(real(n) + (x + 1)))) = ring
            d4: power(real(n), x) * real(fact(n)) / P == power(real(n), x) * real(fact(n)) * real_inverse(P) = L.real_divide_def
            fin: power(real(n), x) * real(fact(n)) / P * (x * (real(n) * real_inverse(real(n) + (x + 1)))) == power(real(n), x + 1) * real(fact(n)) / Q = by(d1, d2, d3, d4)
    t: tendsto_real(lambda n: power(real(n), x + 1) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(1) + real(m)), gamma(x) * (x * 1), sequentially) = L.seq_eventually_eq(fin, pr)
    nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
    u: gamma(x + 1) == gamma(x) * (x * 1) = L.reallim_unique
    a: gamma(x) * (x * 1) == x * gamma(x) = ring
    return by(u, a)


@theorem(theory="realgamma")
def gamma_1():
    show(gamma(1) == 1)
    l: tendsto_real(lambda n: power(real(n), real(1)) * real(fact(n)) / product(nat_interval(0, n), lambda m: real(1) + real(m)), gamma(1), sequentially) = L.gamma
    r: tendsto_real(lambda n: real(n) * real_inverse(real(n) + 1), 1, sequentially) = L.seq_of_nat_ratio

    def pr(n):
        return product(nat_interval(0, n), lambda m: real(1) + real(m)) == real(fact(Suc(n)))

    fa: fact(0) == 1 = L.fact_def_1
    fb: fact(Suc(0)) == Suc(0) * fact(0) = L.fact_def_2
    fc: fact(Suc(0)) == 1 = by(arith, fb, fa)
    f1: real(fact(Suc(0))) == real(1) = by(fc, arith)
    ek: any(k == 0 for k in nat) = by(witness=0)
    k = choose(ek)
    kz: k == 0 = auto
    z0: product(nat_interval(0, 0), lambda m: real(1) + real(m)) == real(1) + real(k) = by(L.product_natseg_zero, kz)
    ko: real(k) == 0 = by(arith, kz)
    p0: pr(0) = by(arith, z0, f1, ko)
    for n in nat:
        if pr(n):
            le: 0 <= Suc(n) = by(arith)
            st: product(nat_interval(0, Suc(n)), lambda m: real(1) + real(m)) == product(nat_interval(0, n), lambda m: real(1) + real(m)) * (1 + real(Suc(n))) = L.product_natseg_snoc
            fs: real(fact(Suc(Suc(n)))) == real(Suc(Suc(n))) * real(fact(Suc(n))) = L.real_of_nat_fact_Suc
            es: real(Suc(Suc(n))) == real(Suc(n)) + real(1) = L.real_of_nat_Suc
            c: real(fact(Suc(n))) * (1 + real(Suc(n))) == (real(Suc(n)) + 1) * real(fact(Suc(n))) = ring
            nx: pr(Suc(n)) = by(st, pr(n), c, es, fs)
    for n in nat:
        assert pr(n), by(induct(n))
    prs: all(pr(n) for n in nat) = auto
    for n in nat:
        if 1 <= n:
            ep: any(q == real(n) for q in real) = by(witness=real(n))
            p = choose(ep)
            pe: p == real(n) = auto
            fp: real(0) < real(fact(n)) = L.real_of_nat_fact_pos
            fnz: ~(real(fact(n)) == real(0)) = by(arith, fp)
            fi: real_inverse(real(fact(n))) * real(fact(n)) == 1 = L.real_mul_linv
            es: real(Suc(n)) == real(n) + real(1) = L.real_of_nat_Suc
            fs: real(fact(Suc(n))) == real(Suc(n)) * real(fact(n)) = L.real_of_nat_fact_Suc
            P = product(nat_interval(0, n), lambda m: real(1) + real(m))
            pv: P == (real(n) + 1) * real(fact(n)) = by(prs, fs, es)
            iv: real_inverse(P) == real_inverse(real(n) + 1) * real_inverse(real(fact(n))) = by(pv, L.real_inv_mul)
            p1: power(p, real(1)) == p = L.rpow_1
            p2: power(real(n), real(1)) == real(n) = by(pe, p1)
            d1: power(real(n), real(1)) * real(fact(n)) / P == real(n) * real(fact(n)) * real_inverse(P) = by(L.real_divide_def, p2)
            d2: real(n) * real(fact(n)) * real_inverse(P) == real(n) * real(fact(n)) * (real_inverse(real(n) + 1) * real_inverse(real(fact(n)))) = by(iv)
            d3: real(n) * real(fact(n)) * (real_inverse(real(n) + 1) * real_inverse(real(fact(n)))) == real(n) * real_inverse(real(n) + 1) * (real_inverse(real(fact(n))) * real(fact(n))) = ring
            d4: real(n) * real_inverse(real(n) + 1) * (real_inverse(real(fact(n))) * real(fact(n))) == real(n) * real_inverse(real(n) + 1) * 1 == real(n) * real_inverse(real(n) + 1) = by(fi, L.real_mul_rid)
            fin: real(n) * real_inverse(real(n) + 1) == power(real(n), real(1)) * real(fact(n)) / P = by(d1, d2, d3, d4)
    t: tendsto_real(lambda n: power(real(n), real(1)) * real(fact(n)) / product(nat_interval(0, n), lambda m: real(1) + real(m)), 1, sequentially) = L.seq_eventually_eq(fin, r)
    nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
    return L.reallim_unique


@theorem(theory="realgamma")
def gamma_recurrence_alt(x: real):
    show(gamma(x) == gamma(x + 1) / x)
    if x == 0:
        em: any(m == 0 for m in nat) = by(witness=0)
        m = choose(em)
        z: x + real(m) == 0 = by(arith, x == 0, m == 0)
        e: any(x + real(k) == 0 for k in nat) = by(z, witness=m)
        g0: gamma(x) == 0 = by(L.gamma_eq_0, e)
        d1: gamma(x + 1) / x == gamma(x + 1) * real_inverse(x) = L.real_divide_def
        d0: real_inverse(x) == real_inverse(0) = by(x == 0)
        di: real_inverse(0) == 0 = L.real_inv_0
        d2: real_inverse(x) == 0 = by(d0, di)
        d3: gamma(x + 1) * 0 == 0 = ring
        d: gamma(x + 1) / x == 0 = by(d1, d2, d3)
        a0: gamma(x) == gamma(x + 1) / x = by(g0, d)
    else:
        s: gamma(x + 1) == x * gamma(x) = L.gamma_shift_limit
        xi: real_inverse(x) * x == 1 = L.real_mul_linv
        d: gamma(x + 1) / x == x * gamma(x) * real_inverse(x) = by(L.real_divide_def, s)
        c: x * gamma(x) * real_inverse(x) == real_inverse(x) * x * gamma(x) = ring
        l1: real_inverse(x) * x * gamma(x) == 1 * gamma(x) = by(xi)
        l2: 1 * gamma(x) == gamma(x) = L.real_mul_lid
        a1: gamma(x) == gamma(x + 1) / x = by(d, c, l1, l2)
    return auto


@theorem(theory="realgamma")
def gamma_recurrence(x: real):
    show(gamma(x + 1) == IF(x == 0, 1, x * gamma(x)))
    if x == 0:
        g: gamma(1) == 1 = L.gamma_1
        z: x + 1 == real(1) = by(linarith, x == 0)
        g1: gamma(x + 1) == 1 = by(z, g)
        v: IF(x == 0, 1, x * gamma(x)) == 1 = L.if_P
        a0: gamma(x + 1) == IF(x == 0, 1, x * gamma(x)) = by(g1, v)
    else:
        s: gamma(x + 1) == x * gamma(x) = L.gamma_shift_limit
        w: IF(x == 0, 1, x * gamma(x)) == x * gamma(x) = L.if_not_P
        a1: gamma(x + 1) == IF(x == 0, 1, x * gamma(x)) = by(s, w)
    return auto


@theorem(theory="realgamma")
def gamma_fact(n: nat):
    show(gamma(real(n + 1)) == real(fact(n)))

    def q(n):
        return gamma(real(Suc(n))) == real(fact(n))

    n1: real(Suc(0)) == real(1) = by(arith)
    g: gamma(1) == 1 = L.gamma_1
    fa: fact(0) == 1 = L.fact_def_1
    f0: real(fact(0)) == real(1) = by(fa, arith)
    q0: q(0) = by(auto, n1, g, f0)
    for n in nat:
        if q(n):
            es: real(Suc(Suc(n))) == real(Suc(n)) + real(1) = L.real_of_nat_Suc
            nz: ~(real(Suc(n)) == real(0)) = by(arith)
            r: gamma(real(Suc(n)) + 1) == real(Suc(n)) * gamma(real(Suc(n))) = L.gamma_shift_limit
            fs: real(fact(Suc(n))) == real(Suc(n)) * real(fact(n)) = L.real_of_nat_fact_Suc
            nx: q(Suc(n)) = by(es, r, q(n), fs)
    for n in nat:
        assert q(n), by(induct(n))
    qs: all(q(n) for n in nat) = auto
    a: n + 1 == Suc(n) = by(arith)
    qn: q(n) = qs
    return by(a, qn)


@theorem(theory="realgamma")
def product_natseg_zero(f: Fn[nat, real]):
    show(product(nat_interval(0, 0), f) == f(0))
    c: nat_interval(0, 0) == IF(0 == 0, {0}, Set[nat]()) = L.natseg_0
    t: 0 == 0 = by(arith)
    v: IF(0 == 0, {0}, Set[nat]()) == {0} = L.if_P
    fin: finite(Set[nat]()) = L.finite_empty
    ni: ~(0 in Set[nat]()) = L.member_empty
    p: product(insert(0, Set[nat]()), f) == f(0) * product(Set[nat](), f) = by(L.product_insert, L.if_not_P)
    e: product(Set[nat](), f) == 1 = L.product_empty
    z: f(0) * 1 == f(0) = L.real_mul_rid
    return by(c, v, p, e, z)


NEW += [
    ("gamma_prod_shift", {
     "name": "product_natseg_one_empty", "ty": "thm",
     "vars": {"f": "nat ⇒ real"},
     "prop": "product ({1..0}) f = 1"}),
    ("sin_product", {
     "name": "wallis_prod", "ty": "thm",
     "vars": {"n": "nat"},
     "prop": "product ({1..n}) (λk. 2 * of_nat k / (2 * of_nat k - 1) * (2 * of_nat k) / (2 * of_nat k + 1)) * product ({1..n}) (λm. 1 - (pi / 2 / (pi * of_nat m)) ^ (2::nat)) = 1"}),
]


@theorem(theory="realgamma")
def product_natseg_one_empty(f: Fn[nat, real]):
    show(product(nat_interval(1, 0), f) == 1)
    lt: 0 < 1 = by(arith)
    e0: nat_interval(1, 0) == Set[nat]() = L.natseg_emptyI
    p: product(Set[nat](), f) == 1 = L.product_empty
    return by(e0, p)


@theorem(theory="realgamma")
def wallis_prod(n: nat):
    show(product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1)) * product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2)) == 1)

    def A(n):
        return product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1))

    def Q(n):
        return product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))

    def q(n):
        return A(n) * Q(n) == 1

    a0: A(0) == 1 = L.product_natseg_one_empty
    b0: Q(0) == 1 = L.product_natseg_one_empty
    q0: q(0) = by(a0, b0, arith)
    pp: 0 < pi = L.pi_pos
    pz: ~(pi == 0) = by(arith, pp)
    for n in nat:
        if q(n):
            le: 1 <= Suc(n) = by(arith)
            sa: A(Suc(n)) == A(n) * (2 * real(Suc(n)) / (2 * real(Suc(n)) - 1) * (2 * real(Suc(n))) / (2 * real(Suc(n)) + 1)) = L.product_natseg_snoc
            sb: Q(Suc(n)) == Q(n) * (1 - power(pi / 2 / (pi * real(Suc(n))), 2)) = L.product_natseg_snoc
            ek: any(k == real(Suc(n)) for k in real) = by(witness=real(Suc(n)))
            k = choose(ek)
            ke: k == real(Suc(n)) = auto
            s1: real(1) <= real(Suc(n)) = by(arith)
            k1: 1 <= k = by(arith, ke, s1)
            nz: ~(k == 0) = by(arith, k1)
            n1: ~(2 * k - 1 == 0) = by(arith, k1)
            n2: ~(2 * k + 1 == 0) = by(arith, k1)
            a = real_inverse(2 * k - 1)
            b = real_inverse(2 * k + 1)
            c = real_inverse(k)
            d = real_inverse(pi)
            ia: a * (2 * k - 1) == 1 = L.real_mul_linv
            ib: b * (2 * k + 1) == 1 = L.real_mul_linv
            ic: c * k == 1 = L.real_mul_linv
            idd: d * pi == 1 = L.real_mul_linv
            nz2: ~(real(2) == 0) = by(arith)
            two: real_inverse(real(2)) * 2 == 1 = L.real_mul_linv
            h = real_inverse(real(2))
            ip: real_inverse(pi * k) == d * c = L.real_inv_mul
            y0: pi / 2 == pi * h = L.real_divide_def
            y0b: pi / 2 / (pi * k) == pi / 2 * real_inverse(pi * k) = L.real_divide_def
            y1: pi / 2 / (pi * k) == pi * h * (d * c) = by(y0b, y0, ip)
            y2: pi * h * (d * c) == (d * pi) * (h * c) = ring
            y2b: (d * pi) * (h * c) == 1 * (h * c) = by(idd)
            y2c: 1 * (h * c) == h * c = ring
            y3: pi / 2 / (pi * k) == h * c = by(y1, y2, y2b, y2c)
            t1: power(h * c, 2) == h * c * (h * c) = L.real_pow_2
            t: 1 - power(pi / 2 / (pi * k), 2) == 1 - h * c * (h * c) = by(y3, t1)
            w1: 2 * k / (2 * k - 1) == 2 * k * a = L.real_divide_def
            w2: 2 * k / (2 * k - 1) * (2 * k) / (2 * k + 1) == 2 * k / (2 * k - 1) * (2 * k) * b = L.real_divide_def
            w: 2 * k / (2 * k - 1) * (2 * k) / (2 * k + 1) == 2 * k * a * (2 * k) * b = by(w2, w1)
            m1: 2 * k * a * (2 * k) * b * (1 - h * c * (h * c)) == a * b * (4 * (k * k) - (h * 2) * (h * 2) * (c * k) * (c * k)) = ring
            m2a: a * b * (4 * (k * k) - (h * 2) * (h * 2) * (c * k) * (c * k)) == a * b * (4 * (k * k) - 1 * 1 * 1 * 1) = by(two, ic)
            m2b: a * b * (4 * (k * k) - 1 * 1 * 1 * 1) == a * b * (4 * (k * k) - 1) = ring
            m2: a * b * (4 * (k * k) - (h * 2) * (h * 2) * (c * k) * (c * k)) == a * b * (4 * (k * k) - 1) = by(m2a, m2b)
            m3: a * b * (4 * (k * k) - 1) == (a * (2 * k - 1)) * (b * (2 * k + 1)) = ring
            m4: (a * (2 * k - 1)) * (b * (2 * k + 1)) == 1 * 1 = by(ia, ib)
            m5: 1 * 1 == real(1) = ring
            v1: 2 * k / (2 * k - 1) * (2 * k) / (2 * k + 1) * (1 - power(pi / 2 / (pi * k), 2)) == 2 * k * a * (2 * k) * b * (1 - h * c * (h * c)) = by(w, t)
            wt: 2 * k / (2 * k - 1) * (2 * k) / (2 * k + 1) * (1 - power(pi / 2 / (pi * k), 2)) == 1 = by(v1, m1, m2, m3, m4, m5)
            wt2: 2 * real(Suc(n)) / (2 * real(Suc(n)) - 1) * (2 * real(Suc(n))) / (2 * real(Suc(n)) + 1) * (1 - power(pi / 2 / (pi * real(Suc(n))), 2)) == 1 = by(ke, wt)
            W = 2 * real(Suc(n)) / (2 * real(Suc(n)) - 1) * (2 * real(Suc(n))) / (2 * real(Suc(n)) + 1)
            V = 1 - power(pi / 2 / (pi * real(Suc(n))), 2)
            r1: A(Suc(n)) * Q(Suc(n)) == (A(n) * W) * (Q(n) * V) = by(sa, sb)
            r2: (A(n) * W) * (Q(n) * V) == (A(n) * Q(n)) * (W * V) = ring
            r3: (A(n) * Q(n)) * (W * V) == 1 * 1 = by(q(n), wt2)
            nx: q(Suc(n)) = by(r1, r2, r3, m5)
    for n in nat:
        assert q(n), by(induct(n))
    qs: all(q(n) for n in nat) = auto
    return qs


@theorem(theory="realgamma")
def wallis_alt():
    show(tendsto_real(lambda n: product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1)), pi / 2, sequentially))
    s: tendsto_real(lambda n: pi / 2 * product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2)), sin(pi / 2), sequentially) = L.sin_product
    s2: sin(1 / 2 * pi + 0) == cos(0) = L.sin_periodic_pi_div2
    c0: cos(0) == 1 = L.real_cos_0
    a1: 1 / 2 * pi + 0 == pi / 2 = by(linarith)
    s1: sin(pi / 2) == 1 = by(a1, s2, c0)
    t: tendsto_real(lambda n: pi / 2 * product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2)), 1, sequentially) = by(s1, s)
    pp: 0 < pi = L.pi_pos
    hp: 0 < pi / 2 = by(arith, pp)
    i: real_inverse(pi / 2) * (pi / 2) == 1 = by(L.real_mul_linv, arith)
    m: tendsto_real(lambda n: real_inverse(pi / 2) * (pi / 2 * product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))), real_inverse(pi / 2) * 1, sequentially) = L.reallim_lmul
    for n in nat:
        if 0 <= n:
            Qn = product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))
            e1: real_inverse(pi / 2) * (pi / 2 * Qn) == (real_inverse(pi / 2) * (pi / 2)) * Qn = ring
            e2: (real_inverse(pi / 2) * (pi / 2)) * Qn == 1 * Qn = by(i)
            e3: 1 * Qn == Qn = ring
            fin: real_inverse(pi / 2) * (pi / 2 * product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))) == product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2)) = by(e1, e2, e3)
    q: tendsto_real(lambda n: product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2)), real_inverse(pi / 2) * 1, sequentially) = L.seq_eventually_eq(fin, m)
    nz: ~(real_inverse(pi / 2) * 1 == 0) = by(arith, L.real_lt_inv(hp))
    v: tendsto_real(lambda n: real_inverse(product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))), real_inverse(real_inverse(pi / 2) * 1), sequentially) = L.reallim_inverse
    r1: real_inverse(pi / 2) * 1 == real_inverse(pi / 2) = L.real_mul_rid
    r2: real_inverse(real_inverse(pi / 2)) == pi / 2 = L.real_inv_inv
    v2: tendsto_real(lambda n: real_inverse(product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))), pi / 2, sequentially) = by(r1, r2, v)
    for n in nat:
        if 0 <= n:
            w: product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1)) * product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2)) == 1 = L.wallis_prod
            Ae = product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1))
            Qe = product(nat_interval(1, n), lambda m: 1 - power(pi / 2 / (pi * real(m)), 2))
            if Qe == 0:
                zz: Ae * Qe == Ae * 0 = by(Qe == 0)
                zr: Ae * 0 == 0 = ring
                assert False, by(arith, w, zz, zr)
            qz: ~(Qe == 0) = auto
            qi: real_inverse(Qe) * Qe == 1 = L.real_mul_linv
            x1: real_inverse(Qe) * (Ae * Qe) == Ae * (real_inverse(Qe) * Qe) = ring
            x2: real_inverse(Qe) * (Ae * Qe) == real_inverse(Qe) * 1 = by(w)
            x3: Ae * (real_inverse(Qe) * Qe) == Ae * 1 = by(qi)
            x4: real_inverse(Qe) * 1 == real_inverse(Qe) = ring
            x5: Ae * 1 == Ae = ring
            eq: real_inverse(Qe) == Ae = by(x1, x2, x3, x4, x5)
    return L.seq_eventually_eq(eq, v2)


@theorem(theory="realgamma")
def wallis():
    show(tendsto_real(lambda n: power(power(real(2), n) * real(fact(n)), 4) / (real(fact(2 * n)) * real(fact(2 * n + 1))), pi / 2, sequentially))
    l: tendsto_real(lambda n: product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1)), pi / 2, sequentially) = L.wallis_alt

    def A(n):
        return product(nat_interval(1, n), lambda k: 2 * real(k) / (2 * real(k) - 1) * (2 * real(k)) / (2 * real(k) + 1))

    def q(n):
        return A(n) * (real(fact(2 * n)) * real(fact(Suc(2 * n)))) == power(power(real(2), n) * real(fact(n)), 4)

    a0: A(0) == 1 = L.product_natseg_one_empty
    f00: fact(0) == 1 = L.fact_def_1
    z0: 2 * 0 == 0 = by(arith)
    f1: fact(Suc(0)) == Suc(0) * fact(0) = L.fact_def_2
    f10: fact(Suc(0)) == 1 = by(arith, f1, f00)
    r0: real(fact(0)) == 1 = by(arith, f00)
    r1: real(fact(Suc(0))) == 1 = by(arith, f10)
    p0: power(real(2), 0) == 1 = L.real_nat_power_def_1
    p1: power(real(1), 4) == 1 = L.real_pow_one
    l0: A(0) * (real(fact(2 * 0)) * real(fact(Suc(2 * 0)))) == 1 * (1 * 1) = by(a0, z0, r0, r1)
    l1: power(real(2), 0) * real(fact(0)) == 1 * 1 = by(p0, r0)
    l2: 1 * 1 == real(1) = ring
    l3: 1 * (1 * 1) == real(1) = ring
    l4: power(power(real(2), 0) * real(fact(0)), 4) == 1 = by(l1, l2, p1)
    q0: q(0) = by(l0, l3, l4)
    for n in nat:
        if q(n):
            le: 1 <= Suc(n) = by(arith)
            sa: A(Suc(n)) == A(n) * (2 * real(Suc(n)) / (2 * real(Suc(n)) - 1) * (2 * real(Suc(n))) / (2 * real(Suc(n)) + 1)) = L.product_natseg_snoc
            t2: 2 * Suc(n) == Suc(Suc(2 * n)) = by(arith)
            fa: real(fact(Suc(Suc(2 * n)))) == real(Suc(Suc(2 * n))) * real(fact(Suc(2 * n))) = L.real_of_nat_fact_Suc
            fb: real(fact(Suc(2 * n))) == real(Suc(2 * n)) * real(fact(2 * n)) = L.real_of_nat_fact_Suc
            fc: real(fact(Suc(Suc(Suc(2 * n))))) == real(Suc(Suc(Suc(2 * n)))) * real(fact(Suc(Suc(2 * n)))) = L.real_of_nat_fact_Suc
            fn: real(fact(Suc(n))) == real(Suc(n)) * real(fact(n)) = L.real_of_nat_fact_Suc
            ek: any(k == real(Suc(n)) for k in real) = by(witness=real(Suc(n)))
            k = choose(ek)
            ke: k == real(Suc(n)) = auto
            e1: real(Suc(Suc(2 * n))) == 2 * k = by(arith, ke)
            e2: real(Suc(2 * n)) == 2 * k - 1 = by(arith, ke)
            e3: real(Suc(Suc(Suc(2 * n)))) == 2 * k + 1 = by(arith, ke)
            s1: real(1) <= real(Suc(n)) = by(arith)
            k1: 1 <= k = by(arith, ke, s1)
            n1: ~(2 * k - 1 == 0) = by(arith, k1)
            n2: ~(2 * k + 1 == 0) = by(arith, k1)
            a = real_inverse(2 * k - 1)
            b = real_inverse(2 * k + 1)
            ia: a * (2 * k - 1) == 1 = L.real_mul_linv
            ib: b * (2 * k + 1) == 1 = L.real_mul_linv
            w1: 2 * k / (2 * k - 1) == 2 * k * a = L.real_divide_def
            w2: 2 * k / (2 * k - 1) * (2 * k) / (2 * k + 1) == 2 * k / (2 * k - 1) * (2 * k) * b = L.real_divide_def
            w: 2 * k / (2 * k - 1) * (2 * k) / (2 * k + 1) == 2 * k * a * (2 * k) * b = by(w2, w1)
            F0 = real(fact(2 * n))
            F1 = real(fact(Suc(2 * n)))
            N = real(fact(n))
            T = power(real(2), n)
            g1: real(fact(2 * Suc(n))) == 2 * k * F1 = by(t2, fa, e1)
            g2: real(fact(Suc(2 * Suc(n)))) == (2 * k + 1) * (2 * k * F1) = by(t2, fc, fa, e3, e1)
            g3: real(fact(Suc(n))) == k * N = by(fn, ke)
            g4: power(real(2), Suc(n)) == 2 * T = L.real_nat_power_def_2
            h1a: 2 * T * (k * N) == 2 * k * (T * N) = ring
            h1b: power(2 * k * (T * N), 4) == power(2 * k, 4) * power(T * N, 4) = L.real_pow_mul
            h1: power(2 * T * (k * N), 4) == power(2 * k, 4) * power(T * N, 4) = by(h1a, h1b)
            h2: power(2 * k, 4) == 2 * k * (2 * k) * (2 * k) * (2 * k) = ring
            F1e: F1 == (2 * k - 1) * F0 = by(fb, e2)
            lhs: A(Suc(n)) * (real(fact(2 * Suc(n))) * real(fact(Suc(2 * Suc(n))))) == A(n) * (2 * k * a * (2 * k) * b) * (2 * k * F1 * ((2 * k + 1) * (2 * k * F1))) = by(sa, ke, w, g1, g2)
            m1: A(n) * (2 * k * a * (2 * k) * b) * (2 * k * F1 * ((2 * k + 1) * (2 * k * ((2 * k - 1) * F0)))) == 2 * k * (2 * k) * (2 * k) * (2 * k) * (A(n) * (F0 * F1)) * ((a * (2 * k - 1)) * (b * (2 * k + 1))) = ring
            x1: 2 * k * F1 * ((2 * k + 1) * (2 * k * F1)) == 2 * k * F1 * ((2 * k + 1) * (2 * k * ((2 * k - 1) * F0))) = by(F1e)
            x2: A(Suc(n)) * (real(fact(2 * Suc(n))) * real(fact(Suc(2 * Suc(n))))) == 2 * k * (2 * k) * (2 * k) * (2 * k) * (A(n) * (F0 * F1)) * ((a * (2 * k - 1)) * (b * (2 * k + 1))) = by(lhs, x1, m1)
            x3a: (a * (2 * k - 1)) * (b * (2 * k + 1)) == 1 * 1 = by(ia, ib)
            x3b: 1 * 1 == real(1) = ring
            x3: (a * (2 * k - 1)) * (b * (2 * k + 1)) == 1 = by(x3a, x3b)
            y1: 2 * k * (2 * k) * (2 * k) * (2 * k) * (A(n) * (F0 * F1)) * ((a * (2 * k - 1)) * (b * (2 * k + 1))) == power(2 * k, 4) * power(T * N, 4) * 1 = by(h2, q(n), x3)
            y2: power(2 * k, 4) * power(T * N, 4) * 1 == power(2 * k, 4) * power(T * N, 4) = L.real_mul_rid
            x4: A(Suc(n)) * (real(fact(2 * Suc(n))) * real(fact(Suc(2 * Suc(n))))) == power(2 * k, 4) * power(T * N, 4) = by(x2, y1, y2)
            x5: power(power(real(2), Suc(n)) * real(fact(Suc(n))), 4) == power(2 * k, 4) * power(T * N, 4) = by(g3, g4, h1)
            nx: q(Suc(n)) = by(x4, x5)
    for n in nat:
        assert q(n), by(induct(n))
    qs: all(q(n) for n in nat) = auto
    for n in nat:
        if 0 <= n:
            qn: q(n) = qs
            es: 2 * n + 1 == Suc(2 * n) = by(arith)
            p0n: real(0) < real(fact(2 * n)) = L.real_of_nat_fact_pos
            p1n: real(0) < real(fact(Suc(2 * n))) = L.real_of_nat_fact_pos
            pp: 0 < real(fact(2 * n)) * real(fact(Suc(2 * n))) = L.real_lt_mul
            dz: ~(real(fact(2 * n)) * real(fact(Suc(2 * n))) == 0) = by(arith, pp)
            D = real(fact(2 * n)) * real(fact(Suc(2 * n)))
            di: real_inverse(D) * D == 1 = L.real_mul_linv
            E = power(power(real(2), n) * real(fact(n)), 4)
            dd: E / D == E * real_inverse(D) = L.real_divide_def
            d2: E * real_inverse(D) == A(n) * D * real_inverse(D) = by(qn)
            c: A(n) * D * real_inverse(D) == A(n) * (real_inverse(D) * D) = ring
            d3: A(n) * (real_inverse(D) * D) == A(n) * 1 = by(di)
            d4: A(n) * 1 == A(n) = L.real_mul_rid
            ft: real(fact(2 * n + 1)) == real(fact(Suc(2 * n))) = by(es)
            fin: A(n) == power(power(real(2), n) * real(fact(n)), 4) / (real(fact(2 * n)) * real(fact(2 * n + 1))) = by(dd, d2, c, d3, d4, ft)
    return L.seq_eventually_eq(fin, l)


NEW += [
    ("product_natseg_one_empty", {
     "name": "product_natseg_one_zero", "ty": "thm",
     "vars": {"f": "nat ⇒ real", "m": "nat", "n": "nat"},
     "prop": "f m = 0 ⟶ 1 ≤ m ⟶ m ≤ n ⟶ product ({1..n}) f = 0"}),
]


@theorem(theory="realgamma")
def product_natseg_one_zero(f: Fn[nat, real], m: nat, n: nat):
    given(h0=f(m) == 0, h1=1 <= m, h2=m <= n)
    show(product(nat_interval(1, n), f) == 0)

    def q(k: nat):
        return implies(m <= k, product(nat_interval(1, k), f) == 0)

    lt: ~(m <= 0) = by(arith, h1)
    q0: q(0) = auto
    for k in nat:
        if q(k):
            if m <= Suc(k):
                le: 1 <= Suc(k) = by(arith)
                sn: product(nat_interval(1, Suc(k)), f) == product(nat_interval(1, k), f) * f(Suc(k)) = L.product_natseg_snoc
                if m <= k:
                    z: product(nat_interval(1, k), f) == 0 = by(q(k), m <= k)
                    z1: product(nat_interval(1, k), f) * f(Suc(k)) == 0 * f(Suc(k)) = by(z)
                    z2: 0 * f(Suc(k)) == 0 = ring
                    a1: product(nat_interval(1, Suc(k)), f) == 0 = by(sn, z1, z2)
                else:
                    e: m == Suc(k) = by(arith, m <= Suc(k), ~(m <= k))
                    w: f(Suc(k)) == 0 = by(h0, e)
                    z3: product(nat_interval(1, k), f) * f(Suc(k)) == product(nat_interval(1, k), f) * 0 = by(w)
                    z4: product(nat_interval(1, k), f) * 0 == 0 = ring
                    a2: product(nat_interval(1, Suc(k)), f) == 0 = by(sn, z3, z4)
                a3: product(nat_interval(1, Suc(k)), f) == 0 = auto
    for k in nat:
        assert q(k), by(induct(k))
    qs: all(q(k) for k in nat) = auto
    fin: product(nat_interval(1, n), f) == 0 = by(qs, h2)
    return fin


@theorem(theory="realgamma")
def sin_product(x: real):
    show(tendsto_real(lambda n: x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)), sin(x), sequentially))
    pp: 0 < pi = L.pi_pos
    pz: ~(pi == 0) = by(arith, pp)

    def P(n):
        return product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2))

    if sin(x) == 0:
        sz: (sin(x) == 0) == (any(x == real(k) * pi for k in nat) or any(x == -(real(k) * pi) for k in nat)) = L.sin_zero_pi
        cs: any(x == real(k) * pi for k in nat) or any(x == -(real(k) * pi) for k in nat) = by(auto, sz, sin(x) == 0)
        if any(x == real(k) * pi for k in nat):
            k1 = choose(any(x == real(k) * pi for k in nat))
            h1: x == real(k1) * pi
            ex: any(x == real(k) * pi or x == -(real(k) * pi) for k in nat) = by(auto, h1, witness=k1)
        elif any(x == -(real(k) * pi) for k in nat):
            k2 = choose(any(x == -(real(k) * pi) for k in nat))
            h2: x == -(real(k2) * pi)
            ex: any(x == real(k) * pi or x == -(real(k) * pi) for k in nat) = by(auto, h2, witness=k2)
        k = choose(ex)
        xk: x == real(k) * pi or x == -(real(k) * pi) = auto
        if k == 0:
            k0: real(k) == 0 = by(arith, k == 0)
            ka: real(k) * pi == 0 * pi = by(k0)
            kb: 0 * pi == real(0) = ring
            kc: real(k) * pi == 0 = by(ka, kb)
            x0: x == 0 = by(arith, xk, kc)
            for n in nat:
                if 0 <= n:
                    v: x * P(n) == 0 * P(n) = by(x0)
                    v2: 0 * P(n) == 0 = ring
                    v3: sin(x) == x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)) = by(v, v2, sin(x) == 0)
                    fin: sin(x) == x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)) = v3
            c1: tendsto_real(lambda n: sin(x), sin(x), sequentially) = L.reallim_const
            r1: tendsto_real(lambda n: x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)), sin(x), sequentially) = L.seq_eventually_eq(fin, c1)
        else:
            k1: 1 <= k = by(arith, ~(k == 0))
            kp: real(1) <= real(k) = by(arith, k1)
            knz: ~(real(k) == 0) = by(arith, kp)
            ent: (pi * real(k) == 0) == (pi == 0 or real(k) == 0) = L.real_entire
            pk: ~(pi * real(k) == 0) = by(auto, ent, pz, knz)
            D = pi * real(k)
            di: real_inverse(D) * D == 1 = L.real_mul_linv
            if x == real(k) * pi:
                a1: x * x == (real(k) * pi) * (real(k) * pi) = by(x == real(k) * pi)
                a2: (real(k) * pi) * (real(k) * pi) == (pi * real(k)) * (pi * real(k)) = ring
                xs: x * x == D * D = by(a1, a2)
            elif x == -(real(k) * pi):
                b1: x * x == (-(real(k) * pi)) * (-(real(k) * pi)) = by(x == -(real(k) * pi))
                b2: (-(real(k) * pi)) * (-(real(k) * pi)) == (pi * real(k)) * (pi * real(k)) = ring
                xs: x * x == D * D = by(b1, b2)
            sq: power(x / (pi * real(k)), 2) == x / D * (x / D) = L.real_pow_2
            dv: x / D == x * real_inverse(D) = L.real_divide_def
            q1a: x / D * (x / D) == x * real_inverse(D) * (x * real_inverse(D)) = by(dv)
            q1b: x * real_inverse(D) * (x * real_inverse(D)) == (x * x) * (real_inverse(D) * real_inverse(D)) = ring
            q1: x / D * (x / D) == (x * x) * (real_inverse(D) * real_inverse(D)) = by(q1a, q1b)
            q2: (x * x) * (real_inverse(D) * real_inverse(D)) == (D * D) * (real_inverse(D) * real_inverse(D)) = by(xs)
            q3: (D * D) * (real_inverse(D) * real_inverse(D)) == (real_inverse(D) * D) * (real_inverse(D) * D) = ring
            q4: (real_inverse(D) * D) * (real_inverse(D) * D) == 1 * 1 = by(di)
            q5: 1 * 1 == real(1) = ring
            one: power(x / (pi * real(k)), 2) == 1 = by(sq, q1, q2, q3, q4, q5)
            fz: 1 - power(x / (pi * real(k)), 2) == 0 = by(arith, one)
            for n in nat:
                if k <= n:
                    z: P(n) == 0 = by(L.product_natseg_one_zero, fz, k1)
                    v: x * P(n) == x * 0 = by(z)
                    v2: x * 0 == 0 = ring
                    fin2: sin(x) == x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)) = by(v, v2, sin(x) == 0)
            c2: tendsto_real(lambda n: sin(x), sin(x), sequentially) = L.reallim_const
            r2: tendsto_real(lambda n: x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)), sin(x), sequentially) = L.seq_eventually_eq(fin2, c2)
        r3: tendsto_real(lambda n: x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)), sin(x), sequentially) = auto
    else:
        xnz: ~(x == 0) = by(auto, L.real_sin_0)
        ep: any(z == x / pi for z in real) = by(witness=x / pi)
        z = choose(ep)
        ze: z == x / pi = auto
        ipi: real_inverse(pi) * pi == 1 = L.real_mul_linv
        dz: x / pi == x * real_inverse(pi) = L.real_divide_def
        z1: z * pi == x * real_inverse(pi) * pi = by(ze, dz)
        z2a: x * real_inverse(pi) * pi == x * (real_inverse(pi) * pi) = ring
        z3: x * (real_inverse(pi) * pi) == x * 1 = by(ipi)
        z4: x * 1 == x = ring
        zp: z * pi == x = by(z1, z2a, z3, z4)
        znz: ~(z == 0) = by(auto, zp, xnz)

        def R(w: real, n: nat):
            return product(nat_interval(0, n), lambda m: w + real(m))

        def q(n):
            return R(z, n) * R(-z, n) == -(z * z) * (real(fact(n)) * real(fact(n))) * P(n)

        ek: any(k == 0 for k in nat) = by(witness=0)
        k = choose(ek)
        kz: k == 0 = auto
        ko: real(k) == 0 = by(arith, kz)
        a0: R(z, 0) == z + real(k) = by(L.product_natseg_zero, kz)
        b0: R(-z, 0) == -z + real(k) = by(L.product_natseg_zero, kz)
        p0: P(0) == 1 = L.product_natseg_one_empty
        fa0: fact(0) == 1 = L.fact_def_1
        f0: real(fact(0)) == 1 = by(arith, fa0)
        a1: R(z, 0) == z = by(arith, a0, ko)
        b1: R(-z, 0) == -z = by(arith, b0, ko)
        l0: R(z, 0) * R(-z, 0) == z * -z = by(a1, b1)
        r0: -(z * z) * (real(fact(0)) * real(fact(0))) * P(0) == -(z * z) * (1 * 1) * 1 = by(f0, p0)
        m0: -(z * z) * (1 * 1) * 1 == z * -z = ring
        q0: q(0) = by(l0, r0, m0)
        for n in nat:
            if q(n):
                le0: 0 <= Suc(n) = by(arith)
                le1: 1 <= Suc(n) = by(arith)
                sa: R(z, Suc(n)) == R(z, n) * (z + real(Suc(n))) = L.product_natseg_snoc
                sb: R(-z, Suc(n)) == R(-z, n) * (-z + real(Suc(n))) = L.product_natseg_snoc
                sp: P(Suc(n)) == P(n) * (1 - power(x / (pi * real(Suc(n))), 2)) = L.product_natseg_snoc
                fs: real(fact(Suc(n))) == real(Suc(n)) * real(fact(n)) = L.real_of_nat_fact_Suc
                ej: any(j == real(Suc(n)) for j in real) = by(witness=real(Suc(n)))
                j = choose(ej)
                je: j == real(Suc(n)) = auto
                s1: real(1) <= real(Suc(n)) = by(arith)
                j1: 1 <= j = by(arith, je, s1)
                jnz: ~(j == 0) = by(arith, j1)
                c = real_inverse(j)
                d = real_inverse(pi)
                jc: c * j == 1 = L.real_mul_linv
                D = pi * j
                iv: real_inverse(D) == d * c = L.real_inv_mul
                t0: x / D == x * real_inverse(D) = L.real_divide_def
                t1: x / D == x * (d * c) = by(t0, iv)
                t2: x * (d * c) == (z * pi) * (d * c) = by(zp)
                t3: (z * pi) * (d * c) == (d * pi) * (z * c) = ring
                t4: (d * pi) * (z * c) == 1 * (z * c) = by(ipi)
                t5: 1 * (z * c) == z * c = ring
                tt: x / D == z * c = by(t1, t2, t3, t4, t5)
                sq: power(x / D, 2) == x / D * (x / D) = L.real_pow_2
                sq2: power(x / D, 2) == z * c * (z * c) = by(sq, tt)
                m1: -(z * z) * (j * real(fact(n)) * (j * real(fact(n)))) * (P(n) * (1 - z * c * (z * c))) == -(z * z) * (real(fact(n)) * real(fact(n))) * P(n) * (j * j - (z * z) * (c * j) * (c * j)) = ring
                m2: -(z * z) * (real(fact(n)) * real(fact(n))) * P(n) * (j * j - (z * z) * (c * j) * (c * j)) == -(z * z) * (real(fact(n)) * real(fact(n))) * P(n) * (j * j - (z * z) * 1 * 1) = by(jc)
                m3: -(z * z) * (real(fact(n)) * real(fact(n))) * P(n) * (j * j - (z * z) * 1 * 1) == -(z * z) * (real(fact(n)) * real(fact(n))) * P(n) * ((z + j) * (-z + j)) = ring
                l1: R(z, Suc(n)) * R(-z, Suc(n)) == (R(z, n) * (z + j)) * (R(-z, n) * (-z + j)) = by(sa, sb, je)
                l2: (R(z, n) * (z + j)) * (R(-z, n) * (-z + j)) == (R(z, n) * R(-z, n)) * ((z + j) * (-z + j)) = ring
                l3: (R(z, n) * R(-z, n)) * ((z + j) * (-z + j)) == -(z * z) * (real(fact(n)) * real(fact(n))) * P(n) * ((z + j) * (-z + j)) = by(q(n))
                f1: real(fact(Suc(n))) == j * real(fact(n)) = by(fs, je)
                p1: P(Suc(n)) == P(n) * (1 - z * c * (z * c)) = by(sp, sq2, je)
                r1: -(z * z) * (real(fact(Suc(n))) * real(fact(Suc(n)))) * P(Suc(n)) == -(z * z) * (j * real(fact(n)) * (j * real(fact(n)))) * (P(n) * (1 - z * c * (z * c))) = by(f1, p1)
                nx: q(Suc(n)) = by(l1, l2, l3, m3, m2, m1, r1)
        for n in nat:
            assert q(n), by(induct(n))
        qs: all(q(n) for n in nat) = auto
        g1: tendsto_real(lambda n: power(real(n), z) * real(fact(n)) / product(nat_interval(0, n), lambda m: z + real(m)), gamma(z), sequentially) = L.gamma
        g2: tendsto_real(lambda n: power(real(n), -z) * real(fact(n)) / product(nat_interval(0, n), lambda m: -z + real(m)), gamma(-z), sequentially) = L.gamma
        gg: tendsto_real(lambda n: power(real(n), z) * real(fact(n)) / product(nat_interval(0, n), lambda m: z + real(m)) * (power(real(n), -z) * real(fact(n)) / product(nat_interval(0, n), lambda m: -z + real(m))), gamma(z) * gamma(-z), sequentially) = L.reallim_mul
        h: tendsto_real(lambda n: -(z * z) * (power(real(n), z) * real(fact(n)) / product(nat_interval(0, n), lambda m: z + real(m)) * (power(real(n), -z) * real(fact(n)) / product(nat_interval(0, n), lambda m: -z + real(m)))), -(z * z) * (gamma(z) * gamma(-z)), sequentially) = L.reallim_lmul
        for n in nat:
            if 1 <= n:
                en: any(p == real(n) for p in real) = by(witness=real(n))
                p = choose(en)
                pe: p == real(n) = auto
                s1: real(1) <= real(n) = by(arith)
                p1: 0 < p = by(arith, pe, s1)
                A = power(p, z)
                ng: power(p, -z) == real_inverse(A) = L.rpow_neg
                Ap: 0 < A = L.rpow_pos_lt
                Anz: ~(A == 0) = by(arith, Ap)
                Ai: real_inverse(A) * A == 1 = L.real_mul_linv
                F = real(fact(n))
                Fp: real(0) < F = L.real_of_nat_fact_pos
                Fnz: ~(F == 0) = by(arith, Fp)
                Fi: real_inverse(F) * F == 1 = L.real_mul_linv
                ent: (z * z == 0) == (z == 0 or z == 0) = L.real_entire
                z2: ~(z * z == 0) = by(auto, ent, znz)
                Z = z * z
                Zi: real_inverse(Z) * Z == 1 = L.real_mul_linv
                RR = R(z, n)
                SS = R(-z, n)
                qn: RR * SS == -Z * (F * F) * P(n) = qs
                iv: real_inverse(RR * SS) == real_inverse(RR) * real_inverse(SS) = L.real_inv_mul
                i1: real_inverse(-Z * (F * F) * P(n)) == real_inverse(-Z * (F * F)) * real_inverse(P(n)) = L.real_inv_mul
                i2: real_inverse(-Z * (F * F)) == real_inverse(-Z) * real_inverse(F * F) = L.real_inv_mul
                i3: real_inverse(-Z) == -real_inverse(Z) = L.real_inv_neg
                i4: real_inverse(F * F) == real_inverse(F) * real_inverse(F) = L.real_inv_mul
                key: real_inverse(RR) * real_inverse(SS) == -real_inverse(Z) * (real_inverse(F) * real_inverse(F)) * real_inverse(P(n)) = by(iv, qn, i1, i2, i3, i4)
                d1: power(p, z) * F / RR == A * F * real_inverse(RR) = L.real_divide_def
                d2: power(p, -z) * F / SS == power(p, -z) * F * real_inverse(SS) = L.real_divide_def
                v1: -Z * (A * F * real_inverse(RR) * (real_inverse(A) * F * real_inverse(SS))) == -Z * (F * F) * (real_inverse(A) * A) * (real_inverse(RR) * real_inverse(SS)) = ring
                v2: -Z * (F * F) * (real_inverse(A) * A) * (real_inverse(RR) * real_inverse(SS)) == -Z * (F * F) * 1 * (-real_inverse(Z) * (real_inverse(F) * real_inverse(F)) * real_inverse(P(n))) = by(Ai, key)
                v3: -Z * (F * F) * 1 * (-real_inverse(Z) * (real_inverse(F) * real_inverse(F)) * real_inverse(P(n))) == (real_inverse(Z) * Z) * (real_inverse(F) * F) * (real_inverse(F) * F) * real_inverse(P(n)) = ring
                v4: (real_inverse(Z) * Z) * (real_inverse(F) * F) * (real_inverse(F) * F) * real_inverse(P(n)) == 1 * 1 * 1 * real_inverse(P(n)) = by(Zi, Fi)
                v5: 1 * 1 * 1 * real_inverse(P(n)) == real_inverse(P(n)) = ring
                e1: power(p, z) * F / RR * (power(p, -z) * F / SS) == A * F * real_inverse(RR) * (real_inverse(A) * F * real_inverse(SS)) = by(d1, d2, ng)
                e2: -Z * (power(p, z) * F / RR * (power(p, -z) * F / SS)) == -Z * (A * F * real_inverse(RR) * (real_inverse(A) * F * real_inverse(SS))) = by(e1)
                e3: -Z * (power(p, z) * F / RR * (power(p, -z) * F / SS)) == real_inverse(P(n)) = by(e2, v1, v2, v3, v4, v5)
                fin: -(z * z) * (power(real(n), z) * real(fact(n)) / product(nat_interval(0, n), lambda m: z + real(m)) * (power(real(n), -z) * real(fact(n)) / product(nat_interval(0, n), lambda m: -z + real(m)))) == real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2))) = by(e3, pe)
        ip: tendsto_real(lambda n: real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2))), -(z * z) * (gamma(z) * gamma(-z)), sequentially) = L.seq_eventually_eq(fin, h)
        rf: gamma(z) * gamma(1 - z) == pi / sin(pi * z) = L.gamma_reflection
        nz1: ~(-z == 0) = by(arith, znz)
        rc: gamma(-z + 1) == -z * gamma(-z) = L.gamma_shift_limit
        s2: -z + 1 == 1 - z = ring
        rc2: gamma(1 - z) == -z * gamma(-z) = by(rc, s2)
        pz1: pi * z == z * pi = ring
        pz2: pi * z == x = by(pz1, zp)
        sp2: sin(pi * z) == sin(x) = by(pz2)
        dv: pi / sin(x) == pi * real_inverse(sin(x)) = L.real_divide_def
        L1: -(z * z) * (gamma(z) * gamma(-z)) == z * (gamma(z) * (-z * gamma(-z))) = ring
        L2: z * (gamma(z) * (-z * gamma(-z))) == z * (gamma(z) * gamma(1 - z)) = by(rc2)
        L3: z * (gamma(z) * gamma(1 - z)) == z * (pi * real_inverse(sin(x))) = by(rf, sp2, dv)
        L4: z * (pi * real_inverse(sin(x))) == (z * pi) * real_inverse(sin(x)) = ring
        L5: (z * pi) * real_inverse(sin(x)) == x * real_inverse(sin(x)) = by(zp)
        Lv: -(z * z) * (gamma(z) * gamma(-z)) == x * real_inverse(sin(x)) = by(L1, L2, L3, L4, L5)
        ip2: tendsto_real(lambda n: real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2))), x * real_inverse(sin(x)), sequentially) = by(Lv, ip)
        si: real_inverse(sin(x)) * sin(x) == 1 = L.real_mul_linv
        sinz: ~(real_inverse(sin(x)) == 0) = by(L.real_inv_eq_0)
        ent2: (x * real_inverse(sin(x)) == 0) == (x == 0 or real_inverse(sin(x)) == 0) = L.real_entire
        Lnz: ~(x * real_inverse(sin(x)) == 0) = by(auto, ent2, xnz, sinz)
        iip: tendsto_real(lambda n: real_inverse(real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)))), real_inverse(x * real_inverse(sin(x))), sequentially) = L.reallim_inverse
        for n in nat:
            if 0 <= n:
                ii: real_inverse(real_inverse(P(n))) == P(n) = L.real_inv_inv
                w: x * real_inverse(real_inverse(P(n))) == x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)) = by(ii)
                fin3: x * real_inverse(real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)))) == x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)) = w
        lm: tendsto_real(lambda n: x * real_inverse(real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)))), x * real_inverse(x * real_inverse(sin(x))), sequentially) = L.reallim_lmul
        w1: real_inverse(x * real_inverse(sin(x))) == real_inverse(x) * real_inverse(real_inverse(sin(x))) = L.real_inv_mul
        w2: real_inverse(real_inverse(sin(x))) == sin(x) = L.real_inv_inv
        xi: real_inverse(x) * x == 1 = L.real_mul_linv
        w3: x * (real_inverse(x) * sin(x)) == (real_inverse(x) * x) * sin(x) = ring
        w4: (real_inverse(x) * x) * sin(x) == 1 * sin(x) = by(xi)
        w5: 1 * sin(x) == sin(x) = ring
        lv: x * real_inverse(x * real_inverse(sin(x))) == sin(x) = by(w1, w2, w3, w4, w5)
        lm2: tendsto_real(lambda n: x * real_inverse(real_inverse(product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)))), sin(x), sequentially) = by(lv, lm)
        r4: tendsto_real(lambda n: x * product(nat_interval(1, n), lambda m: 1 - power(x / (pi * real(m)), 2)), sin(x), sequentially) = L.seq_eventually_eq(fin3, lm2)
    return auto


NEW += [
    ("product_natseg_one_zero", {
     "name": "gamma_weierstrass_prod", "ty": "thm",
     "vars": {"n": "nat", "x": "real"},
     "prop": "exp (-euler_mascheroni * x) / x * product ({1..n}) (λk. exp (x / of_nat k) / (1 + x / of_nat k)) = exp (x * sum ({1..n}) (λk. real_inverse (of_nat k)) - euler_mascheroni * x) * of_nat (fact n) * real_inverse (product ({0..n}) (λm. x + of_nat m))"}),
]


@theorem(theory="realgamma")
def gamma_weierstrass_prod(n: nat, x: real):
    show(exp(-euler_mascheroni * x) / x * product(nat_interval(1, n), lambda k: exp(x / real(k)) / (1 + x / real(k))) == exp(x * sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - euler_mascheroni * x) * real(fact(n)) * real_inverse(product(nat_interval(0, n), lambda m: x + real(m))))

    def P(n: nat):
        return product(nat_interval(1, n), lambda k: exp(x / real(k)) / (1 + x / real(k)))

    def H(n: nat):
        return sum(nat_interval(1, n), lambda k: real_inverse(real(k)))

    def R(n: nat):
        return product(nat_interval(0, n), lambda m: x + real(m))

    def q(k: nat):
        return exp(-euler_mascheroni * x) / x * P(k) == exp(x * H(k) - euler_mascheroni * x) * real(fact(k)) * real_inverse(R(k))

    ez: any(z == 0 for z in nat) = by(witness=0)
    z = choose(ez)
    zz: z == 0 = auto
    zo: real(z) == 0 = by(arith, zz)
    p0: P(0) == 1 = L.product_natseg_one_empty
    lt01: 0 < 1 = by(arith)
    e0: nat_interval(1, 0) == Set[nat]() = L.natseg_emptyI
    se: sum(Set[nat](), lambda k: real_inverse(real(k))) == real(0) = L.sum_empty
    h0: H(0) == real(0) = by(e0, se)
    r0a: R(0) == x + real(z) = by(L.product_natseg_zero, zz)
    r0: R(0) == x = by(arith, r0a, zo)
    fa0: fact(0) == 1 = L.fact_def_1
    f0: real(fact(0)) == 1 = by(arith, fa0)
    a1a: x * H(0) - euler_mascheroni * x == x * 0 - euler_mascheroni * x = by(h0)
    a1b: x * 0 - euler_mascheroni * x == -euler_mascheroni * x = ring
    a1: x * H(0) - euler_mascheroni * x == -euler_mascheroni * x = by(a1a, a1b)
    d1: exp(-euler_mascheroni * x) / x == exp(-euler_mascheroni * x) * real_inverse(x) = L.real_divide_def
    l1: exp(-euler_mascheroni * x) / x * P(0) == exp(-euler_mascheroni * x) * real_inverse(x) * 1 = by(d1, p0)
    r1: exp(x * H(0) - euler_mascheroni * x) * real(fact(0)) * real_inverse(R(0)) == exp(-euler_mascheroni * x) * 1 * real_inverse(x) = by(a1, f0, r0)
    m1: exp(-euler_mascheroni * x) * real_inverse(x) * 1 == exp(-euler_mascheroni * x) * 1 * real_inverse(x) = ring
    q0: q(0) = by(l1, r1, m1)
    for k in nat:
        if q(k):
            le0: 0 <= Suc(k) = by(arith)
            le1: 1 <= Suc(k) = by(arith)
            ej: any(j == real(Suc(k)) for j in real) = by(witness=real(Suc(k)))
            j = choose(ej)
            je: j == real(Suc(k)) = auto
            s1: real(1) <= real(Suc(k)) = by(arith)
            j1: 1 <= j = by(arith, je, s1)
            jnz: ~(j == 0) = by(arith, j1)
            c = real_inverse(j)
            jc: c * j == 1 = L.real_mul_linv
            sp: P(Suc(k)) == P(k) * (exp(x / real(Suc(k))) / (1 + x / real(Suc(k)))) = L.product_natseg_snoc
            sr: R(Suc(k)) == R(k) * (x + real(Suc(k))) = L.product_natseg_snoc
            sh: H(Suc(k)) == H(k) + real_inverse(real(Suc(k))) = by(L.sum_Suc_natseg, L.if_P, arith)
            fs: real(fact(Suc(k))) == real(Suc(k)) * real(fact(k)) = L.real_of_nat_fact_Suc
            dj: x / j == x * c = L.real_divide_def
            u1a: 1 + x / j == 1 + x * c = by(dj)
            u1b: (j + x) * c == c * j + x * c = ring
            u1c: c * j + x * c == 1 + x * c = by(jc)
            u1: 1 + x / j == (j + x) * c = by(u1a, u1b, u1c)
            u2: real_inverse((j + x) * c) == real_inverse(j + x) * real_inverse(c) = L.real_inv_mul
            u3: real_inverse(c) == j = L.real_inv_inv
            d2: exp(x / j) / (1 + x / j) == exp(x / j) * real_inverse(1 + x / j) = L.real_divide_def
            t: exp(x / j) / (1 + x / j) == exp(x * c) * (real_inverse(j + x) * j) = by(d2, dj, u1, u2, u3)
            tk: exp(x / real(Suc(k))) / (1 + x / real(Suc(k))) == exp(x * c) * (real_inverse(j + x) * j) = by(je, t)
            hk: H(Suc(k)) == H(k) + c = by(sh, je)
            a2a: x * H(Suc(k)) - euler_mascheroni * x == x * (H(k) + c) - euler_mascheroni * x = by(hk)
            a2b: x * (H(k) + c) - euler_mascheroni * x == (x * H(k) - euler_mascheroni * x) + x * c = ring
            a2: x * H(Suc(k)) - euler_mascheroni * x == (x * H(k) - euler_mascheroni * x) + x * c = by(a2a, a2b)
            ea: exp((x * H(k) - euler_mascheroni * x) + x * c) == exp(x * H(k) - euler_mascheroni * x) * exp(x * c) = L.real_exp_add
            a3: exp(x * H(Suc(k)) - euler_mascheroni * x) == exp(x * H(k) - euler_mascheroni * x) * exp(x * c) = by(a2, ea)
            fk: real(fact(Suc(k))) == j * real(fact(k)) = by(fs, je)
            c1: x + j == j + x = ring
            rk: R(Suc(k)) == R(k) * (j + x) = by(sr, je, c1)
            ri: real_inverse(R(k) * (j + x)) == real_inverse(R(k)) * real_inverse(j + x) = L.real_inv_mul
            rik: real_inverse(R(Suc(k))) == real_inverse(R(k)) * real_inverse(j + x) = by(rk, ri)
            E = exp(-euler_mascheroni * x) / x
            W = exp(x * c) * (real_inverse(j + x) * j)
            v1a: E * P(Suc(k)) == E * (P(k) * W) = by(sp, tk)
            v1b: E * (P(k) * W) == (E * P(k)) * W = ring
            v1: E * P(Suc(k)) == (E * P(k)) * (exp(x * c) * (real_inverse(j + x) * j)) = by(v1a, v1b)
            v2: (E * P(k)) * (exp(x * c) * (real_inverse(j + x) * j)) == (exp(x * H(k) - euler_mascheroni * x) * real(fact(k)) * real_inverse(R(k))) * (exp(x * c) * (real_inverse(j + x) * j)) = by(q(k))
            v3: (exp(x * H(k) - euler_mascheroni * x) * real(fact(k)) * real_inverse(R(k))) * (exp(x * c) * (real_inverse(j + x) * j)) == (exp(x * H(k) - euler_mascheroni * x) * exp(x * c)) * (j * real(fact(k))) * (real_inverse(R(k)) * real_inverse(j + x)) = ring
            v4: exp(x * H(Suc(k)) - euler_mascheroni * x) * real(fact(Suc(k))) * real_inverse(R(Suc(k))) == (exp(x * H(k) - euler_mascheroni * x) * exp(x * c)) * (j * real(fact(k))) * (real_inverse(R(k)) * real_inverse(j + x)) = by(a3, fk, rik)
            nx: q(Suc(k)) = by(v1, v2, v3, v4)
    for k in nat:
        assert q(k), by(induct(k))
    qs: all(q(k) for k in nat) = auto
    fin: q(n) = qs
    return fin


@theorem(theory="realgamma")
def gamma_weierstrass(x: real):
    show(tendsto_real(lambda n: exp(-euler_mascheroni * x) / x * product(nat_interval(1, n), lambda k: exp(x / real(k)) / (1 + x / real(k))), gamma(x), sequentially))

    def D(n: nat):
        return sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n))

    em: tendsto_real(lambda n: sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)), euler_mascheroni, sequentially) = L.euler_mascheroni
    cg: tendsto_real(lambda n: euler_mascheroni, euler_mascheroni, sequentially) = L.reallim_const
    d: tendsto_real(lambda n: sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni, euler_mascheroni - euler_mascheroni, sequentially) = L.reallim_sub
    gg: euler_mascheroni - euler_mascheroni == 0 = ring
    d0: tendsto_real(lambda n: sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni, 0, sequentially) = by(gg, d)
    dx: tendsto_real(lambda n: x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni), x * 0, sequentially) = L.reallim_lmul
    xz: x * 0 == real(0) = ring
    dx0: tendsto_real(lambda n: x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni), 0, sequentially) = by(xz, dx)
    ce: real_continuous(exp, atreal(0)) = L.real_continuous_at_exp
    ex: tendsto_real(lambda n: exp(x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni)), exp(0), sequentially) = L.reallim_real_continuous_function(ce, dx0)
    e1: exp(0) == 1 = L.real_exp_0
    ex1: tendsto_real(lambda n: exp(x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni)), 1, sequentially) = by(e1, ex)
    gl: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)), gamma(x), sequentially) = L.gamma
    pr: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * exp(x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni)), gamma(x) * 1, sequentially) = L.reallim_mul
    gm: gamma(x) * 1 == gamma(x) = L.real_mul_rid
    pr1: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * exp(x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni)), gamma(x), sequentially) = by(gm, pr)
    for n in nat:
        if 1 <= n:
            en: any(p == real(n) for p in real) = by(witness=real(n))
            p = choose(en)
            pe: p == real(n) = auto
            s1: real(1) <= real(n) = by(arith)
            p1: 0 < p = by(arith, pe, s1)
            H = sum(nat_interval(1, n), lambda k: real_inverse(real(k)))
            R = product(nat_interval(0, n), lambda m: x + real(m))
            F = real(fact(n))
            el: exp(log(p)) == p = L.exp_log
            rp: exp(log(p)) ^ x == exp(log(p) * x) = L.rpow_exp
            pw: power(p, x) == exp(log(p) * x) = by(el, rp)
            dv: power(p, x) * F / R == power(p, x) * F * real_inverse(R) = L.real_divide_def
            ea: exp(log(p) * x + x * (H - log(p) - euler_mascheroni)) == exp(log(p) * x) * exp(x * (H - log(p) - euler_mascheroni)) = L.real_exp_add
            a1: log(p) * x + x * (H - log(p) - euler_mascheroni) == x * H - euler_mascheroni * x = ring
            E2 = exp(x * (H - log(p) - euler_mascheroni))
            v1a: power(p, x) * F / R * E2 == exp(log(p) * x) * F * real_inverse(R) * E2 = by(dv, pw)
            v1b: exp(log(p) * x) * F * real_inverse(R) * E2 == (exp(log(p) * x) * E2) * F * real_inverse(R) = ring
            v1: power(p, x) * F / R * exp(x * (H - log(p) - euler_mascheroni)) == (exp(log(p) * x) * exp(x * (H - log(p) - euler_mascheroni))) * F * real_inverse(R) = by(v1a, v1b)
            v2: exp(log(p) * x) * exp(x * (H - log(p) - euler_mascheroni)) == exp(x * H - euler_mascheroni * x) = by(ea, a1)
            v3: power(p, x) * F / R * exp(x * (H - log(p) - euler_mascheroni)) == exp(x * H - euler_mascheroni * x) * F * real_inverse(R) = by(v1, v2)
            w: exp(-euler_mascheroni * x) / x * product(nat_interval(1, n), lambda k: exp(x / real(k)) / (1 + x / real(k))) == exp(x * H - euler_mascheroni * x) * F * real_inverse(R) = L.gamma_weierstrass_prod
            fin: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * exp(x * (sum(nat_interval(1, n), lambda k: real_inverse(real(k))) - log(real(n)) - euler_mascheroni)) == exp(-euler_mascheroni * x) / x * product(nat_interval(1, n), lambda k: exp(x / real(k)) / (1 + x / real(k))) = by(v3, w, pe)
    return L.seq_eventually_eq(fin, pr1)


@theorem(theory="realgamma")
def gamma_simple_poles(n: nat):
    show(tendsto_real(lambda x: (x + real(n)) * gamma(x), power(-real(1), n) / real(fact(n)), atreal(-real(n))))

    def q(k: nat):
        return tendsto_real(lambda x: (x + real(k)) * gamma(x), power(-real(1), k) / real(fact(k)), atreal(-real(k)))

    ez: any(z == 0 for z in nat) = by(witness=0)
    z = choose(ez)
    zz: z == 0 = auto
    zo: real(z) == 0 = by(arith, zz)
    # the base: x * gamma x = gamma (x + 1) tends to 1 at 0
    for m in nat:
        pm: real(0) <= real(m) = by(arith)
        pos1: ~(1 + real(m) == 0) = by(arith, pm)
    cg: real_continuous(gamma, atreal(1)) = L.real_continuous_atreal_gamma
    tg: tendsto_real(gamma, gamma(1), atreal(1)) = by(L.real_continuous_atreal, cg)
    g1: gamma(1) == 1 = L.gamma_1
    tg1: tendsto_real(gamma, 1, atreal(1)) = by(g1, tg)
    D1: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - 1), implies(abs(x - 1) < d, abs(gamma(x) - 1) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal, tg1)
    for e in real:
        if 0 < e:
            ed: any(0 < d and all(implies(0 < abs(x - 1), implies(abs(x - 1) < d, abs(gamma(x) - 1) < e)) for x in real) for d in real) = D1
            d = choose(ed)
            dp: 0 < d = auto
            hd: all(implies(0 < abs(x - 1), implies(abs(x - 1) < d, abs(gamma(x) - 1) < e)) for x in real) = auto
            for x in real:
                if 0 < abs(x - (-real(z))):
                    if abs(x - (-real(z))) < d:
                        s1: x - (-real(z)) == x + 1 - 1 = by(arith, zo)
                        a: 0 < abs(x + 1 - 1) = by(s1, 0 < abs(x - (-real(z))))
                        b: abs(x + 1 - 1) < d = by(s1, abs(x - (-real(z))) < d)
                        c: abs(gamma(x + 1) - 1) < e = hd
                        rec: gamma(x) == gamma(x + 1) / x = L.gamma_recurrence_alt
                        x0: ~(x == 0) = by(arith, zo, 0 < abs(x - (-real(z))))
                        xi: real_inverse(x) * x == 1 = L.real_mul_linv
                        dv: gamma(x + 1) / x == gamma(x + 1) * real_inverse(x) = L.real_divide_def
                        xz2: x + real(z) == x = by(arith, zo)
                        v1: (x + real(z)) * gamma(x) == x * (gamma(x + 1) * real_inverse(x)) = by(xz2, rec, dv)
                        v2: x * (gamma(x + 1) * real_inverse(x)) == (real_inverse(x) * x) * gamma(x + 1) = ring
                        v3: (real_inverse(x) * x) * gamma(x + 1) == 1 * gamma(x + 1) = by(xi)
                        v4: 1 * gamma(x + 1) == gamma(x + 1) = L.real_mul_lid
                        v5: (x + real(z)) * gamma(x) == gamma(x + 1) = by(v1, v2, v3, v4)
                        f1: fact(0) == 1 = L.fact_def_1
                        f2: real(fact(0)) == 1 = by(arith, f1)
                        p1: power(-real(1), 0) == 1 = L.real_nat_power_def_1
                        pz1: power(-real(1), z) == 1 = by(zz, p1)
                        fz1: real(fact(z)) == 1 = by(zz, f2)
                        dd: real(1) / 1 == 1 = L.real_div_1
                        fz: power(-real(1), z) / real(fact(z)) == 1 = by(pz1, fz1, dd)
                        r: abs((x + real(z)) * gamma(x) - power(-real(1), z) / real(fact(z))) < e = by(v5, fz, c)
            res0: any(0 < d1 and all(implies(0 < abs(x - (-real(z))), implies(abs(x - (-real(z))) < d1, abs((x + real(z)) * gamma(x) - power(-real(1), z) / real(fact(z))) < e)) for x in real) for d1 in real) = by(dp, r, witness=d)
    qz: q(z) = by(L.reallim_atreal, res0)
    q0: q(0) = by(qz, zz)
    for k in nat:
        if q(k):
            ih: all(implies(0 < e, any(0 < d and all(implies(0 < abs(x - (-real(k))), implies(abs(x - (-real(k))) < d, abs((x + real(k)) * gamma(x) - power(-real(1), k) / real(fact(k))) < e)) for x in real) for d in real)) for e in real) = by(L.reallim_atreal, q(k))
            es: real(Suc(k)) == real(k) + real(1) = L.real_of_nat_Suc
            L1 = power(-real(1), k) / real(fact(k))
            for e in real:
                if 0 < e:
                    ed: any(0 < d and all(implies(0 < abs(x - (-real(k))), implies(abs(x - (-real(k))) < d, abs((x + real(k)) * gamma(x) - L1) < e)) for x in real) for d in real) = ih
                    d = choose(ed)
                    dp: 0 < d = auto
                    hd: all(implies(0 < abs(x - (-real(k))), implies(abs(x - (-real(k))) < d, abs((x + real(k)) * gamma(x) - L1) < e)) for x in real) = auto
                    for x in real:
                        if 0 < abs(x - (-real(Suc(k)))):
                            if abs(x - (-real(Suc(k)))) < d:
                                s1: x - (-real(Suc(k))) == x + 1 - (-real(k)) = by(arith, es)
                                a: 0 < abs(x + 1 - (-real(k))) = by(s1, 0 < abs(x - (-real(Suc(k)))))
                                b: abs(x + 1 - (-real(k))) < d = by(s1, abs(x - (-real(Suc(k)))) < d)
                                c: abs((x + 1 + real(k)) * gamma(x + 1) - L1) < e = hd
                    res1: any(0 < d1 and all(implies(0 < abs(x - (-real(Suc(k)))), implies(abs(x - (-real(Suc(k)))) < d1, abs((x + 1 + real(k)) * gamma(x + 1) - L1) < e)) for x in real) for d1 in real) = by(dp, c, witness=d)
            shifted: tendsto_real(lambda x: (x + 1 + real(k)) * gamma(x + 1), L1, atreal(-real(Suc(k)))) = by(L.reallim_atreal, res1)
            idl: tendsto_real(lambda x: x, -real(Suc(k)), atreal(-real(Suc(k)))) = L.reallim_atreal_id
            s2: real(0) <= real(k) = by(arith)
            nz: ~(-real(Suc(k)) == 0) = by(arith, es, s2)
            prd: tendsto_real(Fn[real, real](lambda x: (x + 1 + real(k)) * gamma(x + 1) / x), L1 / (-real(Suc(k))), atreal(-real(Suc(k)))) = L.reallim_div
            for x in real:
                rec: gamma(x) == gamma(x + 1) / x = L.gamma_recurrence_alt
                dv: gamma(x + 1) / x == gamma(x + 1) * real_inverse(x) = L.real_divide_def
                dv2: (x + 1 + real(k)) * gamma(x + 1) / x == (x + 1 + real(k)) * gamma(x + 1) * real_inverse(x) = L.real_divide_def
                c1: x + real(Suc(k)) == x + 1 + real(k) = by(arith, es)
                v1: (x + real(Suc(k))) * gamma(x) == (x + 1 + real(k)) * (gamma(x + 1) * real_inverse(x)) = by(c1, rec, dv)
                v2: (x + 1 + real(k)) * (gamma(x + 1) * real_inverse(x)) == (x + 1 + real(k)) * gamma(x + 1) * real_inverse(x) = ring
                eqf: (x + 1 + real(k)) * gamma(x + 1) / x == (x + real(Suc(k))) * gamma(x) = by(v1, v2, dv2)
            fe: Fn[real, real](lambda x: (x + 1 + real(k)) * gamma(x + 1) / x) == Fn[real, real](lambda x: (x + real(Suc(k))) * gamma(x)) = L.extension
            prd2: tendsto_real(lambda x: (x + real(Suc(k))) * gamma(x), L1 / (-real(Suc(k))), atreal(-real(Suc(k)))) = by(fe, prd)
            pw: power(-real(1), Suc(k)) == -real(1) * power(-real(1), k) = L.real_nat_power_def_2
            fs: real(fact(Suc(k))) == real(Suc(k)) * real(fact(k)) = L.real_of_nat_fact_Suc
            F = real(fact(k))
            m = real(Suc(k))
            w1: L1 == power(-real(1), k) * real_inverse(F) = L.real_divide_def
            w2a: L1 / (-m) == L1 * real_inverse(-m) = L.real_divide_def
            w2: real_inverse(-m) == -real_inverse(m) = L.real_inv_neg
            w3: power(-real(1), Suc(k)) / real(fact(Suc(k))) == power(-real(1), Suc(k)) * real_inverse(real(fact(Suc(k)))) = L.real_divide_def
            w4: real_inverse(m * F) == real_inverse(m) * real_inverse(F) = L.real_inv_mul
            w5: power(-real(1), Suc(k)) / real(fact(Suc(k))) == (-real(1) * power(-real(1), k)) * (real_inverse(m) * real_inverse(F)) = by(w3, pw, fs, w4)
            w6: (-real(1) * power(-real(1), k)) * (real_inverse(m) * real_inverse(F)) == (power(-real(1), k) * real_inverse(F)) * (-real_inverse(m)) = ring
            val: L1 / (-m) == power(-real(1), Suc(k)) / real(fact(Suc(k))) = by(w2a, w1, w2, w5, w6)
            nx: q(Suc(k)) = by(val, prd2)
    for k in nat:
        assert q(k), by(induct(k))
    qs: all(q(k) for k in nat) = auto
    fin: q(n) = qs
    return fin


NEW += [
    ("gamma_weierstrass_prod", {
     "name": "gamma_log_convex_inverse", "ty": "thm",
     "vars": {"m": "real", "s": "real set"},
     "prop": "0 ≤ m ⟶ (∀x. x ∈ s ⟶ 0 < x) ⟶ real_log_convex_on (λx. real_inverse (x + m)) s"}),
    ("gamma_log_convex_inverse", {
     "name": "gamma_log_convex_inverse_prod", "ty": "thm",
     "vars": {"n": "nat", "s": "real set"},
     "prop": "(∀x. x ∈ s ⟶ 0 < x) ⟶ real_log_convex_on (λx. real_inverse (product ({0..n}) (λm. x + of_nat m))) s"}),
]


@theorem(theory="realgamma")
def gamma_log_convex_inverse(m: real, s: Set[real]):
    given(hm=0 <= m, hs=all(implies(x in s, 0 < x) for x in real))
    show(real_log_convex_on(lambda x: real_inverse(x + m), s))
    sub: {t for t in real if 0 < t} <= {t for t in real if 0 < t} = L.subset_refl
    cv: real_convex_on(lambda t: -log(t), {t for t in real if 0 < t}) = L.real_convex_on_log
    C: all(all(all(all(implies(a in {t for t in real if 0 < t}, implies(b in {t for t in real if 0 < t}, implies(0 <= u, implies(0 <= v, implies(u + v == 1, -log(u * a + v * b) <= u * -log(a) + v * -log(b)))))) for v in real) for u in real) for b in real) for a in real) = by(L.real_convex_on_def, cv)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        x0: 0 < x = hs
                                        y0: 0 < y = hs
                                        a = x + m
                                        b = y + m
                                        a0: 0 < x + m = by(arith, x0, hm)
                                        b0: 0 < y + m = by(arith, y0, hm)
                                        am: x + m in {t for t in real if 0 < t} = by(L.member_collect, a0)
                                        bm: y + m in {t for t in real if 0 < t} = by(L.member_collect, b0)
                                        ineq: -log(u * (x + m) + v * (y + m)) <= u * -log(x + m) + v * -log(y + m) = by(C, am, bm, 0 <= u, 0 <= v, u + v == 1)
                                        ve: v == 1 - u = by(arith, u + v == 1)
                                        z1: u * x + v * y + m == u * x + (1 - u) * y + m = by(ve)
                                        z2: u * (x + m) + (1 - u) * (y + m) == u * x + (1 - u) * y + m = ring
                                        z3: u * (x + m) + v * (y + m) == u * (x + m) + (1 - u) * (y + m) = by(ve)
                                        ze: u * (x + m) + v * (y + m) == u * x + v * y + m = by(z1, z2, z3)
                                        ineq2: -log(u * x + v * y + m) <= u * -log(x + m) + v * -log(y + m) = by(ze, ineq)
                                        u1: u <= 1 = by(arith, u + v == 1, 0 <= v)
                                        if u == 0:
                                            w1: v == 1 = by(arith, u == 0, u + v == 1)
                                            w2: u * (x + m) == 0 * (x + m) = by(u == 0)
                                            w3: v * (y + m) == 1 * (y + m) = by(w1)
                                            w4a: u * (x + m) + v * (y + m) == 0 * (x + m) + 1 * (y + m) = by(w2, w3)
                                            w4b: 0 * (x + m) + 1 * (y + m) == y + m = ring
                                            w4: u * (x + m) + v * (y + m) == y + m = by(w4a, w4b)
                                            z1p: 0 < u * (x + m) + v * (y + m) = by(w4, b0)
                                        else:
                                            up: 0 < u = by(arith, 0 <= u, ~(u == 0))
                                            m1: 0 < u * (x + m) = L.real_lt_mul(up, a0)
                                            yn: 0 <= y + m = by(arith, b0)
                                            m2: 0 <= v * (y + m) = L.real_le_mul(0 <= v, yn)
                                            z2p: 0 < u * (x + m) + v * (y + m) = by(arith, m1, m2)
                                        z3p: 0 < u * (x + m) + v * (y + m) = auto
                                        zp: 0 < u * x + v * y + m = by(ze, z3p)
                                        ip: 0 < real_inverse(u * x + v * y + m) = L.real_lt_inv
                                        nn: 0 <= real_inverse(u * x + v * y + m) = by(arith, ip)
                                        mono: exp(-log(u * x + v * y + m)) <= exp(u * -log(x + m) + v * -log(y + m)) = by(L.real_exp_mono_le, ineq2)
                                        el: exp(log(u * x + v * y + m)) == u * x + v * y + m = L.exp_log
                                        en: exp(-log(u * x + v * y + m)) == real_inverse(exp(log(u * x + v * y + m))) = L.real_exp_neg
                                        left: exp(-log(u * x + v * y + m)) == real_inverse(u * x + v * y + m) = by(en, el)
                                        ea: exp(u * -log(x + m) + v * -log(y + m)) == exp(u * -log(x + m)) * exp(v * -log(y + m)) = L.real_exp_add
                                        ax: exp(log(x + m)) == x + m = L.exp_log
                                        ay: exp(log(y + m)) == y + m = L.exp_log
                                        for w in real:
                                            for c in real:
                                                nx: real_inverse(exp(c)) == exp(-c) = by(L.real_exp_neg)
                                                rp: power(exp(-c), w) == exp(-c * w) = L.rpow_exp
                                                cm: -c * w == w * -c = ring
                                                gen: power(real_inverse(exp(c)), w) == exp(w * -c) = by(nx, rp, cm)
                                        xa: power(real_inverse(exp(log(x + m))), u) == exp(u * -log(x + m)) = gen
                                        ya: power(real_inverse(exp(log(y + m))), v) == exp(v * -log(y + m)) = gen
                                        xb: power(real_inverse(x + m), u) == exp(u * -log(x + m)) = by(ax, xa)
                                        yb: power(real_inverse(y + m), v) == exp(v * -log(y + m)) = by(ay, ya)
                                        le: real_inverse(u * x + v * y + m) <= power(real_inverse(x + m), u) * power(real_inverse(y + m), v) = by(mono, left, ea, xb, yb)
                                        both = L.conjI(nn, le)
    F: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= real_inverse(u * x + v * y + m) and real_inverse(u * x + v * y + m) <= power(real_inverse(x + m), u) * power(real_inverse(y + m), v)))))) for v in real) for u in real) for y in real) for x in real) = auto
    return by(L.real_log_convex_on_def, F)


@theorem(theory="realgamma")
def gamma_log_convex_inverse_prod(n: nat, s: Set[real]):
    given(hs=all(implies(x in s, 0 < x) for x in real))
    show(real_log_convex_on(lambda x: real_inverse(product(nat_interval(0, n), lambda m: x + real(m))), s))

    def q(k: nat):
        return real_log_convex_on(Fn[real, real](lambda x: real_inverse(product(nat_interval(0, k), lambda m: x + real(m)))), s)

    ez: any(z == 0 for z in nat) = by(witness=0)
    z = choose(ez)
    zz: z == 0 = auto
    z0: 0 <= real(z) = by(arith)
    b: real_log_convex_on(lambda x: real_inverse(x + real(z)), s) = L.gamma_log_convex_inverse
    for x in real:
        p: product(nat_interval(0, 0), lambda m: x + real(m)) == x + real(z) = by(L.product_natseg_zero, zz)
        e0: real_inverse(product(nat_interval(0, 0), lambda m: x + real(m))) == real_inverse(x + real(z)) = by(p)
    fe0: Fn[real, real](lambda x: real_inverse(product(nat_interval(0, 0), lambda m: x + real(m)))) == Fn[real, real](lambda x: real_inverse(x + real(z))) = L.extension
    q0: q(0) = by(fe0, b)
    for k in nat:
        if q(k):
            le0: 0 <= Suc(k) = by(arith)
            j0: 0 <= real(Suc(k)) = by(arith)
            c: real_log_convex_on(lambda x: real_inverse(x + real(Suc(k))), s) = L.gamma_log_convex_inverse
            pr: real_log_convex_on(Fn[real, real](lambda x: real_inverse(product(nat_interval(0, k), lambda m: x + real(m))) * real_inverse(x + real(Suc(k)))), s) = L.real_log_convex_mul(q(k), c)
            for x in real:
                sn: product(nat_interval(0, Suc(k)), lambda m: x + real(m)) == product(nat_interval(0, k), lambda m: x + real(m)) * (x + real(Suc(k))) = L.product_natseg_snoc
                iv: real_inverse(product(nat_interval(0, k), lambda m: x + real(m)) * (x + real(Suc(k)))) == real_inverse(product(nat_interval(0, k), lambda m: x + real(m))) * real_inverse(x + real(Suc(k))) = L.real_inv_mul
                e1: real_inverse(product(nat_interval(0, k), lambda m: x + real(m))) * real_inverse(x + real(Suc(k))) == real_inverse(product(nat_interval(0, Suc(k)), lambda m: x + real(m))) = by(sn, iv)
            fe: Fn[real, real](lambda x: real_inverse(product(nat_interval(0, k), lambda m: x + real(m))) * real_inverse(x + real(Suc(k)))) == Fn[real, real](lambda x: real_inverse(product(nat_interval(0, Suc(k)), lambda m: x + real(m)))) = L.extension
            nx: q(Suc(k)) = by(fe, pr)
    for k in nat:
        assert q(k), by(induct(k))
    qs: all(q(k) for k in nat) = auto
    fin: q(n) = qs
    return fin


@theorem(theory="realgamma")
def real_log_convex_gamma(s: Set[real]):
    given(hs=all(implies(x in s, 0 < x) for x in real))
    show(real_log_convex_on(gamma, s))
    for i in nat:
        beta: (Fn[nat, Fn[real, real]](lambda i1: Fn[real, real](lambda x: power(real(i1), x) * real(fact(i1)) / product(nat_interval(0, i1), lambda m: x + real(m)))))(i) == Fn[real, real](lambda x: power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m))) = auto
    ex: any(all(F(i) == Fn[real, real](lambda x: power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m))) for i in nat) for F in Fn[nat, Fn[real, real]]) = by(witness=Fn[nat, Fn[real, real]](lambda i: Fn[real, real](lambda x: power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m)))))
    F = choose(ex)
    Fd: all(F(i) == Fn[real, real](lambda x: power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m))) for i in nat) = auto
    for i in nat:
        for x in real:
            fi: F(i) == Fn[real, real](lambda x: power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m))) = Fd
            fv: F(i)(x) == power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m)) = by(fi)
    for x in real:
        for y in real:
            for u in real:
                for v in real:
                    if x in s:
                        if y in s:
                            if 0 <= u:
                                if 0 <= v:
                                    if u + v == 1:
                                        g: tendsto_real(lambda n: power(real(n), u * x + v * y) * real(fact(n)) / product(nat_interval(0, n), lambda m: u * x + v * y + real(m)), gamma(u * x + v * y), sequentially) = L.gamma
                                        fe: Fn[nat, real](lambda i: F(i)(u * x + v * y)) == Fn[nat, real](lambda n: power(real(n), u * x + v * y) * real(fact(n)) / product(nat_interval(0, n), lambda m: u * x + v * y + real(m))) = by(L.extension, fv)
                                        t: tendsto_real(lambda i: F(i)(u * x + v * y), gamma(u * x + v * y), sequentially) = by(fe, g)
    T: all(all(all(all(implies(x in s, implies(y in s, implies(0 <= u, implies(0 <= v, implies(u + v == 1, tendsto_real(lambda i: F(i)(u * x + v * y), gamma(u * x + v * y), sequentially)))))) for v in real) for u in real) for y in real) for x in real) = auto
    for i in nat:
        if 1 <= i:
            ei: any(p == real(i) for p in real) = by(witness=real(i))
            p = choose(ei)
            pe: p == real(i) = auto
            s1: real(1) <= real(i) = by(arith)
            p0: 0 < p = by(arith, pe, s1)
            a: real_log_convex_on(lambda x: power(p, x), s) = L.real_log_convex_rpow_right
            f0: real(0) < real(fact(i)) = L.real_of_nat_fact_pos
            f1: 0 <= real(fact(i)) = by(arith, f0)
            b: real_log_convex_on(lambda x: real(fact(i)), s) = L.real_log_convex_const
            c: real_log_convex_on(lambda x: real_inverse(product(nat_interval(0, i), lambda m: x + real(m))), s) = L.gamma_log_convex_inverse_prod
            ab: real_log_convex_on(Fn[real, real](lambda x: power(p, x) * real(fact(i))), s) = L.real_log_convex_mul(a, b)
            abc: real_log_convex_on(Fn[real, real](lambda x: power(p, x) * real(fact(i)) * real_inverse(product(nat_interval(0, i), lambda m: x + real(m)))), s) = L.real_log_convex_mul(ab, c)
            for x in real:
                d: power(p, x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m)) == power(p, x) * real(fact(i)) * real_inverse(product(nat_interval(0, i), lambda m: x + real(m))) = L.real_divide_def
                fx: F(i)(x) == power(real(i), x) * real(fact(i)) / product(nat_interval(0, i), lambda m: x + real(m)) = fv
                e: power(p, x) * real(fact(i)) * real_inverse(product(nat_interval(0, i), lambda m: x + real(m))) == F(i)(x) = by(d, fx, pe)
            fe2: Fn[real, real](lambda x: power(p, x) * real(fact(i)) * real_inverse(product(nat_interval(0, i), lambda m: x + real(m)))) == F(i) = L.extension
            lc: real_log_convex_on(F(i), s) = by(fe2, abc)
    ev0: any(all(implies(N <= i, real_log_convex_on(F(i), s)) for i in nat) for N in nat) = by(witness=1)
    ev: eventually(lambda i: real_log_convex_on(F(i), s), sequentially) = by(L.eventually_sequentially, ev0)
    nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
    cj = L.conjI(T, ev)
    return by(L.real_log_convex_lim, nt, cj)


NEW += [
    ("gamma_log_convex_inverse_prod", {
     "name": "gamma_one_plus_limit", "ty": "thm",
     "vars": {"c": "real", "x": "real"},
     "prop": "tendsto_real (λn. (1 + c * real_inverse (of_nat n)) ^ x) 1 sequentially"}),
]


@theorem(theory="realgamma")
def gamma_one_plus_limit(c: real, x: real):
    show(tendsto_real(lambda n: power(1 + c * real_inverse(real(n)), x), 1, sequentially))
    i: tendsto_real(lambda n: real_inverse(real(n)), 0, sequentially) = L.reallim_1_over_n
    m: tendsto_real(lambda n: c * real_inverse(real(n)), c * 0, sequentially) = L.reallim_lmul
    k: tendsto_real(lambda n: real(1), 1, sequentially) = L.reallim_const
    a: tendsto_real(lambda n: 1 + c * real_inverse(real(n)), 1 + c * 0, sequentially) = L.reallim_add
    v: 1 + c * 0 == real(1) = ring
    a1: tendsto_real(lambda n: 1 + c * real_inverse(real(n)), 1, sequentially) = by(v, a)
    lt: real(0) < 1 = by(arith)
    lc: real_continuous(log, atreal(1)) = L.real_continuous_at_log
    lg: tendsto_real(lambda n: log(1 + c * real_inverse(real(n))), log(1), sequentially) = L.reallim_real_continuous_function(lc, a1)
    l1: log(1) == 0 = L.log_1
    lg0: tendsto_real(lambda n: log(1 + c * real_inverse(real(n))), 0, sequentially) = by(l1, lg)
    mx: tendsto_real(lambda n: x * log(1 + c * real_inverse(real(n))), x * 0, sequentially) = L.reallim_lmul
    x0: x * 0 == real(0) = ring
    mx0: tendsto_real(lambda n: x * log(1 + c * real_inverse(real(n))), 0, sequentially) = by(x0, mx)
    ec: real_continuous(exp, atreal(0)) = L.real_continuous_at_exp
    ex: tendsto_real(lambda n: exp(x * log(1 + c * real_inverse(real(n)))), exp(0), sequentially) = L.reallim_real_continuous_function(ec, mx0)
    e1: exp(0) == 1 = L.real_exp_0
    ex1: tendsto_real(lambda n: exp(x * log(1 + c * real_inverse(real(n)))), 1, sequentially) = by(e1, ex)
    big: any(abs(c) < real(N) for N in nat) = L.real_arch_lt
    N = choose(big)
    hN: abs(c) < real(N) = auto
    for n in nat:
        if N + 1 <= n:
            ab: -abs(c) <= c and c <= abs(c) = by(L.real_abs_bounds, arith)
            s1: real(N) + 1 <= real(n) = by(arith)
            az: 0 <= abs(c) = L.real_abs_pos
            pn: real(0) < real(n) = by(arith, s1, hN, az)
            nz: ~(real(n) == 0) = by(arith, pn)
            ic: real_inverse(real(n)) * real(n) == 1 = L.real_mul_linv
            ip: 0 < real_inverse(real(n)) = L.real_lt_inv
            sm: 0 < real(n) + c = by(arith, ab, hN, s1)
            pr: 0 < real_inverse(real(n)) * (real(n) + c) = L.real_lt_mul(ip, sm)
            d1: real_inverse(real(n)) * (real(n) + c) == real_inverse(real(n)) * real(n) + c * real_inverse(real(n)) = ring
            d2: real_inverse(real(n)) * (real(n) + c) == 1 + c * real_inverse(real(n)) = by(d1, ic)
            bp: 0 < 1 + c * real_inverse(real(n)) = by(pr, d2)
            y = 1 + c * real_inverse(real(n))
            el: exp(log(y)) == y = L.exp_log
            rp: power(exp(log(y)), x) == exp(log(y) * x) = L.rpow_exp
            cm: log(y) * x == x * log(y) = ring
            fin: exp(x * log(1 + c * real_inverse(real(n)))) == power(1 + c * real_inverse(real(n)), x) = by(el, rp, cm)
    return L.seq_eventually_eq(fin, ex1)


@theorem(theory="realgamma")
def gamma_real_log_convex_unique(f: Fn[real, real]):
    given(h1=f(1) == 1, hr=all(implies(0 < x, f(x + 1) == x * f(x)) for x in real), hp=all(implies(0 < x, 0 < f(x)) for x in real), hl=real_log_convex_on(f, {x for x in real if 0 < x}))
    show(all(implies(0 < x, f(x) == gamma(x)) for x in real))
    C: all(all(all(all(implies(a in {t for t in real if 0 < t}, implies(b in {t for t in real if 0 < t}, implies(0 <= u, implies(0 <= v, implies(u + v == 1, 0 <= f(u * a + v * b) and f(u * a + v * b) <= power(f(a), u) * power(f(b), v)))))) for v in real) for u in real) for b in real) for a in real) = by(L.real_log_convex_on_def, hl)

    # f at the integers
    def qf(n: nat):
        return f(real(Suc(n))) == real(fact(n))

    n1: real(Suc(0)) == 1 = by(arith)
    fa0: fact(0) == 1 = L.fact_def_1
    f0: real(fact(0)) == 1 = by(arith, fa0)
    q0: qf(0) = by(n1, h1, f0)
    for n in nat:
        if qf(n):
            es: real(Suc(Suc(n))) == real(Suc(n)) + 1 = L.real_of_nat_Suc
            pos: 0 < real(Suc(n)) = by(arith)
            r: f(real(Suc(n)) + 1) == real(Suc(n)) * f(real(Suc(n))) = hr
            fs: real(fact(Suc(n))) == real(Suc(n)) * real(fact(n)) = L.real_of_nat_fact_Suc
            nx: qf(Suc(n)) = by(es, r, qf(n), fs)
    for n in nat:
        assert qf(n), by(induct(n))
    qfs: all(qf(n) for n in nat) = auto

    # the two bounds for x in (0, 1]
    for x in real:
        if 0 < x:
            if x <= 1:
                def R(n: nat):
                    return product(nat_interval(0, n), lambda m: x + real(m))

                def qr(n: nat):
                    return f(x + real(Suc(n))) == f(x) * R(n) and 0 < R(n)

                ez: any(z == 0 for z in nat) = by(witness=0)
                z = choose(ez)
                zz: z == 0 = auto
                zo: real(z) == 0 = by(arith, zz)
                r0a: R(0) == x + real(z) = by(L.product_natseg_zero, zz)
                r0: R(0) == x = by(arith, r0a, zo)
                e1: x + real(Suc(0)) == x + 1 = by(n1)
                rx: f(x + 1) == x * f(x) = hr
                l0a: f(x + real(Suc(0))) == x * f(x) = by(e1, rx)
                l0c: f(x) * R(0) == f(x) * x = by(r0)
                l0d: f(x) * x == x * f(x) = ring
                l0b: f(x) * R(0) == x * f(x) = by(l0c, l0d)
                l0: f(x + real(Suc(0))) == f(x) * R(0) = by(l0a, l0b)
                p0: 0 < R(0) = by(arith, r0, 0 < x)
                qr0: qr(0) = L.conjI(l0, p0)
                for n in nat:
                    if qr(n):
                        le0: 0 <= Suc(n) = by(arith)
                        ih1: f(x + real(Suc(n))) == f(x) * R(n) = auto
                        ih2: 0 < R(n) = auto
                        es: real(Suc(Suc(n))) == real(Suc(n)) + 1 = L.real_of_nat_Suc
                        s0: real(0) <= real(Suc(n)) = by(arith)
                        ys: 0 < x + real(Suc(n)) = by(arith, s0, 0 < x)
                        r: f(x + real(Suc(n)) + 1) == (x + real(Suc(n))) * f(x + real(Suc(n))) = hr
                        sr: R(Suc(n)) == R(n) * (x + real(Suc(n))) = L.product_natseg_snoc
                        c1: x + real(Suc(Suc(n))) == x + real(Suc(n)) + 1 = by(arith, es)
                        c2: f(x + real(Suc(Suc(n)))) == (x + real(Suc(n))) * (f(x) * R(n)) = by(c1, r, ih1)
                        c3a: f(x) * R(Suc(n)) == f(x) * (R(n) * (x + real(Suc(n)))) = by(sr)
                        c3b: f(x) * (R(n) * (x + real(Suc(n)))) == (x + real(Suc(n))) * (f(x) * R(n)) = ring
                        c3: f(x) * R(Suc(n)) == (x + real(Suc(n))) * (f(x) * R(n)) = by(c3a, c3b)
                        a1: f(x + real(Suc(Suc(n)))) == f(x) * R(Suc(n)) = by(c2, c3)
                        a2p: 0 < R(n) * (x + real(Suc(n))) = L.real_lt_mul(ih2, ys)
                        a2: 0 < R(Suc(n)) = by(sr, a2p)
                        nx: qr(Suc(n)) = L.conjI(a1, a2)
                for n in nat:
                    assert qr(n), by(induct(n))
                qrs: all(qr(n) for n in nat) = auto

                def G(n: nat):
                    return power(real(n), x) * real(fact(n)) / R(n)

                for n in nat:
                    if 1 <= n:
                        en: any(p == real(n) for p in real) = by(witness=real(n))
                        p = choose(en)
                        pe: p == real(n) = auto
                        s1: real(1) <= real(n) = by(arith)
                        p1: 1 <= p = by(arith, pe, s1)
                        p0: 0 < p = by(arith, p1)
                        F = real(fact(n))
                        Fp: real(0) < F = L.real_of_nat_fact_pos
                        A = f(x + real(Suc(n)))
                        es: real(Suc(n)) == p + 1 = by(arith, pe)
                        ess: real(Suc(Suc(n))) == p + 2 = by(arith, pe)
                        fn1: f(real(Suc(n))) == F = qfs
                        fsn: f(real(Suc(Suc(n)))) == real(fact(Suc(n))) = qfs
                        facs: real(fact(Suc(n))) == real(Suc(n)) * F = L.real_of_nat_fact_Suc
                        m1: real(Suc(n)) in {t for t in real if 0 < t} = by(L.member_collect, arith)
                        m2: real(Suc(Suc(n))) in {t for t in real if 0 < t} = by(L.member_collect, arith)
                        u0: 0 <= 1 - x = by(arith, x <= 1)
                        v0: 0 <= x = by(arith, 0 < x)
                        uv: 1 - x + x == 1 = ring
                        up: 0 <= f((1 - x) * real(Suc(n)) + x * real(Suc(Suc(n)))) and f((1 - x) * real(Suc(n)) + x * real(Suc(Suc(n)))) <= power(f(real(Suc(n))), 1 - x) * power(f(real(Suc(Suc(n)))), x) = by(C, m1, m2, u0, v0, uv)
                        up2: f((1 - x) * real(Suc(n)) + x * real(Suc(Suc(n)))) <= power(f(real(Suc(n))), 1 - x) * power(f(real(Suc(Suc(n)))), x) = auto
                        pt1: (1 - x) * real(Suc(n)) + x * real(Suc(Suc(n))) == (1 - x) * (p + 1) + x * (p + 2) = by(es, ess)
                        pt2: (1 - x) * (p + 1) + x * (p + 2) == x + (p + 1) = ring
                        pt: (1 - x) * real(Suc(n)) + x * real(Suc(Suc(n))) == x + real(Suc(n)) = by(pt1, pt2, es)
                        f2: f(real(Suc(Suc(n)))) == real(Suc(n)) * F = by(fsn, facs)
                        sp: 0 < real(Suc(n)) = by(arith)
                        U: A <= power(F, 1 - x) * power(real(Suc(n)) * F, x) = by(up2, pt, fn1, f2)
                        rm: power(real(Suc(n)) * F, x) == power(real(Suc(n)), x) * power(F, x) = L.rpow_mul
                        ra: power(F, 1 - x + x) == power(F, 1 - x) * power(F, x) = by(L.rpow_add, Fp)
                        r1: power(F, real(1)) == F = L.rpow_1
                        rf: power(F, 1 - x) * power(F, x) == F = by(ra, uv, r1)
                        g1: power(F, 1 - x) * (power(real(Suc(n)), x) * power(F, x)) == power(real(Suc(n)), x) * (power(F, 1 - x) * power(F, x)) = ring
                        g2: power(real(Suc(n)), x) * (power(F, 1 - x) * power(F, x)) == power(real(Suc(n)), x) * F = by(rf)
                        U2: A <= power(real(Suc(n)), x) * F = by(U, rm, g1, g2)
                        # the lower bound: n + 1 between n + x and n + 1 + x
                        B = p + x
                        Bp: 0 < B = by(arith, p0, 0 < x)
                        fb: f(B + 1) == B * f(B) = hr
                        bb: B + 1 == x + real(Suc(n)) = by(arith, es)
                        fB: A == B * f(B) = by(bb, fb)
                        m3: B in {t for t in real if 0 < t} = by(L.member_collect, Bp)
                        Ap0: 0 < x + real(Suc(n)) = by(arith, Bp, bb)
                        m4: x + real(Suc(n)) in {t for t in real if 0 < t} = by(L.member_collect, Ap0)
                        vu: x + (1 - x) == 1 = ring
                        lo: 0 <= f(x * B + (1 - x) * (x + real(Suc(n)))) and f(x * B + (1 - x) * (x + real(Suc(n)))) <= power(f(B), x) * power(A, 1 - x) = by(C, m3, m4, v0, u0, vu)
                        lo2: f(x * B + (1 - x) * (x + real(Suc(n)))) <= power(f(B), x) * power(A, 1 - x) = auto
                        qt1: x * B + (1 - x) * (x + real(Suc(n))) == x * (p + x) + (1 - x) * (x + (p + 1)) = by(es)
                        qt2: x * (p + x) + (1 - x) * (x + (p + 1)) == p + 1 = ring
                        qt: x * B + (1 - x) * (x + real(Suc(n))) == real(Suc(n)) = by(qt1, qt2, es)
                        LO: F <= power(f(B), x) * power(A, 1 - x) = by(lo2, qt, fn1)
                        fBp: 0 < f(B) = hp
                        iB: real_inverse(B) * B == 1 = by(L.real_mul_linv, arith)
                        s1a: A * real_inverse(B) == B * f(B) * real_inverse(B) = by(fB)
                        s1b: B * f(B) * real_inverse(B) == (real_inverse(B) * B) * f(B) = ring
                        s1c: (real_inverse(B) * B) * f(B) == 1 * f(B) = by(iB)
                        s1d: 1 * f(B) == f(B) = ring
                        fBv: f(B) == A * real_inverse(B) = by(s1a, s1b, s1c, s1d)
                        Ap1: 0 < B * f(B) = L.real_lt_mul(Bp, fBp)
                        Apos: 0 < A = by(Ap1, fB)
                        iBp: 0 < real_inverse(B) = L.real_lt_inv
                        pm: power(A * real_inverse(B), x) == power(A, x) * power(real_inverse(B), x) = L.rpow_mul
                        pa: power(A, x + (1 - x)) == power(A, x) * power(A, 1 - x) = by(L.rpow_add, Apos)
                        a1: power(A, real(1)) == A = L.rpow_1
                        aa: power(A, x) * power(A, 1 - x) == A = by(pa, vu, a1)
                        h1a: power(f(B), x) * power(A, 1 - x) == power(A, x) * power(real_inverse(B), x) * power(A, 1 - x) = by(fBv, pm)
                        h1b: power(A, x) * power(real_inverse(B), x) * power(A, 1 - x) == (power(A, x) * power(A, 1 - x)) * power(real_inverse(B), x) = ring
                        h1c: (power(A, x) * power(A, 1 - x)) * power(real_inverse(B), x) == A * power(real_inverse(B), x) = by(aa)
                        LO2: F <= A * power(real_inverse(B), x) = by(LO, h1a, h1b, h1c)
                        iv: power(real_inverse(B), x) == real_inverse(power(B, x)) = L.rpow_inv
                        Bx: 0 < power(B, x) = L.rpow_pos_lt
                        iBx: real_inverse(power(B, x)) * power(B, x) == 1 = by(L.real_mul_linv, arith)
                        LO3: F <= A * real_inverse(power(B, x)) = by(LO2, iv)
                        Bx0: 0 <= power(B, x) = by(arith, Bx)
                        mm: F * power(B, x) <= A * real_inverse(power(B, x)) * power(B, x) = by(nlinarith, LO3, Bx0)
                        m5: A * real_inverse(power(B, x)) * power(B, x) == A * (real_inverse(power(B, x)) * power(B, x)) = ring
                        m6: A * (real_inverse(power(B, x)) * power(B, x)) == A * 1 = by(iBx)
                        m7: A * 1 == A = L.real_mul_rid
                        L1: F * power(B, x) <= A = by(mm, m5, m6, m7)
                        # divide by R(n)
                        both: qr(n) = qrs
                        fr: A == f(x) * R(n) = auto
                        Rp: 0 < R(n) = auto
                        ir: real_inverse(R(n)) * R(n) == 1 = by(L.real_mul_linv, arith)
                        irp: 0 < real_inverse(R(n)) = L.real_lt_inv
                        ar1: A * real_inverse(R(n)) == f(x) * R(n) * real_inverse(R(n)) = by(fr)
                        ar1b: f(x) * R(n) * real_inverse(R(n)) == f(x) * (real_inverse(R(n)) * R(n)) = ring
                        ar1c: f(x) * (real_inverse(R(n)) * R(n)) == f(x) * 1 = by(ir)
                        ar1d: f(x) * 1 == f(x) = ring
                        ar2: A * real_inverse(R(n)) == f(x) = by(ar1, ar1b, ar1c, ar1d)
                        irn: 0 <= real_inverse(R(n)) = by(arith, irp)
                        um: A * real_inverse(R(n)) <= power(real(Suc(n)), x) * F * real_inverse(R(n)) = by(nlinarith, U2, irn)
                        lm: F * power(B, x) * real_inverse(R(n)) <= A * real_inverse(R(n)) = by(nlinarith, L1, irn)
                        # in terms of G
                        ip: real_inverse(p) * p == 1 = by(L.real_mul_linv, arith)
                        k1a: p * (1 + 1 * real_inverse(p)) == p + real_inverse(p) * p = ring
                        k1: real(Suc(n)) == p * (1 + 1 * real_inverse(p)) = by(es, k1a, ip)
                        k2a: p * (1 + x * real_inverse(p)) == p + x * (real_inverse(p) * p) = ring
                        k2b: p + x * (real_inverse(p) * p) == p + x * 1 = by(ip)
                        k2c: p + x * 1 == B = ring
                        k2: B == p * (1 + x * real_inverse(p)) = by(k2a, k2b, k2c)
                        w1: power(p * (1 + 1 * real_inverse(p)), x) == power(p, x) * power(1 + 1 * real_inverse(p), x) = L.rpow_mul
                        w2: power(p * (1 + x * real_inverse(p)), x) == power(p, x) * power(1 + x * real_inverse(p), x) = L.rpow_mul
                        g3: G(n) == power(p, x) * F * real_inverse(R(n)) = by(L.real_divide_def, pe)
                        T1 = power(1 + 1 * real_inverse(p), x)
                        T2 = power(1 + x * real_inverse(p), x)
                        ua: power(real(Suc(n)), x) == power(p * (1 + 1 * real_inverse(p)), x) = by(k1)
                        ub: power(real(Suc(n)), x) == power(p, x) * T1 = by(ua, w1)
                        uc: power(real(Suc(n)), x) * F * real_inverse(R(n)) == power(p, x) * T1 * F * real_inverse(R(n)) = by(ub)
                        ud: power(p, x) * T1 * F * real_inverse(R(n)) == power(p, x) * F * real_inverse(R(n)) * T1 = ring
                        ue: power(p, x) * F * real_inverse(R(n)) * T1 == G(n) * T1 = by(g3)
                        uu: power(real(Suc(n)), x) * F * real_inverse(R(n)) == G(n) * T1 = by(uc, ud, ue)
                        la: power(B, x) == power(p * (1 + x * real_inverse(p)), x) = by(k2)
                        lb: power(B, x) == power(p, x) * T2 = by(la, w2)
                        lc: F * power(B, x) * real_inverse(R(n)) == F * (power(p, x) * T2) * real_inverse(R(n)) = by(lb)
                        ld: F * (power(p, x) * T2) * real_inverse(R(n)) == power(p, x) * F * real_inverse(R(n)) * T2 = ring
                        le: power(p, x) * F * real_inverse(R(n)) * T2 == G(n) * T2 = by(g3)
                        ll: F * power(B, x) * real_inverse(R(n)) == G(n) * T2 = by(lc, ld, le)
                        up3: f(x) <= G(n) * T1 = by(um, ar2, uu)
                        lo3: G(n) * T2 <= f(x) = by(lm, ar2, ll)
                        up4: f(x) <= power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x) = by(up3, pe)
                        lo4: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x) <= f(x) = by(lo3, pe)
                        bb4 = L.conjI(up4, lo4)
                for n in nat:
                    if 1 <= n:
                        cj: f(x) <= power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x) and power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x) <= f(x) = bb4
                        uw: f(x) <= power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x) = L.conjD1(cj)
                for n in nat:
                    if 1 <= n:
                        ck2: f(x) <= power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x) and power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x) <= f(x) = bb4
                        lw: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x) <= f(x) = L.conjD2(ck2)
                gl: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)), gamma(x), sequentially) = L.gamma
                o1: tendsto_real(lambda n: power(1 + 1 * real_inverse(real(n)), x), 1, sequentially) = L.gamma_one_plus_limit
                o2: tendsto_real(lambda n: power(1 + x * real_inverse(real(n)), x), 1, sequentially) = L.gamma_one_plus_limit
                t1: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x), gamma(x) * 1, sequentially) = L.reallim_mul
                t2: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x), gamma(x) * 1, sequentially) = L.reallim_mul
                g1m: gamma(x) * 1 == gamma(x) = L.real_mul_rid
                t1b: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x), gamma(x), sequentially) = by(g1m, t1)
                t2b: tendsto_real(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x), gamma(x), sequentially) = by(g1m, t2)
                e1x: any(all(implies(N <= n, f(x) <= power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x)) for n in nat) for N in nat) = by(witness=1)
                e2x: any(all(implies(N <= n, power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x) <= f(x)) for n in nat) for N in nat) = by(witness=1)
                v1: eventually(lambda n: f(x) <= power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + 1 * real_inverse(real(n)), x), sequentially) = by(L.eventually_sequentially, e1x)
                v2: eventually(lambda n: power(real(n), x) * real(fact(n)) / product(nat_interval(0, n), lambda m: x + real(m)) * power(1 + x * real_inverse(real(n)), x) <= f(x), sequentially) = by(L.eventually_sequentially, e2x)
                ck: tendsto_real(lambda n: f(x), f(x), sequentially) = L.reallim_const
                nt: ~(trivial_limit(sequentially)) = L.trivial_limit_sequentially
                A1: f(x) <= gamma(x) = by(L.reallim_le, ck, t1b, nt, v1)
                A2: gamma(x) <= f(x) = by(L.reallim_le, t2b, ck, nt, v2)
                base: f(x) == gamma(x) = by(arith, A1, A2)

    # extend from (0, 1] by the recurrence
    def qe(k: nat):
        return all(implies(0 < x, implies(x <= real(Suc(k)), f(x) == gamma(x))) for x in real)

    for x in real:
        if 0 < x:
            if x <= real(Suc(0)):
                x1: x <= 1 = by(arith, x <= real(Suc(0)), n1)
                b0: f(x) == gamma(x) = base
    qe0: qe(0) = auto
    for k in nat:
        if qe(k):
            es: real(Suc(Suc(k))) == real(Suc(k)) + 1 = L.real_of_nat_Suc
            for x in real:
                if 0 < x:
                    if x <= real(Suc(Suc(k))):
                        if x <= 1:
                            b1: f(x) == gamma(x) = base
                        else:
                            yp: 0 < x - 1 = by(arith, ~(x <= 1))
                            yk: x - 1 <= real(Suc(k)) = by(arith, x <= real(Suc(Suc(k))), es)
                            ih: f(x - 1) == gamma(x - 1) = qe(k)
                            r: f(x - 1 + 1) == (x - 1) * f(x - 1) = hr
                            ynz: ~(x - 1 == 0) = by(arith, yp)
                            g: gamma(x - 1 + 1) == (x - 1) * gamma(x - 1) = L.gamma_shift_limit
                            c: x - 1 + 1 == x = ring
                            b2: f(x) == gamma(x) = by(c, r, g, ih)
                        b3: f(x) == gamma(x) = auto
            nx: qe(Suc(k)) = auto
    for x in real:
        if 0 < x:
            big: any(x <= real(N) for N in nat) = L.real_arch_simple
            N = choose(big)
            hN: x <= real(N) = auto
            sN: x <= real(Suc(N)) = by(arith, hN)
            assert qe(N), by(induct(N))
            fin: f(x) == gamma(x) = qe(N)
    return auto
