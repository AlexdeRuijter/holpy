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
