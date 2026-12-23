# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``trig_series`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem


@theorem(theory="trig_series")
def sin_series(x: real):
    show(real_sums(lambda k: power(real(-1), k) / of_nat(fact(2 * k + 1)) * power(x, 2 * k + 1), sin(x), univ))
    s0: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), sin(x), from_(0)) = L.sin_sums
    u: from_(0) == univ = L.from_0
    s: real_sums(lambda n: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))), sin(x), univ) = by(u, s0)
    for n in nat:
        if even(n):
            o: ~odd(n) = L.not_odd
            a: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == 0 = L.if_P
            b: IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0) == 0 = L.if_not_P
            assert IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0), by(linarith, a, b)
        else:
            o1: odd(n) = L.not_even
            a1: IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)) = L.if_not_P
            b1: IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0) == power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)) = L.if_P
            assert IF(even(n), 0, power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n))) == IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0), by(linarith, a1, b1)
    t: real_sums(lambda n: IF(odd(n), power(real(-1), nat_divide(n - 1, 2)) * power(x, n) / of_nat(fact(n)), 0), sin(x), univ) = by(L.real_sums_ext, s)
    v: real_sums(lambda k: power(real(-1), nat_divide(2 * k + 1 - 1, 2)) * power(x, 2 * k + 1) / of_nat(fact(2 * k + 1)), sin(x), univ) = by(L.real_sums_image_odd, t)
    for k in nat:
        p: nat(0) < 2 = by(linarith)
        q: 2 * k + 1 - 1 == k * 2 + 0 = by(linarith)
        d: nat_divide(2 * k + 1 - 1, 2) == k = by(L.div_uniq, q, p)
        assert power(real(-1), nat_divide(2 * k + 1 - 1, 2)) * power(x, 2 * k + 1) / of_nat(fact(2 * k + 1)) == power(real(-1), k) * power(x, 2 * k + 1) / of_nat(fact(2 * k + 1)) == power(real(-1), k) / of_nat(fact(2 * k + 1)) * power(x, 2 * k + 1), by(d, L.real_mul_div_swap)
    return by(L.real_sums_ext, v)


@theorem(theory="trig_series")
def cos_series(x: real):
    show(real_sums(lambda k: power(real(-1), k) / of_nat(fact(2 * k)) * power(x, 2 * k), cos(x), univ))
    s0: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), cos(x), from_(0)) = L.cos_sums
    u: from_(0) == univ = L.from_0
    s: real_sums(lambda n: IF(even(n), power(real(-1), nat_divide(n, 2)) * power(x, n) / of_nat(fact(n)), 0), cos(x), univ) = by(u, s0)
    v: real_sums(lambda k: power(real(-1), nat_divide(2 * k, 2)) * power(x, 2 * k) / of_nat(fact(2 * k)), cos(x), univ) = by(L.real_sums_image_even, s)
    for k in nat:
        p: nat(0) < 2 = by(linarith)
        q: 2 * k == k * 2 + 0 = by(linarith)
        d: nat_divide(2 * k, 2) == k = by(L.div_uniq, q, p)
        assert power(real(-1), nat_divide(2 * k, 2)) * power(x, 2 * k) / of_nat(fact(2 * k)) == power(real(-1), k) * power(x, 2 * k) / of_nat(fact(2 * k)) == power(real(-1), k) / of_nat(fact(2 * k)) * power(x, 2 * k), by(d, L.real_mul_div_swap)
    return by(L.real_sums_ext, v)


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = [
    ("sign_mul_lemma", {"name": "sum_bound_step", "ty": "thm", "vars": {"a": "real", "b": "real", "s": "real"},
                        "prop": "abs b ≤ abs a ∧ b * a ≤ 0 ⟶ abs s ≤ abs b ∧ 0 ≤ s * b ⟶ abs (a + s) ≤ abs a ∧ 0 ≤ (a + s) * a"}),
    ("sum_bound_step", {"name": "sum_bound_lemma_add", "ty": "thm",
                        "vars": {"d": "nat", "f": "nat ⇒ real", "m": "nat"},
                        "prop": "(∀k. abs (f (k + 1)) ≤ abs (f k) ∧ f (k + 1) * f k ≤ 0) ⟶ "
                                "abs (sum ({m..m + d}) f) ≤ abs (f m) ∧ 0 ≤ sum ({m..m + d}) f * f m"}),
    ("real_sums_neg_xi", {"name": "abs_ratio_le_half", "ty": "thm",
                          "vars": {"k": "real", "q": "real", "x": "real"},
                          "prop": "0 < k ⟶ 2 * abs x ≤ k ⟶ abs (x / k * q) ≤ 1 / 2 * abs q"}),
    ("abs_ratio_le_half", {"name": "exp_term_ratio", "ty": "thm", "vars": {"n": "nat", "x": "real"},
                          "prop": "2 * abs x ≤ of_nat n ⟶ abs (x ^ Suc n / of_nat (fact (Suc n))) ≤ "
                                  "1 / 2 * abs (x ^ n / of_nat (fact n))"}),
]


@theorem(theory="trig_series")
def sum_bound_step(a: real, b: real, s: real):
    given(h1=abs(b) <= abs(a) and b * a <= 0, h2=abs(s) <= abs(b) and 0 <= s * b)
    show(abs(a + s) <= abs(a) and 0 <= (a + s) * a)
    le: abs(s) <= abs(a) = linarith
    if b == 0:
        bz: abs(b) == 0 = L.real_abs_zero
        sz: abs(s) <= 0 = linarith
        s0: s == 0 = linarith
        neg: a * s == a * 0 == 0 <= 0 = by(s0, L.real_mul_rzero, L.real_le_refl)
    else:
        ab: a * b == b * a = ring
        ab0: a * b <= 0 = linarith
        bs: s * b == b * s = ring
        bs0: 0 <= b * s = linarith
        neg: a * s <= 0 = L.sign_mul_lemma
    p: abs(a + s) == abs(abs(a) - abs(s)) = L.abs_sum_lemma_neg
    s0: 0 <= abs(s) = L.real_abs_pos
    q: abs(a + s) <= abs(a) = linarith
    a0: 0 <= abs(a) = L.real_abs_pos
    m1: abs(a) * abs(s) <= abs(a) * abs(a) = L.real_le_lmul
    m2: abs(a * s) == abs(a) * abs(s) = L.real_abs_mul
    m3: abs(a * a) == abs(a) * abs(a) = L.real_abs_mul
    m4: 0 <= a * a = L.real_le_square
    m7: abs(a * a) == a * a = linarith
    m8: -abs(a * s) <= a * s = linarith
    m9: abs(a * s) <= a * a = linarith
    m5: 0 <= a * a + a * s = by(linarith, m8, m9)
    m6: a * a + a * s == (a + s) * a = ring
    w: 0 <= (a + s) * a = by(m6, m5)
    return L.conjI(q, w)


@theorem(theory="trig_series")
def sum_bound_lemma_add(d: nat, f: Fn[nat, real], m: nat):
    given(h=all(abs(f(k + 1)) <= abs(f(k)) and f(k + 1) * f(k) <= 0 for k in nat))
    show(abs(sum(nat_interval(m, m + d), f)) <= abs(f(m)) and 0 <= sum(nat_interval(m, m + d), f) * f(m))
    match d:
        case 0:
            i0: m + 0 == m = L.add_0_right
            z: sum(nat_interval(m, m + 0), f) == sum(nat_interval(m, m), f) == f(m) = by(i0, L.sum_sing_natseg)
            sq: 0 <= f(m) * f(m) = L.real_le_square
            r0: abs(f(m)) <= abs(f(m)) = L.real_le_refl
            r = L.conjI(r0, sq)
            return by(z, r)
        case Suc(d1):
            ih = sum_bound_lemma_add(d1, f, m + 1)
            idx: m + (d1 + 1) == m + 1 + d1 = auto
            le: m <= m + (d1 + 1) = L.le_add
            s: sum(nat_interval(m, m + (d1 + 1)), f) == f(m) + sum(nat_interval(m + 1, m + (d1 + 1)), f) == f(m) + sum(nat_interval(m + 1, m + 1 + d1), f) = by(L.sum_clauses_left, idx)
            hm: abs(f(m + 1)) <= abs(f(m)) and f(m + 1) * f(m) <= 0 = h
            r = sum_bound_step(a=f(m), b=f(m + 1), s=sum(nat_interval(m + 1, m + 1 + d1), f))
            return by(s, r)


@theorem(theory="trig_series")
def sum_bound_lemma(f: Fn[nat, real], m: nat, n: nat):
    given(h=all(abs(f(k + 1)) <= abs(f(k)) and f(k + 1) * f(k) <= 0 for k in nat))
    show(abs(sum(nat_interval(m, n), f)) <= abs(f(m)) and 0 <= sum(nat_interval(m, n), f) * f(m))
    if m <= n:
        ex: any(n == m + d for d in nat) = L.less_eq_exist
        d = choose(ex)
        eq: n == m + d = auto
        r: abs(sum(nat_interval(m, m + d), f)) <= abs(f(m)) and 0 <= sum(nat_interval(m, m + d), f) * f(m) = sum_bound_lemma_add(d=d, f=f, m=m)
        return by(eq, r)
    else:
        lt: n < m = auto
        z: sum(nat_interval(m, n), f) == 0 = L.sum_triv_natseg
        p: abs(real(0)) <= abs(f(m)) = linarith
        q: 0 <= real(0) * f(m) = linarith
        c = L.conjI(p, q)
        return by(z, c)


@theorem(theory="trig_series")
def n_le_pow_lemma(e: real):
    given(he=0 < e)
    show(any(all(implies(N <= n, of_nat(n) <= power(1 + e, n)) for n in nat) for N in nat))
    h0: 0 < min(e, 1) / 3 = by(linarith, he)
    h1: min(e, 1) / 3 <= 1 = by(linarith, he)
    h2: 3 * (min(e, 1) / 3) <= e = by(linarith, he)
    c1 = L.conjI(h1, h2)
    cj = L.conjI(h0, c1)
    ex: any(0 < h and h <= 1 and 3 * h <= e for h in real) = by(witness=min(e, 1) / 3)
    h = choose(ex)
    hp: 0 < h = auto
    hle: h <= 1 = auto
    h3: 3 * h <= e = auto
    hh: h * h <= h * 1 = by(L.real_le_lmul)
    h2pos: 0 < h * h = L.real_lt_mul
    sq: (1 + h) * (1 + h) == 1 + 2 * h + h * h = ring
    base: (1 + h) * (1 + h) <= 1 + e = linarith
    archs = L.real_arch(h2pos)
    arch: any(1 < of_nat(N) * (h * h) for N in nat) = archs
    N = choose(arch)
    for n in nat:
        if N <= n:
            nN: real(N) <= real(n) = L.real_of_nat_le
            n0: 0 <= real(n) = L.real_pos
            hn: 0 <= h * h = L.real_le_square
            a0: (h * h) * real(N) <= (h * h) * real(n) = L.real_le_lmul
            a2: 1 <= (h * h) * real(n) = linarith
            cm: (h * h) * real(n) == real(n) * (h * h) = ring
            a4: 1 <= real(n) * (h * h) = by(cm, a2)
            a3: real(n) * 1 <= real(n) * (real(n) * (h * h)) = L.real_le_lmul
            b1: 1 + real(n) * h <= power(1 + h, n) = L.real_pow_lbound
            nh: 0 <= real(n) * h = L.real_le_mul
            b2: real(n) * h <= power(1 + h, n) = linarith
            b3: (real(n) * h) * (real(n) * h) <= power(1 + h, n) * power(1 + h, n) = L.real_le_mul2
            pm: power((1 + h) * (1 + h), n) == power(1 + h, n) * power(1 + h, n) = L.real_pow_mul
            p0: 0 <= (1 + h) * (1 + h) = L.real_le_square
            pl: power((1 + h) * (1 + h), n) <= power(1 + e, n) = L.real_pow_le2
            r: real(n) * (real(n) * (h * h)) == (real(n) * h) * (real(n) * h) = ring
            goal: real(n) <= power(1 + e, n) = linarith
    return by(witness=N)


@theorem(theory="trig_series")
def abs_ratio_le_half(k: real, q: real, x: real):
    given(hk=0 < k, h=2 * abs(x) <= k)
    show(abs(x / k * q) <= 1 / 2 * abs(q))
    a1: abs(x / k * q) == abs(x / k) * abs(q) = L.real_abs_mul
    a2: abs(x / k) == abs(x) / abs(k) = L.real_abs_div
    a3: abs(k) == k = linarith
    x2: abs(x) <= k / 2 = linarith
    hk1: k * real_inverse(2) == real_inverse(2) * k == 1 * real_inverse(2) * k = by(ring, L.real_mul_lid)
    hk2: k / 2 == k * real_inverse(2) == 1 * real_inverse(2) * k == 1 / 2 * k = by(L.real_divide_def, hk1, L.real_divide_def)
    xk: abs(x) <= 1 / 2 * k = by(hk2, x2)
    b: abs(x) / k <= 1 / 2 = L.real_le_ldiv_eq
    b2: abs(x / k) <= 1 / 2 = by(a2, a3, b)
    q0: 0 <= abs(q) = L.real_abs_pos
    c: abs(q) * abs(x / k) <= abs(q) * (1 / 2) = L.real_le_lmul
    m1: abs(x / k) * abs(q) == abs(q) * abs(x / k) = L.real_mult_comm
    m2: 1 / 2 * abs(q) == abs(q) * (1 / 2) = L.real_mult_comm
    return by(a1, m1, m2, c)


@theorem(theory="trig_series")
def exp_term_ratio(n: nat, x: real):
    given(h=2 * abs(x) <= of_nat(n))
    show(abs(power(x, Suc(n)) / of_nat(fact(Suc(n)))) <= 1 / 2 * abs(power(x, n) / of_nat(fact(n))))
    fs: fact(Suc(n)) == Suc(n) * fact(n) = L.fact_def_2
    fr: real(fact(Suc(n))) == real(Suc(n) * fact(n)) == real(Suc(n)) * real(fact(n)) = by(fs, L.real_of_nat_mul)
    pw: power(x, Suc(n)) == x * power(x, n) = L.real_nat_power_def_2
    e: power(x, Suc(n)) / of_nat(fact(Suc(n))) == x * power(x, n) / real(fact(Suc(n))) == x * power(x, n) / (real(Suc(n)) * real(fact(n))) = by(pw, fr)
    d1: x * power(x, n) / (real(Suc(n)) * real(fact(n))) == x * power(x, n) * (real_inverse(real(Suc(n))) * real_inverse(real(fact(n)))) = by((L.real_divide_def, L.real_inv_mul))
    d2: x * power(x, n) * (real_inverse(real(Suc(n))) * real_inverse(real(fact(n)))) == (x * real_inverse(real(Suc(n)))) * (power(x, n) * real_inverse(real(fact(n)))) = ring
    d3: (x * real_inverse(real(Suc(n)))) * (power(x, n) * real_inverse(real(fact(n)))) == (x / real(Suc(n))) * (power(x, n) / real(fact(n))) = by((L.real_divide_def, L.real_divide_def))
    np: 0 < Suc(n) = auto
    k1: real(nat(0)) < real(Suc(n)) = L.real_of_nat_lt
    k0: 0 < real(Suc(n)) = by(L.real_zero_def, k1)
    ns: n <= Suc(n) = auto
    nr: real(n) <= real(Suc(n)) = L.real_of_nat_le
    kx: 2 * abs(x) <= real(n) <= real(Suc(n)) = by(h, nr)
    r: abs(x / real(Suc(n)) * (power(x, n) / real(fact(n)))) <= 1 / 2 * abs(power(x, n) / real(fact(n))) = L.abs_ratio_le_half
    return by(e, d1, d2, d3, r)


@theorem(theory="trig_series")
def exp_series(x: real):
    show(real_sums(lambda k: real(1) / of_nat(fact(k)) * power(x, k), exp(x), univ))
    arch: any(2 * abs(x) <= of_nat(N) for N in nat) = L.real_arch_simple
    N = choose(arch)
    half: 1 / 2 < real(1) = linarith
    for n in nat:
        if greater_eq(n, N):
            nN: N <= n = auto
            nr: real(N) <= real(n) = L.real_of_nat_le
            hx: 2 * abs(x) <= real(n) = linarith
            r = exp_term_ratio(n=n, x=x)
    ex: any(real_sums(lambda k: power(x, k) / of_nat(fact(k)), l, univ) for l in real) = L.real_series_ratio
    l = choose(ex)
    iv: infsum(univ, lambda k: power(x, k) / of_nat(fact(k))) == l = L.infsum_unique
    ev: exp(x) == infsum(from_(0), lambda k: power(x, k) / of_nat(fact(k))) == infsum(univ, lambda k: power(x, k) / of_nat(fact(k))) == l = by(L.exp_def, L.from_0, iv)
    lx: real_sums(lambda k: power(x, k) / of_nat(fact(k)), l, univ) = auto
    se: real_sums(lambda k: power(x, k) / of_nat(fact(k)), exp(x), univ) = by(ev, lx)
    fz: real_sums(lambda k: power(x, k) / of_nat(fact(k)), exp(x), from_(0)) = by(L.from_0, se)
    for k in nat:
        z1: power(x, k) * real_inverse(of_nat(fact(k))) == real_inverse(of_nat(fact(k))) * power(x, k) == 1 * real_inverse(of_nat(fact(k))) * power(x, k) = by(ring, L.real_mul_lid)
        nz: power(x, k) / of_nat(fact(k)) == power(x, k) * real_inverse(of_nat(fact(k))) == 1 * real_inverse(of_nat(fact(k))) * power(x, k) == real(1) / of_nat(fact(k)) * power(x, k) = by(L.real_divide_def, z1, L.real_divide_def)
        if k in from_(0):
            nz1: power(x, k) / of_nat(fact(k)) == real(1) / of_nat(fact(k)) * power(x, k) = nz
    gz: real_sums(lambda k: real(1) / of_nat(fact(k)) * power(x, k), exp(x), from_(0)) = L.real_sums_eq
    return by(L.from_0, gz)


@theorem(theory="trig_series")
def power_series_uniform(a: Fn[nat, real], s: Set[nat], t: real, y: real):
    given(hs=real_summable(s, lambda i: a(i) * power(y, i)), ht=abs(t) < abs(y))
    show(all(implies(0 < e, any(all(all(implies(N <= n, implies(x in real_closed_interval(-abs(t), abs(t)), abs(sum(s & nat_interval(0, n), lambda i: a(i) * power(x, i)) - real_infsum(s, lambda i: a(i) * power(x, i))) < e)) for x in real) for n in nat) for N in nat)) for e in real))
    ab: real_summable(s, lambda k: abs(a(k) * power(t, k))) = L.real_power_series_conv_imp_absconv
    ab2: any(real_sums(lambda k: abs(a(k) * power(t, k)), l, s) for l in real) = by(L.real_summable_def, ab)
    for i in nat:
        for x in real:
            if x in real_closed_interval(-abs(t), abs(t)):
                b: -abs(t) <= x and x <= abs(t) = L.in_real_closed_interval
                xt: abs(x) <= abs(t) = linarith
                x0: 0 <= abs(x) = L.real_abs_pos
                a0: 0 <= abs(a(i)) = L.real_abs_pos
                p: power(abs(x), i) <= power(abs(t), i) = L.real_pow_le2
                m: abs(a(i)) * power(abs(x), i) <= abs(a(i)) * power(abs(t), i) = L.real_le_lmul
                l1: abs(a(i) * power(x, i)) == abs(a(i)) * power(abs(x), i) = by(L.real_abs_mul, L.real_abs_pow)
                l2: abs(a(i) * power(t, i)) == abs(a(i)) * power(abs(t), i) = by(L.real_abs_mul, L.real_abs_pow)
                g: abs(a(i) * power(x, i)) <= abs(a(i) * power(t, i)) = by(l1, l2, m)
    for i in nat:
        for x in real:
            if 0 <= i:
                if i in s:
                    if x in real_closed_interval(-abs(t), abs(t)):
                        w: abs(a(i) * power(x, i)) <= abs(a(i) * power(t, i)) = auto
    c1: any(all(all(implies(N <= i, implies(i in s, implies(x in real_closed_interval(-abs(t), abs(t)), abs(a(i) * power(x, i)) <= abs(a(i) * power(t, i))))) for x in real) for i in nat) for N in nat) = by(witness=0)
    u = L.real_series_comparison_uniform(ab2, c1)
    l = choose(u)
    B: all(implies(0 < e, any(all(all(implies(N <= i, implies(x in real_closed_interval(-abs(t), abs(t)), abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - l(x)) < e)) for x in real) for i in nat) for N in nat)) for e in real) = auto
    for x in real:
        if x in real_closed_interval(-abs(t), abs(t)):
            for e in real:
                if 0 < e:
                    b1: any(all(all(implies(N <= i, implies(x in real_closed_interval(-abs(t), abs(t)), abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - l(x)) < e)) for x in real) for i in nat) for N in nat) = B
                    N = choose(b1)
                    for i in nat:
                        if N <= i:
                            b2: abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - l(x)) < e = auto
                    b3: any(all(implies(N <= i, abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - l(x)) < e) for i in nat) for N in nat) = by(witness=N)
            lim: tendsto_real(lambda i: sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)), l(x), sequentially) = L.reallim_sequentially
            rs: real_sums(lambda k: a(k) * power(x, k), l(x), s) = by(L.real_sums_def, lim)
            is_l: real_infsum(s, lambda k: a(k) * power(x, k)) == l(x) = L.real_infsum_unique
    for e in real:
        if 0 < e:
            d1: any(all(all(implies(N <= i, implies(x in real_closed_interval(-abs(t), abs(t)), abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - l(x)) < e)) for x in real) for i in nat) for N in nat) = B
            N = choose(d1)
            for i in nat:
                for x in real:
                    if N <= i:
                        if x in real_closed_interval(-abs(t), abs(t)):
                            d2: abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - l(x)) < e = auto
                            q: real_infsum(s, lambda k: a(k) * power(x, k)) == l(x) = is_l
                            d3: abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - real_infsum(s, lambda k: a(k) * power(x, k))) < e = by(q, d2)
            d4: any(all(all(implies(N <= i, implies(x in real_closed_interval(-abs(t), abs(t)), abs(sum(s & nat_interval(0, i), lambda k: a(k) * power(x, k)) - real_infsum(s, lambda k: a(k) * power(x, k))) < e)) for x in real) for i in nat) for N in nat) = by(witness=N)
    return d4
