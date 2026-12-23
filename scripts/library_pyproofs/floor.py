# ruff: noqa: F821, F841
"""Proofs of ``floor`` theorems. ``floor x`` is the unique integer ``n`` with
``0 <= x - n < 1`` (the ``THE`` definition); ``real_truncate`` gives one such ``n``."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, choose, show, theorem


@theorem(theory="floor")
def floor_unique(a: real, x: real):
    show((integer(a) & ((a <= x) & (x < a + 1))) == (floor(x) == a))
    tr: any(any(integer(n) & ((0 <= r) & ((r < 1) & (x == n + r))) for r in real) for n in real) = L.real_truncate
    n0 = choose(tr)
    ex: any(integer(n0) & ((0 <= r) & ((r < 1) & (x == n0 + r))) for r in real) = by(any(integer(n0) & ((0 <= r) & ((r < 1) & (x == n0 + r))) for r in real))
    r0 = choose(ex)
    assert integer(n0), by(L.conjD1)
    assert 0 <= x - n0, by(linarith)
    assert x - n0 < 1, by(linarith)
    for m in real:
        if integer(m) & ((0 <= x - m) & (x - m < 1)):
            assert integer(m), by(L.conjD1)
            assert (0 <= x - m) & (x - m < 1), by(L.conjD2)
            assert 0 <= x - m, by(L.conjD1)
            assert x - m < 1, by(L.conjD2)
            assert integer(n0 - m), by(L.integer_sub)
            assert -1 < n0 - m, by(linarith)
            assert n0 - m < 1, by(linarith)
            if n0 - m == 0:
                assert m == n0, by(linarith)
            else:
                assert 1 <= abs(n0 - m), by(L.real_abs_integer_lemma)
                if n0 - m <= 0:
                    assert abs(n0 - m) == -(n0 - m), by(L.real_abs_neg_eq)
                    assert m == n0, by(linarith)
                else:
                    assert 0 <= n0 - m, by(linarith)
                    assert abs(n0 - m) == n0 - m, by(L.real_abs_pos_eq)
                    assert m == n0, by(linarith)
    assert integer(n0) & ((0 <= x - n0) & (x - n0 < 1)), by(L.conjI)
    assert floor(x) == n0, by((L.floor_def, L.the_equality))
    if integer(a) & ((a <= x) & (x < a + 1)):
        assert integer(a), by(L.conjD1)
        assert (a <= x) & (x < a + 1), by(L.conjD2)
        assert a <= x, by(L.conjD1)
        assert x < a + 1, by(L.conjD2)
        assert 0 <= x - a, by(linarith)
        assert x - a < 1, by(linarith)
        assert integer(a) & ((0 <= x - a) & (x - a < 1)), by(L.conjI)
        assert a == n0, by(all(implies(integer(m) & ((0 <= x - m) & (x - m < 1)), m == n0) for m in real))
        assert floor(x) == a, by(linarith)
    if floor(x) == a:
        assert a == n0, by(linarith)
        e: a == n0 = by(linarith)
        hn0: integer(n0)
        assert integer(n0) == integer(a) == integer(a), by(e, auto)
        assert integer(a), by(L.eq_implies1, hn0)
        assert 0 <= x - a, by(linarith)
        assert x - a < 1, by(linarith)
        assert a <= x, by(linarith)
        assert x < a + 1, by(linarith)
        assert (a <= x) & (x < a + 1), by(L.conjI)
        assert integer(a) & ((a <= x) & (x < a + 1)), by(L.conjI)
    assert (integer(a) & ((a <= x) & (x < a + 1))) == (floor(x) == a), by(L.iffI)


@theorem(theory="floor")
def real_floor_eq(x: real):
    show((floor(x) == x) == integer(x))
    fu = L.floor_unique(x, x)
    assert x <= x, by(L.real_le_refl)
    assert x < x + 1, by(linarith)
    assert (x <= x) & (x < x + 1), by(L.conjI)
    if floor(x) == x:
        assert (floor(x) == x) == (integer(x) & ((x <= x) & (x < x + 1))), by(L.eq_sym_eq, fu)
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.eq_implies1)
        assert integer(x), by(L.conjD1)
    if integer(x):
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.conjI)
        assert floor(x) == x, by(L.eq_implies1, fu)
    assert (floor(x) == x) == integer(x), by(L.iffI)


@theorem(theory="floor")
def real_frac_eq_0(x: real):
    show((frac(x) == 0) == integer(x))
    assert frac(x) == x - floor(x), by(L.frac_floor)
    fu = L.floor_unique(x, x)
    assert x <= x, by(L.real_le_refl)
    assert x < x + 1, by(linarith)
    assert (x <= x) & (x < x + 1), by(L.conjI)
    if frac(x) == 0:
        assert x - floor(x) == 0, by(linarith)
        assert floor(x) == x, by(linarith)
        assert (floor(x) == x) == (integer(x) & ((x <= x) & (x < x + 1))), by(L.eq_sym_eq, fu)
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.eq_implies1)
        assert integer(x), by(L.conjD1)
    if integer(x):
        assert integer(x) & ((x <= x) & (x < x + 1)), by(L.conjI)
        assert floor(x) == x, by(L.eq_implies1, fu)
        assert frac(x) == 0, by(linarith)
    assert (frac(x) == 0) == integer(x), by(L.iffI)


# Helpers. ``floor_spec`` and ``frac_spec`` unfold the two ``THE`` definitions once;
# ``integer_le_of_lt_add_1`` (integers have gaps of 1) carries the uniqueness arguments.
NEW = [
    ("integer_cases", {
        "name": "integer_of_nat", "ty": "thm", "vars": {"n": "nat"},
        "prop": "integer (of_nat n)"}),
    ("integer_neg", {
        "name": "integer_le_of_lt_add_1", "ty": "thm", "vars": {"x": "real", "y": "real"},
        "prop": "integer x ⟶ integer y ⟶ x < y + 1 ⟶ x ≤ y"}),
    ("integer_le_of_lt_add_1", {
        "name": "real_truncate_below", "ty": "thm", "vars": {"x": "real", "N": "nat"},
        "prop": "0 ≤ x ⟶ x < of_nat N ⟶ (∃n. of_nat n ≤ x ∧ x < of_nat n + 1)"}),
    ("frac", {
        "name": "floor_spec", "ty": "thm", "vars": {"x": "real"},
        "prop": "integer (floor x) ∧ 0 ≤ x - floor x ∧ x - floor x < 1"}),
    ("floor_spec", {
        "name": "floor_eqI", "ty": "thm", "vars": {"a": "real", "x": "real"},
        "prop": "integer a ⟶ a ≤ x ⟶ x < a + 1 ⟶ floor x = a"}),
    ("floor_eqI", {
        "name": "frac_spec", "ty": "thm", "vars": {"x": "real"},
        "prop": "integer (x - frac x) ∧ 0 ≤ frac x ∧ frac x < 1"}),
]


@theorem(theory="floor")
def integer_cases(x: real):
    show(integer(x) == (any(x == of_nat(n) for n in nat) | any(x == -of_nat(n) for n in nat)))
    if integer(x):
        ex: any(abs(x) == of_nat(n) for n in nat) = L.integer_def
        n = choose(ex)
        if 0 <= x:
            pos: abs(x) == x = by(L.real_abs_def, L.if_P)
            eq: x == of_nat(n) = linarith
            w: any(x == of_nat(n) for n in nat) = by(witness=n)
            fwd: any(x == of_nat(n) for n in nat) | any(x == -of_nat(n) for n in nat) = L.disjI1
        else:
            neg: abs(x) == -x = by(L.real_abs_def, L.if_not_P)
            eq: x == -of_nat(n) = linarith
            w: any(x == -of_nat(n) for n in nat) = by(witness=n)
            fwd: any(x == of_nat(n) for n in nat) | any(x == -of_nat(n) for n in nat) = L.disjI2
    if any(x == of_nat(n) for n in nat) | any(x == -of_nat(n) for n in nat):
        if any(x == of_nat(n) for n in nat):
            e: any(x == of_nat(n) for n in nat)
            n = choose(e)
            eq: abs(x) == abs(real(n)) == of_nat(n) = by(x == of_nat(n), L.real_abs_nat)
            w: any(abs(x) == of_nat(n) for n in nat) = by(witness=n)
            bwd: integer(x) = L.integer_def
        elif any(x == -of_nat(n) for n in nat):
            e: any(x == -of_nat(n) for n in nat)
            n = choose(e)
            eq: abs(x) == abs(-real(n)) == abs(real(n)) == of_nat(n) = by(
                x == -of_nat(n), L.real_abs_neg, L.real_abs_nat)
            w: any(abs(x) == of_nat(n) for n in nat) = by(witness=n)
            bwd: integer(x) = L.integer_def
    return L.iffI


@theorem(theory="floor")
def integer_of_nat(n: nat):
    show(integer(of_nat(n)))
    eq: abs(real(n)) == of_nat(n) = L.real_abs_nat
    w: any(abs(real(n)) == of_nat(m) for m in nat) = by(witness=n)
    return L.integer_def


@theorem(theory="floor")
def integer_mul(x: real, y: real):
    given(hx=integer(x), hy=integer(y))
    show(integer(x * y))
    ex: any(abs(x) == of_nat(n) for n in nat) = by(L.integer_def, hx)
    ey: any(abs(y) == of_nat(n) for n in nat) = by(L.integer_def, hy)
    m = choose(ex)
    n = choose(ey)
    eq: abs(x * y) == abs(x) * abs(y) == of_nat(m) * of_nat(n) == of_nat(m * n) = by(
        L.real_abs_mul, (abs(x) == of_nat(m), abs(y) == of_nat(n)), L.real_of_nat_mul)
    w: any(abs(x * y) == of_nat(k) for k in nat) = by(witness=m * n)
    return L.integer_def


@theorem(theory="floor")
def integer_pow(n: nat, x: real):
    given(hx=integer(x))
    show(integer(power(x, n)))
    ex: any(abs(x) == of_nat(m) for m in nat) = by(L.integer_def, hx)
    m = choose(ex)
    eq: abs(power(x, n)) == power(abs(x), n) == power(of_nat(m), n) == of_nat(power(m, n)) = by(
        L.real_abs_pow, abs(x) == of_nat(m), L.real_of_nat_pow)
    w: any(abs(power(x, n)) == of_nat(k) for k in nat) = by(witness=power(m, n))
    return L.integer_def


@theorem(theory="floor")
def integer_le_of_lt_add_1(x: real, y: real):
    given(hx=integer(x), hy=integer(y), h=x < y + 1)
    show(x <= y)
    if x <= y:
        return
    else:
        int_diff: integer(x - y) = L.integer_sub
        nonneg: 0 <= x - y = linarith
        eq: abs(x - y) == x - y = by(L.real_abs_def, L.if_P)
        if x - y == 0:
            return linarith
        else:
            one: 1 <= abs(x - y) = L.real_abs_integer_lemma
            return linarith


@theorem(theory="floor")
def real_truncate_below(x: real, N: nat):
    given(h0=0 <= x, h=x < of_nat(N))
    show(any((of_nat(n) <= x) & (x < of_nat(n) + 1) for n in nat))
    match N:
        case 0:
            z: real(0) == of_nat(0) = L.real_zero_def
            lo: of_nat(0) <= x = linarith
            hi: x < of_nat(0) + 1 = linarith
            both: (of_nat(0) <= x) & (x < of_nat(0) + 1) = L.conjI
            return by(witness=0)
        case Suc(m):
            if x < of_nat(m):
                ih = real_truncate_below(x, m)
                return ih
            else:
                lo: of_nat(m) <= x = linarith
                succ: real(m + 1) == real(m) + of_nat(1) == real(m) + 1 = by(
                    L.real_of_nat_add, L.real_one_def)
                hi: x < of_nat(m) + 1 = linarith
                both: (of_nat(m) <= x) & (x < of_nat(m) + 1) = L.conjI
                return by(witness=m)


@theorem(theory="floor")
def real_truncate_pos(x: real):
    given(h=0 <= x)
    show(any(any((0 <= r) & ((r < 1) & (x == of_nat(n) + r)) for r in real) for n in nat))
    arch: any(x + 1 <= of_nat(n) for n in nat) = L.real_arch_simple
    N = choose(arch)
    above: x < of_nat(N) = linarith
    ex = L.real_truncate_below(h, above)
    n = choose(ex)
    lo: 0 <= x - of_nat(n) = linarith
    hi: x - of_nat(n) < 1 = linarith
    eq: x == of_nat(n) + (x - of_nat(n)) = linarith
    both: (0 <= x - of_nat(n)) & ((x - of_nat(n) < 1) & (x == of_nat(n) + (x - of_nat(n)))) = auto
    exr: any((0 <= r) & ((r < 1) & (x == of_nat(n) + r)) for r in real) = by(witness=x - of_nat(n))
    return by(witness=n)


@theorem(theory="floor")
def real_truncate(x: real):
    show(any(any(integer(n) & ((0 <= r) & ((r < 1) & (x == n + r))) for r in real) for n in real))
    for n in real:
        if integer(n) & ((n <= x) & (x < n + 1)):
            eq: x == n + (x - n) = linarith
            lo: 0 <= x - n = linarith
            hi: x - n < 1 = linarith
            all4: integer(n) & ((0 <= x - n) & ((x - n < 1) & (x == n + (x - n)))) = auto
            exr: any(integer(n) & ((0 <= r) & ((r < 1) & (x == n + r))) for r in real) = by(witness=x - n)
            pack: any(any(integer(n) & ((0 <= r) & ((r < 1) & (x == n + r))) for r in real)
                      for n in real) = by(witness=n)
    if 0 <= x:
        ex1 = L.real_truncate_pos(x)
        k = choose(ex1)
        er: any((0 <= r) & ((r < 1) & (x == of_nat(k) + r)) for r in real)
        r = choose(er)
        ik: integer(of_nat(k)) = L.integer_of_nat
        lo: of_nat(k) <= x = linarith
        hi: x < of_nat(k) + 1 = linarith
        fit: integer(of_nat(k)) & ((of_nat(k) <= x) & (x < of_nat(k) + 1)) = auto
        return pack
    else:
        neg: 0 <= -x = linarith
        ex2 = L.real_truncate_pos(-x)
        k = choose(ex2)
        er: any((0 <= r) & ((r < 1) & (-x == of_nat(k) + r)) for r in real)
        r = choose(er)
        ik: integer(of_nat(k)) = L.integer_of_nat
        # `0 - k`, not `-k`: the stored form of a bare `-(of_nat k)` loses its type
        i0: integer(real(0)) = by(L.real_zero_def, L.integer_of_nat)
        ink: integer(0 - of_nat(k)) = L.integer_sub
        if r <= 0:
            lo: 0 - of_nat(k) <= x = linarith
            hi: x < 0 - of_nat(k) + 1 = linarith
            fit: integer(0 - of_nat(k)) & ((0 - of_nat(k) <= x) & (x < 0 - of_nat(k) + 1)) = auto
            return pack
        else:
            i1: integer(real(1)) = by(L.real_one_def, L.integer_of_nat)
            i2: integer(0 - of_nat(k) - 1) = L.integer_sub
            lo: 0 - of_nat(k) - 1 <= x = linarith
            hi: x < 0 - of_nat(k) - 1 + 1 = linarith
            fit: integer(0 - of_nat(k) - 1) & ((0 - of_nat(k) - 1 <= x)
                                                    & (x < 0 - of_nat(k) - 1 + 1)) = auto
            return pack


@theorem(theory="floor")
def floor_spec(x: real):
    show(integer(floor(x)) & ((0 <= x - floor(x)) & (x - floor(x) < 1)))
    tr = L.real_truncate(x)
    n = choose(tr)
    er: any(integer(n) & ((0 <= r) & ((r < 1) & (x == n + r))) for r in real)
    r = choose(er)
    int_n: integer(n) = auto
    lo: 0 <= x - n = linarith
    hi: x - n < 1 = linarith
    here: integer(n) & ((0 <= x - n) & (x - n < 1)) = auto
    for m in real:
        if integer(m) & ((0 <= x - m) & (x - m < 1)):
            int_m: integer(m) = auto
            a1: m < n + 1 = linarith
            a2: n < m + 1 = linarith
            b1: m <= n = L.integer_le_of_lt_add_1
            b2: n <= m = L.integer_le_of_lt_add_1
            uniq: m == n = linarith
    eq: floor(x) == n = by(L.floor_def, L.the_equality, here, uniq)
    return by(eq, here)


@theorem(theory="floor")
def floor_eqI(a: real, x: real):
    given(ha=integer(a), h1=a <= x, h2=x < a + 1)
    show(floor(x) == a)
    sp = L.floor_spec(x)
    int_f: integer(floor(x)) = auto
    a1: a < floor(x) + 1 = linarith
    a2: floor(x) < a + 1 = linarith
    b1: a <= floor(x) = L.integer_le_of_lt_add_1
    b2: floor(x) <= a = L.integer_le_of_lt_add_1
    return linarith


@theorem(theory="floor")
def frac_spec(x: real):
    show(integer(x - frac(x)) & ((0 <= frac(x)) & (frac(x) < 1)))
    sp = L.floor_spec(x)
    int_f: integer(floor(x)) = auto
    e: x - (x - floor(x)) == floor(x) = ring
    int_e: integer(x - (x - floor(x))) = by(e, int_f)
    here: integer(x - (x - floor(x))) & ((0 <= x - floor(x)) & (x - floor(x) < 1)) = auto
    for r in real:
        if integer(x - r) & ((0 <= r) & (r < 1)):
            int_r: integer(x - r) = auto
            a1: x - r <= x = linarith
            a2: x < x - r + 1 = linarith
            eq: floor(x) == x - r = L.floor_eqI
            uniq: r == x - floor(x) = linarith
    eq: frac(x) == x - floor(x) = by(L.frac_def, L.the_equality, here, uniq)
    return by(eq, here)


@theorem(theory="floor")
def floor_frac_1(x: real):
    show(integer(floor(x)))
    return by(auto, L.floor_spec)


@theorem(theory="floor")
def floor_frac_2(x: real):
    show(0 <= frac(x))
    return by(auto, L.frac_spec)


@theorem(theory="floor")
def floor_frac_3(x: real):
    show(frac(x) < 1)
    return by(auto, L.frac_spec)


@theorem(theory="floor")
def floor_frac_4(x: real):
    show(x == floor(x) + frac(x))
    sp = L.frac_spec(x)
    int_d: integer(x - frac(x)) = auto
    lo: x - frac(x) <= x = linarith
    hi: x < x - frac(x) + 1 = linarith
    eq: floor(x) == x - frac(x) = L.floor_eqI
    return linarith


@theorem(theory="floor")
def floor_eq_0(x: real):
    show((floor(x) == 0) == ((0 <= x) & (x < 1)))
    sp = L.floor_spec(x)
    int_0: integer(real(0)) = by(L.real_zero_def, L.integer_of_nat)
    if floor(x) == 0:
        lo: 0 <= x = linarith
        hi: x < 1 = linarith
        fwd: (0 <= x) & (x < 1) = L.conjI
    if (0 <= x) & (x < 1):
        lo: 0 <= x = auto
        hi: x < 0 + 1 = linarith
        bwd: floor(x) == 0 = L.floor_eqI
    return L.iffI


@theorem(theory="floor")
def floor(x: real):
    show(integer(floor(x)) & ((floor(x) <= x) & (x < floor(x) + 1)))
    sp = L.floor_spec(x)
    lo: floor(x) <= x = linarith
    hi: x < floor(x) + 1 = linarith
    return auto


@theorem(theory="floor")
def frac_floor(x: real):
    show(frac(x) == x - floor(x))
    split = L.floor_frac_4(x)
    return linarith


@theorem(theory="floor")
def floor_nat(n: nat):
    show(floor(of_nat(n)) == of_nat(n))
    int_n: integer(of_nat(n)) = L.integer_of_nat
    lo: real(n) <= of_nat(n) = L.real_le_refl
    hi: real(n) < of_nat(n) + 1 = linarith
    return L.floor_eqI


@theorem(theory="floor")
def real_le_floor(n: real, x: real):
    given(hn=integer(n))
    show((n <= floor(x)) == (n <= x))
    sp = L.floor(x)
    int_f: integer(floor(x)) = L.floor_frac_1
    if n <= floor(x):
        fwd: n <= x = linarith
    if n <= x:
        lt: n < floor(x) + 1 = linarith
        bwd: n <= floor(x) = L.integer_le_of_lt_add_1
    return L.iffI


@theorem(theory="floor")
def real_floor_le(n: real, x: real):
    given(hn=integer(n))
    show((floor(x) <= n) == (x - 1 < n))
    sp = L.floor(x)
    int_f: integer(floor(x)) = L.floor_frac_1
    if floor(x) <= n:
        fwd: x - 1 < n = linarith
    if x - 1 < n:
        lt: floor(x) < n + 1 = linarith
        bwd: floor(x) <= n = L.integer_le_of_lt_add_1
    return L.iffI


@theorem(theory="floor")
def real_floor_lt(n: real, x: real):
    given(hn=integer(n))
    show((floor(x) < n) == (x < n))
    dual: (n <= floor(x)) == (n <= x) = L.real_le_floor
    return by(auto, L.real_not_leq)


@theorem(theory="floor")
def real_lt_floor(n: real, x: real):
    given(hn=integer(n))
    show((n < floor(x)) == (n <= x - 1))
    dual: (floor(x) <= n) == (x - 1 < n) = L.real_floor_le
    return by(auto, L.real_not_leq, L.real_not_lt)


@theorem(theory="floor")
def floor_pos(x: real):
    given(h=0 <= x)
    show(any(floor(x) == of_nat(n) for n in nat))
    ex = L.real_truncate_pos(x)
    n = choose(ex)
    er: any((0 <= r) & ((r < 1) & (x == of_nat(n) + r)) for r in real)
    r = choose(er)
    int_n: integer(of_nat(n)) = L.integer_of_nat
    lo: of_nat(n) <= x = linarith
    hi: x < of_nat(n) + 1 = linarith
    eq: floor(x) == of_nat(n) = L.floor_eqI
    return by(witness=n)


@theorem(theory="floor")
def floor_div_div(m: nat, n: nat):
    given(hm=~(m == 0))
    show(floor(real(n) / real(m)) == of_nat(nat_divide(n, m)))
    dm: (n == nat_divide(n, m) * m + nat_modulus(n, m)) & (nat_modulus(n, m) < m) = L.division
    e: n == nat_divide(n, m) * m + nat_modulus(n, m) = auto
    r_lt0: nat_modulus(n, m) < m = L.conjD2(dm)
    r_lt: real(nat_modulus(n, m)) < of_nat(m) = L.real_of_nat_lt
    r_pos: 0 <= real(nat_modulus(n, m)) = L.real_pos
    cast: (real(n) == real(nat_divide(n, m) * m + nat_modulus(n, m))
           == real(nat_divide(n, m) * m) + real(nat_modulus(n, m))
           == real(nat_divide(n, m)) * real(m) + real(nat_modulus(n, m))) = by(e, L.real_of_nat_add, L.real_of_nat_mul)
    m_pos0: 0 < m = linarith
    m_pos: 0 < real(m) = by(L.real_zero_def, L.real_of_nat_lt)
    int_q: integer(of_nat(nat_divide(n, m))) = L.integer_of_nat
    lo_mul: real(nat_divide(n, m)) * real(m) <= real(n) = linarith
    lo: real(nat_divide(n, m)) <= real(n) / real(m) = L.real_le_rdiv_eq
    expand: (real(nat_divide(n, m)) + 1) * real(m) == real(nat_divide(n, m)) * real(m) + real(m) = ring
    hi_mul: real(n) < (real(nat_divide(n, m)) + 1) * real(m) = linarith
    hi: real(n) / real(m) < real(nat_divide(n, m)) + 1 = L.real_lt_ldiv_eq
    return L.floor_eqI


@theorem(theory="floor")
def floor_mono(x: real, y: real):
    given(h=x <= y)
    show(floor(x) <= floor(y))
    sp = L.floor(x)
    int_f: integer(floor(x)) = L.floor_frac_1
    le: floor(x) <= y = linarith
    return L.real_le_floor


@theorem(theory="floor")
def real_frac_pos_lt(x: real):
    show((0 < frac(x)) == ~integer(x))
    pos: 0 <= frac(x) = L.floor_frac_2
    if frac(x) <= 0:
        zero: frac(x) == 0 = linarith
        no: ~(0 < frac(x)) = by(auto, L.real_not_lt)
        return by(auto, L.real_frac_eq_0)
    else:
        pos: 0 < frac(x) = linarith
        nz: ~(frac(x) == 0) = by(auto, L.real_lt_neq)
        return by(auto, L.real_frac_eq_0)


@theorem(theory="floor")
def frac_nat(n: nat):
    show(frac(of_nat(n)) == 0)
    int_n: integer(of_nat(n)) = L.integer_of_nat
    return L.real_frac_eq_0


@theorem(theory="floor")
def real_floor_add(x: real, y: real):
    show(floor(x + y) == (floor(x) + floor(y) if frac(x) + frac(y) < 1
                          else floor(x) + floor(y) + 1))
    fx = L.floor(x)
    fy = L.floor(y)
    gx = L.frac_floor(x)
    gy = L.frac_floor(y)
    ix: integer(floor(x)) = auto
    iy: integer(floor(y)) = auto
    i_sum: integer(floor(x) + floor(y)) = L.integer_add
    if frac(x) + frac(y) < 1:
        lo: floor(x) + floor(y) <= x + y = linarith
        hi: x + y < floor(x) + floor(y) + 1 = linarith
        eq: floor(x + y) == floor(x) + floor(y) = L.floor_eqI
        return by(L.if_P, eq)
    else:
        i1: integer(real(1)) = by(L.real_one_def, L.integer_of_nat)
        i_sum1: integer(floor(x) + floor(y) + 1) = L.integer_add
        lo: floor(x) + floor(y) + 1 <= x + y = linarith
        hi: x + y < floor(x) + floor(y) + 1 + 1 = linarith
        eq: floor(x + y) == floor(x) + floor(y) + 1 = L.floor_eqI
        return by(L.if_not_P, eq)


@theorem(theory="floor")
def real_floor_triangle(x: real, y: real):
    show((floor(x) + floor(y) <= floor(x + y)) & (floor(x + y) <= floor(x) + floor(y) + 1))
    fx = L.floor(x)
    fy = L.floor(y)
    fs = L.floor(x + y)
    ix: integer(floor(x)) = auto
    iy: integer(floor(y)) = auto
    i_s: integer(floor(x + y)) = auto
    i1: integer(real(1)) = by(L.real_one_def, L.integer_of_nat)
    i_sum: integer(floor(x) + floor(y)) = L.integer_add
    i_sum1: integer(floor(x) + floor(y) + 1) = L.integer_add
    lt1: floor(x) + floor(y) < floor(x + y) + 1 = linarith
    lt2: floor(x + y) < floor(x) + floor(y) + 1 + 1 = linarith
    lo: floor(x) + floor(y) <= floor(x + y) = L.integer_le_of_lt_add_1
    hi: floor(x + y) <= floor(x) + floor(y) + 1 = L.integer_le_of_lt_add_1
    return L.conjI


@theorem(theory="floor")
def real_floor_neg(x: real):
    show(floor(-x) == (-x if integer(x) else -(floor(x) + 1)))
    if integer(x):
        i_neg: integer(-x) = L.integer_neg
        eq: floor(-x) == -x = L.real_floor_refl
        return by(L.if_P, eq)
    else:
        fx = L.floor(x)
        ix: integer(floor(x)) = auto
        i1: integer(real(1)) = by(L.real_one_def, L.integer_of_nat)
        i_sum: integer(floor(x) + 1) = L.integer_add
        i_neg: integer(-(floor(x) + 1)) = L.integer_neg
        below: floor(x) < x = L.real_floor_lt_refl
        lo: -(floor(x) + 1) <= -x = linarith
        hi: -x < -(floor(x) + 1) + 1 = linarith
        eq: floor(-x) == -(floor(x) + 1) = L.floor_eqI
        return by(L.if_not_P, eq)


@theorem(theory="floor")
def real_frac_add(x: real, y: real):
    show(frac(x + y) == (frac(x) + frac(y) if frac(x) + frac(y) < 1
                         else frac(x) + frac(y) - 1))
    gx = L.frac_floor(x)
    gy = L.frac_floor(y)
    gs = L.frac_floor(x + y)
    fs = L.real_floor_add(x, y)
    if frac(x) + frac(y) < 1:
        fl: floor(x + y) == floor(x) + floor(y) = by(fs, L.if_P)
        eq: frac(x + y) == frac(x) + frac(y) = linarith
        return by(L.if_P, eq)
    else:
        fl: floor(x + y) == floor(x) + floor(y) + 1 = by(fs, L.if_not_P)
        eq: frac(x + y) == frac(x) + frac(y) - 1 = linarith
        return by(L.if_not_P, eq)


@theorem(theory="floor")
def floor_pos_le(x: real):
    show((0 <= floor(x)) == (0 <= x))
    i0: integer(real(0)) = by(L.real_zero_def, L.integer_of_nat)
    return L.real_le_floor


@theorem(theory="floor")
def frac_unique(a: real, x: real):
    show((integer(x - a) & ((0 <= a) & (a < 1))) == (frac(x) == a))
    if integer(x - a) & ((0 <= a) & (a < 1)):
        ia: integer(x - a) = auto
        lo: x - a <= x = linarith
        hi: x < x - a + 1 = linarith
        fl: floor(x) == x - a = L.floor_eqI
        split = L.frac_floor(x)
        fwd: frac(x) == a = linarith
    if frac(x) == a:
        sp = L.frac_spec(x)
        i_frac: integer(x - frac(x)) = auto
        diff: x - a == x - frac(x) = linarith
        ia: integer(x - a) = by(diff, i_frac)
        lo: 0 <= a = linarith
        hi: a < 1 = linarith
        bwd: integer(x - a) & ((0 <= a) & (a < 1)) = auto
    return L.iffI


@theorem(theory="floor")
def real_frac_eq(x: real):
    show((frac(x) == x) == ((0 <= x) & (x < 1)))
    split = L.frac_floor(x)
    zero = L.floor_eq_0(x)
    if frac(x) == x:
        fl: floor(x) == 0 = linarith
        fwd: (0 <= x) & (x < 1) = zero
    if (0 <= x) & (x < 1):
        fl: floor(x) == 0 = zero
        bwd: frac(x) == x = linarith
    return L.iffI


@theorem(theory="floor")
def integer_round(x: real):
    show(any(integer(n) & (abs(x - n) <= 1 / 2) for n in real))
    fx = L.floor(x)
    ix: integer(floor(x)) = auto
    if x - floor(x) <= 1 / 2:
        near: abs(x - floor(x)) <= 1 / 2 = linarith
        both: integer(floor(x)) & (abs(x - floor(x)) <= 1 / 2) = L.conjI
        return by(witness=floor(x))
    else:
        i1: integer(real(1)) = by(L.real_one_def, L.integer_of_nat)
        i_up: integer(floor(x) + 1) = L.integer_add
        near: abs(x - (floor(x) + 1)) <= 1 / 2 = linarith
        both: integer(floor(x) + 1) & (abs(x - (floor(x) + 1)) <= 1 / 2) = L.conjI
        return by(witness=floor(x) + 1)


@theorem(theory="floor")
def frac_div_mod(m: nat, n: nat):
    given(hn=~(n == 0))
    show(frac(real(m) / real(n)) == real(nat_modulus(m, n)) / real(n))
    nz: ~(real(n) == 0) = by(L.real_zero_def, auto, L.real_of_nat_eq)
    fl: floor(real(m) / real(n)) == real(nat_divide(m, n)) = L.floor_div_div
    split = L.frac_floor(real(m) / real(n))
    dm: (m == nat_divide(m, n) * n + nat_modulus(m, n)) & (nat_modulus(m, n) < n) = L.division
    e: m == nat_divide(m, n) * n + nat_modulus(m, n) = auto
    cast: (real(m) == real(nat_divide(m, n) * n + nat_modulus(m, n))
           == real(nat_divide(m, n) * n) + real(nat_modulus(m, n))
           == real(nat_divide(m, n)) * real(n) + real(nat_modulus(m, n))) = by(e, L.real_of_nat_add, L.real_of_nat_mul)
    n_pos0: 0 < n = linarith
    n_pos: 0 < real(n) = by(L.real_zero_def, L.real_of_nat_lt)
    cancel: real(m) / real(n) * real(n) == real(m) = L.real_div_rmul
    expand: ((real(m) / real(n) - real(nat_divide(m, n))) * real(n)
             == real(m) / real(n) * real(n) - real(nat_divide(m, n)) * real(n)) = ring
    mul: (real(m) / real(n) - real(nat_divide(m, n))) * real(n) == real(nat_modulus(m, n)) = linarith
    iff: (((real(m) / real(n) - real(nat_divide(m, n))) * real(n) == real(nat_modulus(m, n)))
          == (real(m) / real(n) - real(nat_divide(m, n)) == real(nat_modulus(m, n)) / real(n))) = \
        L.real_eq_rdiv_eq
    quot: real(m) / real(n) - real(nat_divide(m, n)) == real(nat_modulus(m, n)) / real(n) = \
        L.eq_implies1(iff, mul)
    return linarith


@theorem(theory="floor")
def frac_neg(x: real):
    show(frac(-x) == (0 if integer(x) else 1 - frac(x)))
    split = L.frac_floor(x)
    split_neg = L.frac_floor(-x)
    fn = L.real_floor_neg(x)
    if integer(x):
        fl: floor(-x) == -x = by(fn, L.if_P)
        eq: frac(-x) == 0 = linarith
        return by(L.if_P, eq)
    else:
        fl: floor(-x) == -(floor(x) + 1) = by(fn, L.if_not_P)
        eq: frac(-x) == 1 - frac(x) = linarith
        return by(L.if_not_P, eq)


@theorem(theory="floor")
def real_floor_floor_div(n: nat, x: real):
    show(floor(floor(x) / of_nat(n)) == floor(x / of_nat(n)))
    if n == 0:
        h: n == 0
        z: real(n) == of_nat(0) == 0 = by(h, L.real_zero_def)
        a: floor(x) / real(n) == floor(x) * real_inverse(real(n)) == floor(x) * 0 == 0 = by(
            L.real_divide_def, (z, L.real_inv_0), L.real_mul_rzero)
        b: x / real(n) == x * real_inverse(real(n)) == x * 0 == 0 = by(
            L.real_divide_def, (z, L.real_inv_0), L.real_mul_rzero)
        both: floor(floor(x) / real(n)) == floor(0) == floor(x / real(n)) = by(a, b)
    else:
        n_pos0: 0 < n = linarith
        n_pos: 0 < real(n) = by(L.real_zero_def, L.real_of_nat_lt)
        fx = L.floor(x)
        fq = L.floor(x / real(n))
        ix: integer(floor(x)) = auto
        iq: integer(floor(x / real(n))) = auto
        i_n: integer(real(n)) = L.integer_of_nat
        i_mul: integer(floor(x / real(n)) * real(n)) = L.integer_mul
        q_le: floor(x / real(n)) <= x / real(n) = auto
        below: floor(x / real(n)) * real(n) <= x = L.real_le_rdiv_eq
        below_f: floor(x / real(n)) * real(n) <= floor(x) = L.real_le_floor
        lo: floor(x / real(n)) <= floor(x) / real(n) = L.real_le_rdiv_eq
        x_lt: x / real(n) < floor(x / real(n)) + 1 = auto
        above: x < (floor(x / real(n)) + 1) * real(n) = L.real_lt_ldiv_eq
        above_f: floor(x) < (floor(x / real(n)) + 1) * real(n) = linarith
        hi: floor(x) / real(n) < floor(x / real(n)) + 1 = L.real_lt_ldiv_eq
        return L.floor_eqI
