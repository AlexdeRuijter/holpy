# ruff: noqa: F821, F841, F842
"""Proofs of ``rat`` theorems.

``rat`` is cut out of the reals by ``is_rat x``: ``x = p / q`` for ints ``p`` and ``q``. The
first part shows that these reals are closed under the operations; then ``of_rat`` keeps
``+``, ``-``, ``*``, ``/``, ``^``, ``≤`` and ``<``, which is all that ``by(linarith)`` and
``by(ring)`` on rat need."""

from __future__ import annotations

from holpy.pyproof import (
    L, auto, by, chain, choose, given, implies, linarith, nat, nlinarith, rat, real, ring, show, theorem)


@theorem(theory="rat")
def real_of_int_neq_0(m: int):
    given(h=~(m == 0))
    show(~(of_int(m) == 0))
    z: of_int(int(0)) == 0 = L.real_of_int_0
    if of_int(m) == 0:
        e: of_int(m) == of_int(int(0)) = linarith
        assert m == int(0), by(L.real_of_int_eq)
        assert False, by(auto)
    return auto


@theorem(theory="rat")
def is_rat_intro(x: real, p: int, q: int):
    given(hq=~(q == 0), h=x * of_int(q) == of_int(p))
    show(is_rat(x))
    n: ~(of_int(q) == 0) = L.real_of_int_neq_0
    i: real_inverse(of_int(q)) * of_int(q) == 1 = L.real_mul_linv
    e: of_int(p) / of_int(q) == x = chain(
        (of_int(p) / of_int(q) == of_int(p) * real_inverse(of_int(q)), L.real_divide_def),
        (... == (x * of_int(q)) * real_inverse(of_int(q)), h),
        (... == x * (real_inverse(of_int(q)) * of_int(q)), ring), (... == x * 1, i), (... == x, ring))
    assert any(~(q == 0) and x == of_int(p) / of_int(q) for q in int), by(witness=q)
    assert any(any(~(q == 0) and x == of_int(p) / of_int(q) for q in int) for p in int), by(witness=p)
    return L.is_rat_def


@theorem(theory="rat")
def is_rat_elim(x: real):
    given(h=is_rat(x))
    show(any(any(~(q == 0) and x * of_int(q) == of_int(p) for q in int) for p in int))
    ex: any(any(~(q == 0) and x == of_int(p) / of_int(q) for q in int) for p in int) = L.is_rat_def
    p, h1 = choose(ex)
    q, h2 = choose(h1)
    a: ~(q == 0) = auto
    n: ~(of_int(q) == 0) = L.real_of_int_neq_0
    d: x == of_int(p) / of_int(q) = auto
    e: x * of_int(q) == of_int(p) = chain(
        (x * of_int(q) == of_int(p) / of_int(q) * of_int(q), d), (... == of_int(p), L.real_div_rmul))
    assert any(~(q == 0) and x * of_int(q) == of_int(p) for q in int), by(witness=q)
    return by(witness=p)


@theorem(theory="rat")
def is_rat_of_int(p: int):
    show(is_rat(of_int(p)))
    o: of_int(int(1)) == 1 = L.real_of_int_1
    e: of_int(p) * of_int(int(1)) == of_int(p) = chain(
        (of_int(p) * of_int(int(1)) == of_int(p) * 1, o), (... == of_int(p), ring))
    n: ~(int(1) == 0) = linarith
    return by(L.is_rat_intro, n, e)


@theorem(theory="rat")
def is_rat_of_nat(n: nat):
    show(is_rat(real(n)))
    a: of_int(int(n)) == real(n) = L.real_of_int_of_nat
    b: is_rat(of_int(int(n))) = L.is_rat_of_int
    return by(a, b)


@theorem(theory="rat")
def is_rat_add(x: real, y: real):
    given(hx=is_rat(x), hy=is_rat(y))
    show(is_rat(x + y))
    ex: any(any(~(q == 0) and x * of_int(q) == of_int(p) for q in int) for p in int) = L.is_rat_elim
    ey: any(any(~(q == 0) and y * of_int(q) == of_int(p) for q in int) for p in int) = L.is_rat_elim
    p, h1 = choose(ex)
    q, h2 = choose(h1)
    r, h3 = choose(ey)
    s, h4 = choose(h3)
    a: x * of_int(q) == of_int(p) = auto
    b: y * of_int(s) == of_int(r) = auto
    n1: ~(q == 0) = auto
    n2: ~(s == 0) = auto
    n: ~(q * s == 0) = L.int_mul_neq_0
    e: (x + y) * of_int(q * s) == of_int(p * s + r * q) = chain(
        ((x + y) * of_int(q * s) == (x + y) * (of_int(q) * of_int(s)), L.real_of_int_mul),
        (... == (x * of_int(q)) * of_int(s) + (y * of_int(s)) * of_int(q), ring),
        (... == of_int(p) * of_int(s) + (y * of_int(s)) * of_int(q), a),
        (... == of_int(p) * of_int(s) + of_int(r) * of_int(q), b),
        (... == of_int(p * s) + of_int(r) * of_int(q), L.real_of_int_mul),
        (... == of_int(p * s) + of_int(r * q), L.real_of_int_mul),
        (... == of_int(p * s + r * q), L.real_of_int_add))
    return by(L.is_rat_intro, n, e)


@theorem(theory="rat")
def is_rat_neg(x: real):
    given(hx=is_rat(x))
    show(is_rat(-x))
    ex: any(any(~(q == 0) and x * of_int(q) == of_int(p) for q in int) for p in int) = L.is_rat_elim
    p, h1 = choose(ex)
    q, h2 = choose(h1)
    a: x * of_int(q) == of_int(p) = auto
    n: ~(q == 0) = auto
    m: -of_int(p) == of_int(-p) = L.real_of_int_neg
    e: -x * of_int(q) == of_int(-p) = linarith
    return by(L.is_rat_intro, n, e)


@theorem(theory="rat")
def is_rat_mul(x: real, y: real):
    given(hx=is_rat(x), hy=is_rat(y))
    show(is_rat(x * y))
    ex: any(any(~(q == 0) and x * of_int(q) == of_int(p) for q in int) for p in int) = L.is_rat_elim
    ey: any(any(~(q == 0) and y * of_int(q) == of_int(p) for q in int) for p in int) = L.is_rat_elim
    p, h1 = choose(ex)
    q, h2 = choose(h1)
    r, h3 = choose(ey)
    s, h4 = choose(h3)
    a: x * of_int(q) == of_int(p) = auto
    b: y * of_int(s) == of_int(r) = auto
    n1: ~(q == 0) = auto
    n2: ~(s == 0) = auto
    n: ~(q * s == 0) = L.int_mul_neq_0
    e: (x * y) * of_int(q * s) == of_int(p * r) = chain(
        ((x * y) * of_int(q * s) == (x * y) * (of_int(q) * of_int(s)), L.real_of_int_mul),
        (... == (x * of_int(q)) * (y * of_int(s)), ring),
        (... == of_int(p) * (y * of_int(s)), a),
        (... == of_int(p) * of_int(r), b),
        (... == of_int(p * r), L.real_of_int_mul))
    return by(L.is_rat_intro, n, e)


@theorem(theory="rat")
def is_rat_inverse(x: real):
    given(hx=is_rat(x))
    show(is_rat(real_inverse(x)))
    if x == 0:
        o: of_int(int(0)) == 0 = L.real_of_int_0
        z: is_rat(of_int(int(0))) = L.is_rat_of_int
        i: real_inverse(real(0)) == 0 = L.real_inv_0
        j: x == 0
        k: real_inverse(x) == of_int(int(0)) = chain(
            (real_inverse(x) == real_inverse(real(0)), j), (... == 0, i), (... == of_int(int(0)), o))
        assert is_rat(real_inverse(x)), by(k, z)
    if ~(x == 0):
        ex: any(any(~(q == 0) and x * of_int(q) == of_int(p) for q in int) for p in int) = L.is_rat_elim
        p, h1 = choose(ex)
        q, h2 = choose(h1)
        a: x * of_int(q) == of_int(p) = auto
        n: ~(q == 0) = auto
        m: ~(of_int(q) == 0) = L.real_of_int_neq_0
        nx: ~(x == 0)
        i: real_inverse(x) * x == 1 = L.real_mul_linv
        e: real_inverse(x) * of_int(p) == of_int(q) = chain(
            (real_inverse(x) * of_int(p) == real_inverse(x) * (x * of_int(q)), a),
            (... == (real_inverse(x) * x) * of_int(q), ring), (... == 1 * of_int(q), i), (... == of_int(q), ring))
        if p == 0:
            p0: p == 0
            z: of_int(int(0)) == 0 = L.real_of_int_0
            f: of_int(q) == 0 = chain((of_int(q) == real_inverse(x) * of_int(p), e),
                                      (... == real_inverse(x) * of_int(int(0)), p0),
                                      (... == real_inverse(x) * 0, z), (... == 0, ring))
            assert False, by(auto, f, m)
        c: implies(p == 0, False)
        np: ~(p == 0) = by(auto, c)
        assert is_rat(real_inverse(x)), by(L.is_rat_intro, np, e)
    y1: implies(x == 0, is_rat(real_inverse(x)))
    y2: implies(~(x == 0), is_rat(real_inverse(x)))
    return by(auto, y1, y2)


@theorem(theory="rat")
def is_rat_exists():
    show(any(is_rat(x) for x in real))
    a: is_rat(real(nat(0))) = L.is_rat_of_nat
    return by(witness=real(nat(0)))


@theorem(theory="rat")
def is_rat_of_rat(x: rat):
    show(is_rat(of_rat(x)))
    a: rat_of_real(of_rat(x)) == x = L.rat_abs_rep
    b: of_rat(rat_of_real(of_rat(x))) == of_rat(x) = by(a)
    return L.rat_rep_abs


@theorem(theory="rat")
def real_of_rat_of_nat(n: nat):
    show(of_rat(rat(n)) == real(n))
    a: is_rat(real(n)) = L.is_rat_of_nat
    return chain((of_rat(rat(n)) == of_rat(rat_of_real(real(n))), L.rat_of_nat_def), (... == real(n), L.rat_rep_abs))


@theorem(theory="rat")
def real_of_rat_of_int(m: int):
    show(of_rat(rat_of_int(m)) == of_int(m))
    a: is_rat(of_int(m)) = L.is_rat_of_int
    return chain((of_rat(rat_of_int(m)) == of_rat(rat_of_real(of_int(m))), L.rat_of_int_def),
                 (... == of_int(m), L.rat_rep_abs))


@theorem(theory="rat")
def real_of_rat_0():
    show(of_rat(rat(0)) == 0)
    r: real(0) == real(nat(0)) = L.real_zero_def
    return chain((of_rat(rat(0)) == of_rat(rat(nat(0))), L.rat_zero_def),
                 (... == real(nat(0)), L.real_of_rat_of_nat), (... == 0, r))


@theorem(theory="rat")
def real_of_rat_1():
    show(of_rat(rat(1)) == 1)
    r: real(1) == real(nat(1)) = L.real_one_def
    return chain((of_rat(rat(1)) == of_rat(rat(nat(1))), L.rat_one_def),
                 (... == real(nat(1)), L.real_of_rat_of_nat), (... == 1, r))


@theorem(theory="rat")
def real_of_rat_add(x: rat, y: rat):
    show(of_rat(x) + of_rat(y) == of_rat(x + y))
    a: is_rat(of_rat(x)) = L.is_rat_of_rat
    b: is_rat(of_rat(y)) = L.is_rat_of_rat
    c: is_rat(of_rat(x) + of_rat(y)) = L.is_rat_add
    e: of_rat(rat_of_real(of_rat(x) + of_rat(y))) == of_rat(x) + of_rat(y) = L.rat_rep_abs
    return chain((of_rat(x) + of_rat(y) == of_rat(rat_of_real(of_rat(x) + of_rat(y))), e), (... == of_rat(x + y), L.rat_plus_def))


@theorem(theory="rat")
def real_of_rat_neg(x: rat):
    show(-of_rat(x) == of_rat(-x))
    a: is_rat(of_rat(x)) = L.is_rat_of_rat
    b: is_rat(-of_rat(x)) = L.is_rat_neg
    e: of_rat(rat_of_real(-of_rat(x))) == -of_rat(x) = L.rat_rep_abs
    return chain((-of_rat(x) == of_rat(rat_of_real(-of_rat(x))), e), (... == of_rat(-x), L.rat_uminus_def))


@theorem(theory="rat")
def real_of_rat_minus(x: rat, y: rat):
    show(of_rat(x) - of_rat(y) == of_rat(x - y))
    return chain((of_rat(x) - of_rat(y) == of_rat(x) + -of_rat(y), ring),
                 (... == of_rat(x) + of_rat(-y), L.real_of_rat_neg),
                 (... == of_rat(x + -y), L.real_of_rat_add), (... == of_rat(x - y), L.rat_minus_def))


@theorem(theory="rat")
def real_of_rat_mul(x: rat, y: rat):
    show(of_rat(x) * of_rat(y) == of_rat(x * y))
    a: is_rat(of_rat(x)) = L.is_rat_of_rat
    b: is_rat(of_rat(y)) = L.is_rat_of_rat
    c: is_rat(of_rat(x) * of_rat(y)) = L.is_rat_mul
    e: of_rat(rat_of_real(of_rat(x) * of_rat(y))) == of_rat(x) * of_rat(y) = L.rat_rep_abs
    return chain((of_rat(x) * of_rat(y) == of_rat(rat_of_real(of_rat(x) * of_rat(y))), e),
                 (... == of_rat(x * y), L.rat_times_def))


@theorem(theory="rat")
def real_of_rat_inverse(x: rat):
    show(real_inverse(of_rat(x)) == of_rat(rat_inverse(x)))
    a: is_rat(of_rat(x)) = L.is_rat_of_rat
    b: is_rat(real_inverse(of_rat(x))) = L.is_rat_inverse
    e: of_rat(rat_of_real(real_inverse(of_rat(x)))) == real_inverse(of_rat(x)) = L.rat_rep_abs
    return chain((real_inverse(of_rat(x)) == of_rat(rat_of_real(real_inverse(of_rat(x)))), e),
                 (... == of_rat(rat_inverse(x)), L.rat_inverse_def))


@theorem(theory="rat")
def real_of_rat_divide(x: rat, y: rat):
    show(of_rat(x) / of_rat(y) == of_rat(x / y))
    return chain((of_rat(x) / of_rat(y) == of_rat(x) * real_inverse(of_rat(y)), L.real_divide_def),
                 (... == of_rat(x) * of_rat(rat_inverse(y)), L.real_of_rat_inverse),
                 (... == of_rat(x * rat_inverse(y)), L.real_of_rat_mul),
                 (... == of_rat(x / y), L.rat_divide_def))


@theorem(theory="rat")
def real_of_rat_pow(x: rat, n: nat):
    show(power(of_rat(x), n) == of_rat(power(x, n)))
    match n:
        case 0:
            return chain((power(of_rat(x), nat(0)) == 1, L.real_nat_power_def_1), (... == of_rat(rat(1)), L.real_of_rat_1),
                         (... == of_rat(power(x, nat(0))), L.rat_nat_power_def_1))
        case Suc(k):
            ih: power(of_rat(x), k) == of_rat(power(x, k)) = real_of_rat_pow(x, k)
            assert power(of_rat(x), Suc(k)) == of_rat(power(x, Suc(k))), chain(
                (power(of_rat(x), Suc(k)) == of_rat(x) * power(of_rat(x), k), L.real_nat_power_def_2),
                (... == of_rat(x) * of_rat(power(x, k)), ih), (... == of_rat(x * power(x, k)), L.real_of_rat_mul),
                (... == of_rat(power(x, Suc(k))), L.rat_nat_power_def_2))


@theorem(theory="rat")
def real_of_rat_eq(x: rat, y: rat):
    show((of_rat(x) == of_rat(y)) == (x == y))
    if of_rat(x) == of_rat(y):
        h: of_rat(x) == of_rat(y)
        assert x == y, chain((x == rat_of_real(of_rat(x)), L.rat_abs_rep), (... == rat_of_real(of_rat(y)), h),
                             (... == y, L.rat_abs_rep))
    if x == y:
        k: x == y
        assert of_rat(x) == of_rat(y), by(k)
    return L.iffI


@theorem(theory="rat")
def real_of_rat_leq(x: rat, y: rat):
    show((of_rat(x) <= of_rat(y)) == (x <= y))
    return L.rat_less_eq_def


@theorem(theory="rat")
def real_of_rat_lt(x: rat, y: rat):
    show((of_rat(x) < of_rat(y)) == (x < y))
    e: (of_rat(y) <= of_rat(x)) == (y <= x) = L.real_of_rat_leq
    return chain(((of_rat(x) < of_rat(y)) == (~(of_rat(y) <= of_rat(x))), L.real_less_def),
                 (... == (~(y <= x)), e), (... == (x < y), L.rat_less_def))


@theorem(theory="rat")
def rat_le_antisym(x: rat, y: rat):
    given(h=x <= y, k=y <= x)
    show(x == y)
    a: of_rat(x) <= of_rat(y) = L.real_of_rat_leq
    b: of_rat(y) <= of_rat(x) = L.real_of_rat_leq
    assert of_rat(x) == of_rat(y), by(linarith)
    return L.real_of_rat_eq


@theorem(theory="rat")
def rat_add_assoc(x: rat, y: rat, z: rat):
    show(x + (y + z) == x + y + z)
    return ring


@theorem(theory="rat")
def rat_add_comm(x: rat, y: rat):
    show(x + y == y + x)
    return ring


@theorem(theory="rat")
def rat_mult_assoc(x: rat, y: rat, z: rat):
    show(x * (y * z) == x * y * z)
    return ring


@theorem(theory="rat")
def rat_mult_comm(x: rat, y: rat):
    show(x * y == y * x)
    return ring


@theorem(theory="rat")
def rat_add_0_left(x: rat):
    show(0 + x == x)
    return ring


@theorem(theory="rat")
def rat_add_opp_l(x: rat):
    show(-x + x == 0)
    return ring


@theorem(theory="rat")
def rat_mul_1_l(x: rat):
    show(1 * x == x)
    return ring


@theorem(theory="rat")
def rat_mul_add_distr_l(x: rat, y: rat, z: rat):
    show(x * (y + z) == x * y + x * z)
    return ring


@theorem(theory="rat")
def rat_inverse_0():
    show(rat_inverse(rat(0)) == 0)
    assert of_rat(rat_inverse(rat(0))) == of_rat(rat(0)), chain(
        (of_rat(rat_inverse(rat(0))) == real_inverse(of_rat(rat(0))), L.real_of_rat_inverse),
        (... == real_inverse(real(0)), L.real_of_rat_0), (... == 0, L.real_inv_0),
        (... == of_rat(rat(0)), L.real_of_rat_0))
    return L.real_of_rat_eq


@theorem(theory="rat")
def rat_mul_inverse_l(x: rat):
    given(h=~(x == 0))
    show(rat_inverse(x) * x == 1)
    z: of_rat(rat(0)) == 0 = L.real_of_rat_0
    if of_rat(x) == 0:
        a: of_rat(x) == of_rat(rat(0)) = linarith
        b: x == 0 = L.real_of_rat_eq
        assert False, by(auto, b, h)
    c: implies(of_rat(x) == 0, False)
    n: ~(of_rat(x) == 0) = by(auto, c)
    assert of_rat(rat_inverse(x) * x) == of_rat(rat(1)), chain(
        (of_rat(rat_inverse(x) * x) == of_rat(rat_inverse(x)) * of_rat(x), L.real_of_rat_mul),
        (... == real_inverse(of_rat(x)) * of_rat(x), L.real_of_rat_inverse), (... == 1, L.real_mul_linv),
        (... == of_rat(rat(1)), L.real_of_rat_1))
    return L.real_of_rat_eq


@theorem(theory="rat")
def rat_le_refl(x: rat):
    show(x <= x)
    return linarith


@theorem(theory="rat")
def rat_le_trans(x: rat, y: rat, z: rat):
    given(h1=x <= y, h2=y <= z)
    show(x <= z)
    return linarith


@theorem(theory="rat")
def rat_lt_trans(x: rat, y: rat, z: rat):
    given(h1=x < y, h2=y < z)
    show(x < z)
    return linarith


@theorem(theory="rat")
def rat_let_trans(x: rat, y: rat, z: rat):
    given(h1=x <= y, h2=y < z)
    show(x < z)
    return linarith


@theorem(theory="rat")
def rat_lte_trans(x: rat, y: rat, z: rat):
    given(h1=x < y, h2=y <= z)
    show(x < z)
    return linarith


@theorem(theory="rat")
def rat_le_total(x: rat, y: rat):
    show(x <= y or y <= x)
    if ~(x <= y):
        assert y <= x, by(linarith)
    return auto


@theorem(theory="rat")
def rat_le_add_mono_l(x: rat, y: rat, z: rat):
    given(h=y <= z)
    show(x + y <= x + z)
    return linarith


@theorem(theory="rat")
def rat_mul_nonneg(x: rat, y: rat):
    given(h1=0 <= x, h2=0 <= y)
    show(0 <= x * y)
    return nlinarith


@theorem(theory="rat")
def rat_of_int_add(m: int, n: int):
    show(rat_of_int(m) + rat_of_int(n) == rat_of_int(m + n))
    return linarith


@theorem(theory="rat")
def rat_of_int_mul(m: int, n: int):
    show(rat_of_int(m) * rat_of_int(n) == rat_of_int(m * n))
    return ring


@theorem(theory="rat")
def rat_of_int_eq(m: int, n: int):
    show((rat_of_int(m) == rat_of_int(n)) == (m == n))
    if rat_of_int(m) == rat_of_int(n):
        h: rat_of_int(m) == rat_of_int(n)
        a: of_int(m) == of_int(n) = chain(
            (of_int(m) == of_rat(rat_of_int(m)), L.real_of_rat_of_int), (... == of_rat(rat_of_int(n)), h),
            (... == of_int(n), L.real_of_rat_of_int))
        assert m == n, by(L.real_of_int_eq)
    if m == n:
        k: m == n
        assert rat_of_int(m) == rat_of_int(n), by(k)
    return L.iffI


@theorem(theory="rat")
def rat_of_int_leq(m: int, n: int):
    show((rat_of_int(m) <= rat_of_int(n)) == (m <= n))
    a: of_rat(rat_of_int(m)) == of_int(m) = L.real_of_rat_of_int
    b: of_rat(rat_of_int(n)) == of_int(n) = L.real_of_rat_of_int
    return chain(((rat_of_int(m) <= rat_of_int(n)) == (of_rat(rat_of_int(m)) <= of_rat(rat_of_int(n))), L.real_of_rat_leq),
                 (... == (of_int(m) <= of_rat(rat_of_int(n))), a), (... == (of_int(m) <= of_int(n)), b),
                 (... == (m <= n), L.real_of_int_leq))


@theorem(theory="rat")
def rat_as_quotient(x: rat):
    show(any(any(~(q == 0) and x == rat_of_int(p) / rat_of_int(q) for q in int) for p in int))
    r: is_rat(of_rat(x)) = L.is_rat_of_rat
    ex: any(any(~(q == 0) and of_rat(x) == of_int(p) / of_int(q) for q in int) for p in int) = L.is_rat_def
    p, h1 = choose(ex)
    q, h2 = choose(h1)
    n: ~(q == 0) = auto
    d: of_rat(x) == of_int(p) / of_int(q) = auto
    e: of_rat(x) == of_rat(rat_of_int(p) / rat_of_int(q)) = chain(
        (of_rat(x) == of_int(p) / of_int(q), d),
        (... == of_rat(rat_of_int(p)) / of_int(q), L.real_of_rat_of_int),
        (... == of_rat(rat_of_int(p)) / of_rat(rat_of_int(q)), L.real_of_rat_of_int),
        (... == of_rat(rat_of_int(p) / rat_of_int(q)), L.real_of_rat_divide))
    f: x == rat_of_int(p) / rat_of_int(q) = L.real_of_rat_eq
    assert any(~(q == 0) and x == rat_of_int(p) / rat_of_int(q) for q in int), by(witness=q)
    return by(witness=p)


@theorem(theory="rat")
def rat_dense(x: rat, y: rat):
    given(h=x < y)
    show(any(x < z and z < y for z in rat))
    a: x < (x + y) / 2 = linarith
    b: (x + y) / 2 < y = linarith
    return by(witness=(x + y) / 2)
