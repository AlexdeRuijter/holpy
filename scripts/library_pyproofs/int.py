# ruff: noqa: F821, F841
"""Proofs of ``int`` theorems.

``int`` is a datatype, ``of_nat n`` or ``neg_suc m`` (which is ``-(m + 1)``). The first part
shows, by cases on it, that ``of_int`` into the reals is one to one and keeps ``+``, ``-``,
``*``, ``^``, ``≤`` and ``<``. ``by(linarith)`` and ``by(ring)`` on int need nothing else."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, chain, choose, given, implies, linarith, nlinarith, ring, show, theorem


@theorem(theory="int")
def real_of_int_of_nat(n: nat):
    show(of_int(int(n)) == real(n))
    return L.of_int_def_1


@theorem(theory="int")
def real_of_int_0():
    show(of_int(int(0)) == 0)
    z: int(0) == of_nat(0) = L.int_zero_def
    r: real(0) == of_nat(0) = L.real_zero_def
    return chain((of_int(int(0)) == of_int(of_nat(0)), z), (... == of_nat(0), L.of_int_def_1), (... == 0, r))


@theorem(theory="int")
def real_of_int_1():
    show(of_int(int(1)) == 1)
    z: int(1) == of_nat(1) = L.int_one_def
    r: real(1) == of_nat(1) = L.real_one_def
    return chain((of_int(int(1)) == of_int(of_nat(1)), z), (... == of_nat(1), L.of_int_def_1), (... == 1, r))


@theorem(theory="int")
def real_of_nat_suc(n: nat):
    show(real(Suc(n)) == real(n) + 1)
    s: Suc(n) == n + 1 = auto
    o: real(1) == real(nat(1)) = L.real_one_def
    return chain((real(Suc(n)) == real(n + 1), s), (... == real(n) + real(nat(1)), L.real_of_nat_add),
                 (... == real(n) + 1, o))


@theorem(theory="int")
def real_of_int_neg(m: int):
    show(-of_int(m) == of_int(-m))
    match m:
        case of_nat(n):
            match n:
                case 0:
                    e: -int(nat(0)) == int(nat(0)) = L.int_uminus_def_1
                    a: of_int(int(nat(0))) == real(nat(0)) = L.of_int_def_1
                    r: real(0) == real(nat(0)) = L.real_zero_def
                    assert of_int(-int(nat(0))) == of_int(int(nat(0))), by(e)
                    return linarith
                case Suc(k):
                    e: -int(Suc(k)) == neg_suc(k) = L.int_uminus_def_2
                    a: of_int(int(Suc(k))) == real(Suc(k)) = L.of_int_def_1
                    b: of_int(neg_suc(k)) == -real(Suc(k)) = L.of_int_def_2
                    assert of_int(-int(Suc(k))) == of_int(neg_suc(k)), by(e)
                    assert -of_int(int(Suc(k))) == of_int(-int(Suc(k))), by(linarith)
        case neg_suc(k):
            e: -neg_suc(k) == int(Suc(k)) = L.int_uminus_def_3
            a: of_int(int(Suc(k))) == real(Suc(k)) = L.of_int_def_1
            b: of_int(neg_suc(k)) == -real(Suc(k)) = L.of_int_def_2
            assert of_int(-neg_suc(k)) == of_int(int(Suc(k))), by(e)
            return linarith


@theorem(theory="int")
def real_of_int_of_diff(m: nat, n: nat):
    show(of_int(int_of_diff(m, n)) == real(m) - real(n))
    d: int_of_diff(m, n) == IF(n <= m, int(m - n), -int(n - m)) = L.int_of_diff_def
    if n <= m:
        e: int_of_diff(m, n) == int(m - n) = by(d, L.if_P)
        r: m - n + n == m = linarith
        a: of_int(int(m - n)) == real(m - n) = L.of_int_def_1
        b: real(m - n) + real(n) == real(m - n + n) == real(m) = by(L.real_of_nat_add, r)
        assert of_int(int_of_diff(m, n)) == of_int(int(m - n)), by(e)
        assert of_int(int_of_diff(m, n)) == real(m) - real(n), by(linarith)
    else:
        e: int_of_diff(m, n) == -int(n - m) = by(d, L.if_not_P)
        r: n - m + m == n = linarith
        a: of_int(int(n - m)) == real(n - m) = L.of_int_def_1
        c: -of_int(int(n - m)) == of_int(-int(n - m)) = L.real_of_int_neg
        b: real(n - m) + real(m) == real(n - m + m) == real(n) = by(L.real_of_nat_add, r)
        assert of_int(int_of_diff(m, n)) == of_int(-int(n - m)), by(e)
        assert of_int(int_of_diff(m, n)) == real(m) - real(n), by(linarith)


@theorem(theory="int")
def real_of_int_neg_suc(m: nat):
    show(of_int(neg_suc(m)) == -(real(m) + 1))
    a: of_int(neg_suc(m)) == -real(Suc(m)) = L.of_int_def_2
    b: real(Suc(m)) == real(m) + 1 = L.real_of_nat_suc
    return linarith


@theorem(theory="int")
def real_of_int_add(m: int, n: int):
    show(of_int(m) + of_int(n) == of_int(m + n))
    match m:
        case of_nat(a):
            ha: of_int(int(a)) == real(a) = L.of_int_def_1
            match n:
                case of_nat(b):
                    hb: of_int(int(b)) == real(b) = L.of_int_def_1
                    e: int(a) + int(b) == int(a + b) = L.int_plus_def_1
                    hc: of_int(int(a + b)) == real(a + b) = L.of_int_def_1
                    hs: real(a) + real(b) == real(a + b) = L.real_of_nat_add
                    assert of_int(int(a) + int(b)) == of_int(int(a + b)), by(e)
                    return linarith
                case neg_suc(b):
                    hb: of_int(neg_suc(b)) == -real(Suc(b)) = L.of_int_def_2
                    e: int(a) + neg_suc(b) == int_of_diff(a, Suc(b)) = L.int_plus_def_2
                    hc: of_int(int_of_diff(a, Suc(b))) == real(a) - real(Suc(b)) = L.real_of_int_of_diff
                    assert of_int(int(a) + neg_suc(b)) == of_int(int_of_diff(a, Suc(b))), by(e)
                    return linarith
        case neg_suc(a):
            ha: of_int(neg_suc(a)) == -(real(a) + 1) = L.real_of_int_neg_suc
            match n:
                case of_nat(b):
                    hb: of_int(int(b)) == real(b) = L.of_int_def_1
                    e: neg_suc(a) + int(b) == int_of_diff(b, Suc(a)) = L.int_plus_def_3
                    hc: of_int(int_of_diff(b, Suc(a))) == real(b) - real(Suc(a)) = L.real_of_int_of_diff
                    hs: real(Suc(a)) == real(a) + 1 = L.real_of_nat_suc
                    assert of_int(neg_suc(a) + int(b)) == of_int(int_of_diff(b, Suc(a))), by(e)
                    return linarith
                case neg_suc(b):
                    hb: of_int(neg_suc(b)) == -(real(b) + 1) = L.real_of_int_neg_suc
                    e: neg_suc(a) + neg_suc(b) == neg_suc(Suc(a + b)) = L.int_plus_def_4
                    hc: of_int(neg_suc(Suc(a + b))) == -(real(Suc(a + b)) + 1) = L.real_of_int_neg_suc
                    hs: real(Suc(a + b)) == real(a + b) + 1 = L.real_of_nat_suc
                    ht: real(a) + real(b) == real(a + b) = L.real_of_nat_add
                    assert of_int(neg_suc(a) + neg_suc(b)) == of_int(neg_suc(Suc(a + b))), by(e)
                    return linarith


@theorem(theory="int")
def real_of_int_minus(m: int, n: int):
    show(of_int(m) - of_int(n) == of_int(m - n))
    e: m - n == m + -n = L.int_minus_def
    a: of_int(m) + of_int(-n) == of_int(m + -n) = L.real_of_int_add
    b: -of_int(n) == of_int(-n) = L.real_of_int_neg
    assert of_int(m - n) == of_int(m + -n), by(e)
    return linarith


@theorem(theory="int")
def real_of_int_mul(m: int, n: int):
    show(of_int(m) * of_int(n) == of_int(m * n))
    match m:
        case of_nat(a):
            ha: of_int(int(a)) == real(a) = L.of_int_def_1
            match n:
                case of_nat(b):
                    hb: of_int(int(b)) == real(b) = L.of_int_def_1
                    e: int(a) * int(b) == int(a * b) = L.int_times_def_1
                    return chain((of_int(int(a)) * of_int(int(b)) == real(a) * real(b), (ha, hb)),
                                 (... == real(a * b), L.real_of_nat_mul),
                                 (... == of_int(int(a * b)), L.of_int_def_1),
                                 (... == of_int(int(a) * int(b)), e))
                case neg_suc(b):
                    hb: of_int(neg_suc(b)) == -real(Suc(b)) = L.of_int_def_2
                    e: int(a) * neg_suc(b) == -int(a * Suc(b)) = L.int_times_def_2
                    return chain((of_int(int(a)) * of_int(neg_suc(b)) == real(a) * -real(Suc(b)), (ha, hb)),
                                 (... == -(real(a) * real(Suc(b))), ring),
                                 (... == -real(a * Suc(b)), L.real_of_nat_mul),
                                 (... == -of_int(int(a * Suc(b))), L.of_int_def_1),
                                 (... == of_int(-int(a * Suc(b))), L.real_of_int_neg),
                                 (... == of_int(int(a) * neg_suc(b)), e))
        case neg_suc(a):
            ha: of_int(neg_suc(a)) == -real(Suc(a)) = L.of_int_def_2
            match n:
                case of_nat(b):
                    hb: of_int(int(b)) == real(b) = L.of_int_def_1
                    e: neg_suc(a) * int(b) == -int(Suc(a) * b) = L.int_times_def_3
                    return chain((of_int(neg_suc(a)) * of_int(int(b)) == -real(Suc(a)) * real(b), (ha, hb)),
                                 (... == -(real(Suc(a)) * real(b)), ring),
                                 (... == -real(Suc(a) * b), L.real_of_nat_mul),
                                 (... == -of_int(int(Suc(a) * b)), L.of_int_def_1),
                                 (... == of_int(-int(Suc(a) * b)), L.real_of_int_neg),
                                 (... == of_int(neg_suc(a) * int(b)), e))
                case neg_suc(b):
                    hb: of_int(neg_suc(b)) == -real(Suc(b)) = L.of_int_def_2
                    e: neg_suc(a) * neg_suc(b) == int(Suc(a) * Suc(b)) = L.int_times_def_4
                    return chain((of_int(neg_suc(a)) * of_int(neg_suc(b)) == -real(Suc(a)) * -real(Suc(b)), (ha, hb)),
                                 (... == real(Suc(a)) * real(Suc(b)), ring),
                                 (... == real(Suc(a) * Suc(b)), L.real_of_nat_mul),
                                 (... == of_int(int(Suc(a) * Suc(b))), L.of_int_def_1),
                                 (... == of_int(neg_suc(a) * neg_suc(b)), e))


@theorem(theory="int")
def real_of_int_pow(m: int, n: nat):
    show(power(of_int(m), n) == of_int(power(m, n)))
    match n:
        case 0:
            e: power(m, nat(0)) == 1 = L.int_nat_power_def_1
            return chain((power(of_int(m), nat(0)) == 1, L.real_nat_power_def_1),
                         (... == of_int(int(1)), L.real_of_int_1),
                         (... == of_int(power(m, nat(0))), e))
        case Suc(k):
            ih = real_of_int_pow(m, k)
            e: power(m, Suc(k)) == m * power(m, k) = L.int_nat_power_def_2
            c = chain((power(of_int(m), Suc(k)) == of_int(m) * power(of_int(m), k), L.real_nat_power_def_2),
                         (... == of_int(m) * of_int(power(m, k)), ih),
                         (... == of_int(m * power(m, k)), L.real_of_int_mul),
                         (... == of_int(power(m, Suc(k))), e))
            assert power(of_int(m), Suc(k)) == of_int(power(m, Suc(k))), by(c)


@theorem(theory="int")
def real_of_int_inj(m: int, n: int):
    given(h=of_int(m) == of_int(n))
    show(m == n)
    match m:
        case of_nat(a):
            ha: of_int(int(a)) == real(a) = L.of_int_def_1
            pa: 0 <= real(a) = L.real_pos
            match n:
                case of_nat(b):
                    hb: of_int(int(b)) == real(b) = L.of_int_def_1
                    assert real(a) == real(b), by(linarith)
                    e: a == b = L.real_of_nat_eq
                    assert int(a) == int(b), by(e)
                case neg_suc(b):
                    hb: of_int(neg_suc(b)) == -(real(b) + 1) = L.real_of_int_neg_suc
                    pb: 0 <= real(b) = L.real_pos
                    assert False, by(linarith)
                    return L.falseE
        case neg_suc(a):
            ha: of_int(neg_suc(a)) == -(real(a) + 1) = L.real_of_int_neg_suc
            pa: 0 <= real(a) = L.real_pos
            match n:
                case of_nat(b):
                    hb: of_int(int(b)) == real(b) = L.of_int_def_1
                    pb: 0 <= real(b) = L.real_pos
                    assert False, by(linarith)
                    return L.falseE
                case neg_suc(b):
                    hb: of_int(neg_suc(b)) == -(real(b) + 1) = L.real_of_int_neg_suc
                    assert real(a) == real(b), by(linarith)
                    e: a == b = L.real_of_nat_eq
                    assert neg_suc(a) == neg_suc(b), by(e)


@theorem(theory="int")
def real_of_int_eq(m: int, n: int):
    show((of_int(m) == of_int(n)) == (m == n))
    if of_int(m) == of_int(n):
        assert m == n, by(L.real_of_int_inj)
    if m == n:
        e: m == n
        assert of_int(m) == of_int(n), by(e)
    return L.iffI


@theorem(theory="int")
def int_nonneg_of_nat(m: int):
    given(h=0 <= of_int(m))
    show(any(m == int(k) for k in nat))
    match m:
        case of_nat(a):
            assert int(a) == int(a), by(auto)
            return by(witness=a)
        case neg_suc(a):
            ha: of_int(neg_suc(a)) == -(real(a) + 1) = L.real_of_int_neg_suc
            pa: 0 <= real(a) = L.real_pos
            assert False, by(linarith)
            return L.falseE


@theorem(theory="int")
def real_of_int_leq(m: int, n: int):
    show((of_int(m) <= of_int(n)) == (m <= n))
    s: of_int(n) - of_int(m) == of_int(n - m) = L.real_of_int_minus
    if of_int(m) <= of_int(n):
        assert 0 <= of_int(n - m), by(linarith)
        ex: any(n - m == int(k) for k in nat) = L.int_nonneg_of_nat
        k, hk = choose(ex)
        a: of_int(m) + of_int(int(k)) == of_int(m + int(k)) = L.real_of_int_add
        assert of_int(n - m) == of_int(int(k)), by(hk)
        assert of_int(n) == of_int(m + int(k)), by(linarith)
        assert n == m + int(k), by(L.real_of_int_inj)
        assert any(n == m + int(k) for k in nat), by(witness=k)
        assert m <= n, by(L.int_less_eq_def)
    if m <= n:
        ex: any(n == m + int(k) for k in nat) = L.int_less_eq_def
        k, hk = choose(ex)
        a: of_int(m) + of_int(int(k)) == of_int(m + int(k)) = L.real_of_int_add
        b: of_int(int(k)) == real(k) = L.of_int_def_1
        c: 0 <= real(k) = L.real_pos
        assert of_int(n) == of_int(m + int(k)), by(hk)
        assert of_int(m) <= of_int(n), by(linarith)
    return L.iffI


@theorem(theory="int")
def real_of_int_lt(m: int, n: int):
    show((of_int(m) < of_int(n)) == (m < n))
    e: (of_int(n) <= of_int(m)) == (n <= m) = L.real_of_int_leq
    return chain(((of_int(m) < of_int(n)) == (~(of_int(n) <= of_int(m))), L.real_less_def),
                 (... == (~(n <= m)), e), (... == (m < n), L.int_less_def))


@theorem(theory="int")
def real_of_int_gt(m: int, n: int):
    show((of_int(m) > of_int(n)) == (m > n))
    return L.real_of_int_lt


@theorem(theory="int")
def real_of_int_geq(m: int, n: int):
    show((of_int(m) >= of_int(n)) == (m >= n))
    return L.real_of_int_leq


@theorem(theory="int")
def int_less_add1(m: int, n: int):
    show((m < n) == (m + 1 <= n))
    s: of_int(n) - of_int(m) == of_int(n - m) = L.real_of_int_minus
    a: of_int(m) + of_int(int(1)) == of_int(m + 1) = L.real_of_int_add
    o: of_int(int(1)) == 1 = L.real_of_int_1
    if m < n:
        lt: of_int(m) < of_int(n) = L.real_of_int_lt
        assert 0 <= of_int(n - m), by(linarith)
        ex: any(n - m == int(k) for k in nat) = L.int_nonneg_of_nat
        k, hk = choose(ex)
        b: of_int(n - m) == of_int(int(k)) = hk
        c: of_int(int(k)) == real(k) = L.of_int_def_1
        d: 0 < real(k) = linarith
        z: real(0) == real(nat(0)) = L.real_zero_def
        assert real(nat(0)) < real(k), by(linarith)
        assert 0 < k, by(L.real_of_nat_lt)
        assert 1 <= k, by(linarith)
        f: real(nat(1)) <= real(k) = L.real_of_nat_le
        u: real(1) == real(nat(1)) = L.real_one_def
        assert of_int(m + 1) <= of_int(n), by(linarith)
        assert m + 1 <= n, by(L.real_of_int_leq)
    if m + 1 <= n:
        assert of_int(m + 1) <= of_int(n), by(L.real_of_int_leq)
        assert of_int(m) < of_int(n), by(linarith)
        assert m < n, by(L.real_of_int_lt)
    return L.iffI


@theorem(theory="int")
def int_le_antisym(m: int, n: int):
    given(h=m <= n, k=n <= m)
    show(m == n)
    a: of_int(m) <= of_int(n) = L.real_of_int_leq
    b: of_int(n) <= of_int(m) = L.real_of_int_leq
    assert of_int(m) == of_int(n), by(linarith)
    return L.real_of_int_eq


@theorem(theory="int")
def int_add_assoc(x: int, y: int, z: int):
    show(x + (y + z) == x + y + z)
    return ring


@theorem(theory="int")
def int_add_comm(x: int, y: int):
    show(x + y == y + x)
    return ring


@theorem(theory="int")
def int_mult_assoc(x: int, y: int, z: int):
    show(x * (y * z) == x * y * z)
    return ring


@theorem(theory="int")
def int_mult_comm(x: int, y: int):
    show(x * y == y * x)
    return ring


@theorem(theory="int")
def add_opp_r(m: int, n: int):
    show(n + -m == n - m)
    return ring


@theorem(theory="int")
def sub_0_l(n: int):
    show(0 - n == -n)
    return ring


@theorem(theory="int")
def sub_diag(n: int):
    show(n - n == 0)
    return ring


@theorem(theory="int")
def add_opp_diag_l(n: int):
    show(-n + n == 0)
    return ring


@theorem(theory="int")
def add_opp_diag_r(n: int):
    show(n + -n == 0)
    return ring


@theorem(theory="int")
def add_opp_l(m: int, n: int):
    show(-m + n == n - m)
    return ring


@theorem(theory="int")
def add_sub_assoc(m: int, n: int, p: int):
    show(n + (m - p) == n + m - p)
    return ring


@theorem(theory="int")
def opp_involutive(n: int):
    show(--n == n)
    return ring


@theorem(theory="int")
def opp_add_distr(m: int, n: int):
    show(-(n + m) == -n + -m)
    return ring


@theorem(theory="int")
def opp_sub_distr(m: int, n: int):
    show(-(n - m) == -n + m)
    return ring


@theorem(theory="int")
def opp_inj(m: int, n: int):
    given(h=-n == -m)
    show(n == m)
    return linarith


@theorem(theory="int")
def opp_inj_wd(m: int, n: int):
    show((-n == -m) == (n == m))
    if -n == -m:
        assert n == m, by(linarith)
    if n == m:
        assert -n == -m, by(linarith)
    return L.iffI


@theorem(theory="int")
def eq_opp_l(m: int, n: int):
    show((-n == m) == (n == -m))
    if -n == m:
        assert n == -m, by(linarith)
    if n == -m:
        assert -n == m, by(linarith)
    return L.iffI


@theorem(theory="int")
def eq_opp_r(m: int, n: int):
    show((n == -m) == (-n == m))
    if n == -m:
        assert -n == m, by(linarith)
    if -n == m:
        assert n == -m, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_sub_add_distr(m: int, n: int, p: int):
    show(n - (m + p) == n - m - p)
    return ring


@theorem(theory="int")
def int_sub_sub_distr(m: int, n: int, p: int):
    show(n - (m - p) == n - m + p)
    return ring


@theorem(theory="int")
def sub_opp_l(m: int, n: int):
    show(-n - m == -m - n)
    return ring


@theorem(theory="int")
def sub_opp_r(m: int, n: int):
    show(n - -m == n + m)
    return ring


@theorem(theory="int")
def add_sub_swap(m: int, n: int, p: int):
    show(n + m - p == n - p + m)
    return ring


@theorem(theory="int")
def sub_cancel_l(m: int, n: int, p: int):
    show((n - m == n - p) == (m == p))
    if n - m == n - p:
        assert m == p, by(linarith)
    if m == p:
        assert n - m == n - p, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_cancel_r(m: int, n: int, p: int):
    show((n - p == m - p) == (n == m))
    if n - p == m - p:
        assert n == m, by(linarith)
    if n == m:
        assert n - p == m - p, by(linarith)
    return L.iffI


@theorem(theory="int")
def add_move_l(m: int, n: int, p: int):
    show((n + m == p) == (m == p - n))
    if n + m == p:
        assert m == p - n, by(linarith)
    if m == p - n:
        assert n + m == p, by(linarith)
    return L.iffI


@theorem(theory="int")
def add_move_r(m: int, n: int, p: int):
    show((n + m == p) == (n == p - m))
    if n + m == p:
        assert n == p - m, by(linarith)
    if n == p - m:
        assert n + m == p, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_move_l(m: int, n: int, p: int):
    show((n - m == p) == (-m == p - n))
    if n - m == p:
        assert -m == p - n, by(linarith)
    if -m == p - n:
        assert n - m == p, by(linarith)
    return L.iffI


@theorem(theory="int")
def add_move_0_1(m: int, n: int):
    show((n + m == 0) == (m == -n))
    if n + m == 0:
        assert m == -n, by(linarith)
    if m == -n:
        assert n + m == 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def add_move_0_r(m: int, n: int):
    show((n + m == 0) == (n == -m))
    if n + m == 0:
        assert n == -m, by(linarith)
    if n == -m:
        assert n + m == 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_move_0_l(m: int, n: int):
    show((n - m == 0) == (-m == -n))
    if n - m == 0:
        assert -m == -n, by(linarith)
    if -m == -n:
        assert n - m == 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_sub_move_0_r(m: int, n: int):
    show((n - m == 0) == (n == m))
    if n - m == 0:
        assert n == m, by(linarith)
    if n == m:
        assert n - m == 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def add_simpl_l(m: int, n: int):
    show(n + m - n == m)
    return ring


@theorem(theory="int")
def add_simpl_r(m: int, n: int):
    show(n + m - m == n)
    return ring


@theorem(theory="int")
def sub_simpl_l(m: int, n: int):
    show(-n - m + n == -m)
    return ring


@theorem(theory="int")
def sub_simp_r(m: int, n: int):
    show(n - m + m == n)
    return ring


@theorem(theory="int")
def add_add_simpl_l_l(m: int, n: int, p: int):
    show(n + m - (n + p) == m - p)
    return ring


@theorem(theory="int")
def add_add_simpl_l_r(m: int, n: int, p: int):
    show(n + m - (p + n) == m - p)
    return ring


@theorem(theory="int")
def add_add_simpl_r_l(m: int, n: int, p: int):
    show(n + m - (m + p) == n - p)
    return ring


@theorem(theory="int")
def add_add_simpl_r_r(m: int, n: int, p: int):
    show(n + m - (p + m) == n - p)
    return ring


@theorem(theory="int")
def sub_add_simpl_r_l(m: int, n: int, p: int):
    show(n - m + (m + p) == n + p)
    return ring


@theorem(theory="int")
def sub_add_simpl_r_r(m: int, n: int, p: int):
    show(n - m + (p + m) == n + p)
    return ring


@theorem(theory="int")
def add_neg_neg(m: int, n: int):
    given(h1=n < 0, h2=m < 0)
    show(n + m < 0)
    return linarith


@theorem(theory="int")
def add_neg_nonpos(m: int, n: int):
    given(h1=n < 0, h2=m <= 0)
    show(n + m < 0)
    return linarith


@theorem(theory="int")
def add_nonpos_neg(m: int, n: int):
    given(h1=n <= 0, h2=m < 0)
    show(n + m < 0)
    return linarith


@theorem(theory="int")
def add_nonpos_nonpos(m: int, n: int):
    given(h1=n <= 0, h2=m <= 0)
    show(n + m <= 0)
    return linarith


@theorem(theory="int")
def lt_0_sub(m: int, n: int):
    show((0 < m - n) == (n < m))
    if 0 < m - n:
        assert n < m, by(linarith)
    if n < m:
        assert 0 < m - n, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_0_sub(m: int, n: int):
    show((0 <= m - n) == (n <= m))
    if 0 <= m - n:
        assert n <= m, by(linarith)
    if n <= m:
        assert 0 <= m - n, by(linarith)
    return L.iffI


@theorem(theory="int")
def opp_lt_mono(m: int, n: int):
    show((n < m) == (-m < -n))
    if n < m:
        assert -m < -n, by(linarith)
    if -m < -n:
        assert n < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def opp_le_mono(m: int, n: int):
    show((n <= m) == (-m <= -n))
    if n <= m:
        assert -m <= -n, by(linarith)
    if -m <= -n:
        assert n <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def opp_pos_neg(m: int, n: int):
    show((0 < -n) == (n < 0))
    if 0 < -n:
        assert n < 0, by(linarith)
    if n < 0:
        assert 0 < -n, by(linarith)
    return L.iffI


@theorem(theory="int")
def opp_neg_pos(m: int, n: int):
    show((-n < 0) == (0 < n))
    if -n < 0:
        assert 0 < n, by(linarith)
    if 0 < n:
        assert -n < 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def opp_nonneg_nonpos(m: int, n: int):
    show((0 <= -n) == (n <= 0))
    if 0 <= -n:
        assert n <= 0, by(linarith)
    if n <= 0:
        assert 0 <= -n, by(linarith)
    return L.iffI


@theorem(theory="int")
def opp_nonpos_nonneg(n: int):
    show((-n <= 0) == (0 <= n))
    if -n <= 0:
        assert 0 <= n, by(linarith)
    if 0 <= n:
        assert -n <= 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_lt_mono_l(m: int, n: int, p: int):
    show((n < m) == (p - m < p - n))
    if n < m:
        assert p - m < p - n, by(linarith)
    if p - m < p - n:
        assert n < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_lt_mono_r(m: int, n: int, p: int):
    show((n < m) == (n - p < m - p))
    if n < m:
        assert n - p < m - p, by(linarith)
    if n - p < m - p:
        assert n < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_lt_mono(m: int, n: int, p: int, q: int):
    given(h1=n < m, h2=q < p)
    show(n - p < m - q)
    return linarith


@theorem(theory="int")
def sub_le_mono_l(m: int, n: int, p: int):
    show((n <= m) == (p - m <= p - n))
    if n <= m:
        assert p - m <= p - n, by(linarith)
    if p - m <= p - n:
        assert n <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_le_mono_r(m: int, n: int, p: int):
    show((n <= m) == (n - p <= m - p))
    if n <= m:
        assert n - p <= m - p, by(linarith)
    if n - p <= m - p:
        assert n <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_le_mono(m: int, n: int, p: int, q: int):
    given(h1=n <= m, h2=q <= p)
    show(n - p <= m - q)
    return linarith


@theorem(theory="int")
def sub_lt_le_mono(m: int, n: int, p: int, q: int):
    given(h1=n < m, h2=q <= p)
    show(n - p < m - q)
    return linarith


@theorem(theory="int")
def sub_le_lt_mono(m: int, n: int, p: int, q: int):
    given(h1=n <= m, h2=q < p)
    show(n - p < m - q)
    return linarith


@theorem(theory="int")
def le_lt_sub_lt(m: int, n: int, p: int, q: int):
    given(h1=n <= m, h2=p - n < q - m)
    show(p < q)
    return linarith


@theorem(theory="int")
def lt_le_sub_lt(m: int, n: int, p: int, q: int):
    given(h1=n < m, h2=p - n <= q - m)
    show(p < q)
    return linarith


@theorem(theory="int")
def le_le_sub_lt(m: int, n: int, p: int, q: int):
    given(h1=n <= m, h2=p - n <= q - m)
    show(p <= q)
    return linarith


@theorem(theory="int")
def lt_add_lt_sub_r(m: int, n: int, p: int):
    show((n + p < m) == (n < m - p))
    if n + p < m:
        assert n < m - p, by(linarith)
    if n < m - p:
        assert n + p < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_add_le_sub_r(m: int, n: int, p: int):
    show((n + p <= m) == (n <= m - p))
    if n + p <= m:
        assert n <= m - p, by(linarith)
    if n <= m - p:
        assert n + p <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def lt_add_lt_sub_l(m: int, n: int, p: int):
    show((n + p < m) == (p < m - n))
    if n + p < m:
        assert p < m - n, by(linarith)
    if p < m - n:
        assert n + p < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_add_le_sub_l(m: int, n: int, p: int):
    show((n + p <= m) == (p <= m - n))
    if n + p <= m:
        assert p <= m - n, by(linarith)
    if p <= m - n:
        assert n + p <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def lt_sub_lt_add_r(m: int, n: int, p: int):
    show((n - p < m) == (n < m + p))
    if n - p < m:
        assert n < m + p, by(linarith)
    if n < m + p:
        assert n - p < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_sub_le_add_r(m: int, n: int, p: int):
    show((n - p <= m) == (n <= m + p))
    if n - p <= m:
        assert n <= m + p, by(linarith)
    if n <= m + p:
        assert n - p <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def lt_sub_lt_add_l(m: int, n: int, p: int):
    show((n - m < p) == (n < m + p))
    if n - m < p:
        assert n < m + p, by(linarith)
    if n < m + p:
        assert n - m < p, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_sub_le_add_l(m: int, n: int, p: int):
    show((n - m <= p) == (n <= m + p))
    if n - m <= p:
        assert n <= m + p, by(linarith)
    if n <= m + p:
        assert n - m <= p, by(linarith)
    return L.iffI


@theorem(theory="int")
def lt_sub_lt_add(m: int, n: int, p: int, q: int):
    show((n - m < p - q) == (n + q < m + p))
    if n - m < p - q:
        assert n + q < m + p, by(linarith)
    if n + q < m + p:
        assert n - m < p - q, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_sub_le_add(m: int, n: int, p: int, q: int):
    show((n - m <= p - q) == (n + q <= m + p))
    if n - m <= p - q:
        assert n + q <= m + p, by(linarith)
    if n + q <= m + p:
        assert n - m <= p - q, by(linarith)
    return L.iffI


@theorem(theory="int")
def lt_sub_pos(m: int, n: int):
    show((0 < m) == (n - m < n))
    if 0 < m:
        assert n - m < n, by(linarith)
    if n - m < n:
        assert 0 < m, by(linarith)
    return L.iffI


@theorem(theory="int")
def le_sub_nonneg(m: int, n: int):
    show((0 <= m) == (n - m <= n))
    if 0 <= m:
        assert n - m <= n, by(linarith)
    if n - m <= n:
        assert 0 <= m, by(linarith)
    return L.iffI


@theorem(theory="int")
def sub_lt_cases(m: int, n: int, p: int, q: int):
    given(h=n - m < p - q)
    show(n < m or q < p)
    if ~(n < m):
        assert q < p, by(linarith)
    return auto


@theorem(theory="int")
def sub_le_cases(m: int, n: int, p: int, q: int):
    given(h=n - m <= p - q)
    show(n <= m or q <= p)
    if ~(n <= m):
        assert q <= p, by(linarith)
    return auto


@theorem(theory="int")
def sub_neg_cases(m: int, n: int):
    given(h=n - m < 0)
    show(n < 0 or 0 < m)
    if ~(n < 0):
        assert 0 < m, by(linarith)
    return auto


@theorem(theory="int")
def sub_pos_cases(m: int, n: int):
    given(h=0 < n - m)
    show(0 < n or m < 0)
    if ~(0 < n):
        assert m < 0, by(linarith)
    return auto


@theorem(theory="int")
def sub_nonpos_cases(m: int, n: int):
    given(h=n - m <= 0)
    show(n <= 0 or 0 <= m)
    if ~(n <= 0):
        assert 0 <= m, by(linarith)
    return auto


@theorem(theory="int")
def sub_nonneg_cases(m: int, n: int):
    given(h=0 <= n - m)
    show(0 <= n or m <= 0)
    if ~(0 <= n):
        assert m <= 0, by(linarith)
    return auto


@theorem(theory="int")
def neg_pos_cases(n: int):
    show(~(n == 0) == (n < 0 or n > 0))
    if ~(n < 0) and ~(n > 0):
        assert n == 0, by(linarith)
    if n == 0:
        assert ~(n < 0), by(linarith)
        assert ~(n > 0), by(linarith)
    return auto


@theorem(theory="int")
def nonpos_pos_cases(n: int):
    show(n <= 0 or n > 0)
    if ~(n <= 0):
        assert n > 0, by(linarith)
    return auto


@theorem(theory="int")
def neg_nonneg_cases(n: int):
    show(n < 0 or n >= 0)
    if ~(n < 0):
        assert n >= 0, by(linarith)
    return auto


@theorem(theory="int")
def nonpos_nonneg_cases(n: int):
    show(n <= 0 or n >= 0)
    if ~(n <= 0):
        assert n >= 0, by(linarith)
    return auto


@theorem(theory="int")
def int_mul_0_r(n: int):
    show(n * 0 == 0)
    return ring


@theorem(theory="int")
def int_mul_add_distr_r(m: int, n: int, p: int):
    show((n + m) * p == n * p + m * p)
    return ring


@theorem(theory="int")
def int_mul_add_distr_l(m: int, n: int, p: int):
    show(n * (m + p) == n * m + n * p)
    return ring


@theorem(theory="int")
def int_mul_1_l(n: int):
    show(1 * n == n)
    return ring


@theorem(theory="int")
def int_mul_1_r(n: int):
    show(n * 1 == n)
    return ring


@theorem(theory="int")
def mul_shuffle0(m: int, n: int, p: int):
    show(n * m * p == n * p * m)
    return ring


@theorem(theory="int")
def mul_shuffle1(m: int, n: int, p: int, q: int):
    show(n * m * (p * q) == n * p * (m * q))
    return ring


@theorem(theory="int")
def mul_shuffle2(m: int, n: int, p: int, q: int):
    show(n * m * (p * q) == n * q * (m * p))
    return ring


@theorem(theory="int")
def mul_shuffle3(m: int, n: int, p: int, q: int):
    show(n * (m * p) == m * (n * p))
    return ring


@theorem(theory="int")
def mul_opp_l(m: int, n: int):
    show(-n * m == -(n * m))
    return ring


@theorem(theory="int")
def mul_opp_r(m: int, n: int):
    show(n * -m == -(n * m))
    return ring


@theorem(theory="int")
def mul_opp_opp(m: int, n: int):
    show(-n * -m == n * m)
    return ring


@theorem(theory="int")
def mul_opp_comm(m: int, n: int):
    show(-n * m == n * -m)
    return ring


@theorem(theory="int")
def mul_sub_distr_l(m: int, n: int, p: int):
    show(n * (m - p) == n * m - n * p)
    return ring


@theorem(theory="int")
def mul_sub_distr_r(m: int, n: int, p: int):
    show((n - m) * p == n * p - m * p)
    return ring


@theorem(theory="int")
def int_poly_neg1(m: int):
    show(-m == -1 * m)
    return ring


@theorem(theory="int")
def int_poly_neg2(m: int, n: int):
    show(m - n == m + -1 * n)
    return ring


@theorem(theory="int")
def int_power_1(m: int):
    show(power(m, nat(1)) == m)
    return ring


@theorem(theory="int")
def int_power_add(m: int, p: nat, q: nat):
    show(power(m, p + q) == power(m, p) * power(m, q))
    a: of_int(power(m, p)) * of_int(power(m, q)) == of_int(power(m, p) * power(m, q)) = L.real_of_int_mul
    assert of_int(power(m, p + q)) == of_int(power(m, p) * power(m, q)), chain(
        (of_int(power(m, p + q)) == power(of_int(m), p + q), L.real_of_int_pow),
        (... == power(of_int(m), p) * power(of_int(m), q), L.real_pow_add),
        (... == of_int(power(m, p)) * power(of_int(m), q), L.real_of_int_pow),
        (... == of_int(power(m, p)) * of_int(power(m, q)), L.real_of_int_pow),
        (... == of_int(power(m, p) * power(m, q)), a))
    return L.real_of_int_eq


@theorem(theory="int")
def int_add_0_right(n: int):
    show(n + 0 == n)
    return ring


@theorem(theory="int")
def int_add_0_left(n: int):
    show(0 + n == n)
    return ring


@theorem(theory="int")
def int_sub_n_0(n: int):
    show(n - 0 == n)
    return ring


@theorem(theory="int")
def int_mul_0_l(n: int):
    show(0 * n == 0)
    return ring


@theorem(theory="int")
def int_pow_1_r(n: int):
    show(power(n, nat(1)) == n)
    return ring


@theorem(theory="int")
def int_less(m: int, n: int):
    show((m < n) == (m - n < 0))
    if m < n:
        assert m - n < 0, by(linarith)
    if m - n < 0:
        assert m < n, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_leq(m: int, n: int):
    show((m <= n) == (m - n <= 0))
    if m <= n:
        assert m - n <= 0, by(linarith)
    if m - n <= 0:
        assert m <= n, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_gt(m: int, n: int):
    show((m > n) == (m - n > 0))
    if m > n:
        assert m - n > 0, by(linarith)
    if m - n > 0:
        assert m > n, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_geq(m: int, n: int):
    show((m >= n) == (m - n >= 0))
    if m >= n:
        assert m - n >= 0, by(linarith)
    if m - n >= 0:
        assert m >= n, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_lesseq_0(m: int, n: int):
    show((m <= 0) == (m < 1))
    if m <= 0:
        assert m < 1, by(linarith)
    if m < 1:
        assert m <= 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_greater_less(m: int):
    show((m > 0) == (-m < 0))
    if m > 0:
        assert -m < 0, by(linarith)
    if -m < 0:
        assert m > 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_greatereq_less(m: int):
    show((m >= 0) == (-m < 1))
    if m >= 0:
        assert -m < 1, by(linarith)
    if -m < 1:
        assert m >= 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_pos_mul_less(c: int, m: int, n: int):
    given(h=c > 0)
    show((m < n) == (c * m < c * n))
    if m < n:
        assert c * m < c * n, by(nlinarith)
    if c * m < c * n:
        assert m < n, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_neg_mul_less(c: int, m: int, n: int):
    given(h=c < 0)
    show((m < n) == (c * m > c * n))
    if m < n:
        assert c * m > c * n, by(nlinarith)
    if c * m > c * n:
        assert m < n, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_pos_mul_less_eq(c: int, m: int, n: int):
    given(h=c > 0)
    show((m <= n) == (c * m <= c * n))
    if m <= n:
        assert c * m <= c * n, by(nlinarith)
    if c * m <= c * n:
        assert m <= n, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_neg_mul_less_eq(c: int, m: int, n: int):
    given(h=c < 0)
    show((m <= n) == (c * m >= c * n))
    if m <= n:
        assert c * m >= c * n, by(nlinarith)
    if c * m >= c * n:
        assert m <= n, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_pos_mul_greater(c: int, m: int, n: int):
    given(h=c > 0)
    show((m > n) == (c * m > c * n))
    if m > n:
        assert c * m > c * n, by(nlinarith)
    if c * m > c * n:
        assert m > n, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_neg_mul_greater(c: int, m: int, n: int):
    given(h1=c < 0, h2=m > n)
    show(c * m < c * n)
    return nlinarith


@theorem(theory="int")
def int_pos_mul_greater_eq(c: int, m: int, n: int):
    given(h1=c > 0, h2=m >= n)
    show(c * m >= c * n)
    return nlinarith


@theorem(theory="int")
def int_neg_mul_greater_eq(c: int, m: int, n: int):
    given(h1=c < 0, h2=m >= n)
    show(c * m <= c * n)
    return nlinarith


@theorem(theory="int")
def int_great_to_geq(m: int):
    show((m > 0) == (m >= 1))
    if m > 0:
        assert m >= 1, by(linarith)
    if m >= 1:
        assert m > 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_leq_to_geq(m: int):
    show((m <= 0) == (-m >= 0))
    if m <= 0:
        assert -m >= 0, by(linarith)
    if -m >= 0:
        assert m <= 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_less_to_geq(m: int):
    show((m < 0) == (-m >= 1))
    if m < 0:
        assert -m >= 1, by(linarith)
    if -m >= 1:
        assert m < 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_geq_comp1(a: int, b: int, x: int):
    given(h1=x >= a, h2=x >= b, h3=a >= b)
    show(x >= a)
    return linarith


@theorem(theory="int")
def int_geq_comp2(a: int, b: int, x: int):
    given(h1=x >= a, h2=x >= b, h3=b >= a)
    show(x >= b)
    return linarith


@theorem(theory="int")
def int_leq_comp1(a: int, b: int, x: int):
    given(h1=x <= a, h2=x <= b, h3=a <= b)
    show(x <= a)
    return linarith


@theorem(theory="int")
def int_leq_comp2(a: int, b: int, x: int):
    given(h1=x <= a, h2=x <= b, h3=b <= a)
    show(x <= b)
    return linarith


@theorem(theory="int")
def int_comp_contr1(a: int, b: int, x: int):
    given(h1=a < b, h2=x >= b, h3=x <= a)
    show(False)
    return linarith


@theorem(theory="int")
def int_comp_contr2(a: int, b: int, x: int):
    given(h1=a < b, h2=b <= x, h3=x <= a)
    show(False)
    return linarith


@theorem(theory="int")
def int_times_0(a: int, x: int):
    given(h=x == 0)
    show(a * x == 0)
    return chain((a * x == a * 0, h), (... == 0, ring))


@theorem(theory="int")
def int_add_uminus(x: int, y: int):
    show((x + -1 * y == 0) == (x == y))
    if x + -1 * y == 0:
        assert x == y, by(linarith)
    if x == y:
        assert x + -1 * y == 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_leq_mul_neg(a: int, u: int, x: int):
    given(h1=x <= u, h2=a < 0)
    show(a * u <= a * x)
    return nlinarith


@theorem(theory="int")
def int_geq_mul_pos(a: int, l: int, x: int):
    given(h1=x >= l, h2=a > 0)
    show(a * l <= a * x)
    return nlinarith


@theorem(theory="int")
def int_leq_pair_plus(a: int, b: int, c: int, d: int):
    given(h1=a <= b, h2=c <= d)
    show(a + c <= b + d)
    return linarith


@theorem(theory="int")
def int_leq_mul_pos(a: int, u: int, x: int):
    given(h1=x <= u, h2=a > 0)
    show(a * x <= a * u)
    return nlinarith


@theorem(theory="int")
def int_geq_mul_less(a: int, l: int, x: int):
    given(h1=x >= l, h2=a < 0)
    show(a * x <= a * l)
    return nlinarith


@theorem(theory="int")
def int_link_interval(i: int, l: int, u: int, x: int):
    given(h1=implies(x >= l, implies(x <= i, False)), h2=implies(x >= i + 1, implies(x <= u, False)), h3=x >= l, h4=x <= u)
    show(False)
    if x <= i:
        assert False, by(h1)
    if ~(x <= i):
        assert x >= i + 1, by(linarith)
        assert False, by(h2)
    return auto


@theorem(theory="int")
def int_less_pair_add(a: int, b: int, c: int, d: int):
    given(h1=a < b, h2=c < d)
    show(a + c < b + d)
    return linarith


@theorem(theory="int")
def int_lesseq_pair_add(a: int, b: int, c: int, d: int):
    given(h1=a <= b, h2=c <= d)
    show(a + c <= b + d)
    return linarith


@theorem(theory="int")
def int_greater_pair_add(a: int, b: int, c: int, d: int):
    given(h1=a > b, h2=c > d)
    show(a + c > b + d)
    return linarith


@theorem(theory="int")
def int_greatereq_pair_add(a: int, b: int, c: int, d: int):
    given(h1=a >= b, h2=c >= d)
    show(a + c >= b + d)
    return linarith


@theorem(theory="int")
def int_gcd_pos(c: int, d: int, n: int, x: int):
    given(h1=c > 0, h2=0 <= c * x + d, h3=0 > c * n + d, h4=0 < c * (n + 1) + d)
    show(0 <= x - (n + 1))
    return nlinarith


@theorem(theory="int")
def int_gcd_neg(c: int, d: int, n: int, x: int):
    given(h1=c < 0, h2=0 <= c * x + d, h3=0 < c * n + d, h4=0 > c * (n + 1) + d)
    show(0 <= -1 * x + n)
    return nlinarith


@theorem(theory="int")
def int_gcd_divide(c: int, x: int, y: int):
    given(h1=c > 1, h2=0 <= x, h3=x == c * y)
    show(0 <= y)
    return nlinarith


@theorem(theory="int")
def int_gcd(c: int, d: int, m: int, n: int, x: int, y: int):
    given(h1=c > 0, h2=0 <= x + d, h3=c * y == x, h4=c * n + d < 0, h5=c * (n + 1) + d > 0)
    show(0 <= 1 * y + -(n + 1))
    return nlinarith


@theorem(theory="int")
def int_gcd_1(c: int, x: int, y: int):
    given(h1=c > 0, h2=0 <= x, h3=x == c * y)
    show(0 <= y)
    return nlinarith


@theorem(theory="int")
def int_geq_zero_mul_pos(c: int, x: int):
    given(h1=c > 0, h2=0 <= x)
    show(0 <= c * x)
    return nlinarith


@theorem(theory="int")
def int_geq_zero_mul_neg(c: int, x: int):
    given(h1=c < 0, h2=0 <= x)
    show(0 <= -1 * c * x)
    return nlinarith


@theorem(theory="int")
def int_pos_plus(x: int, y: int):
    given(h1=0 <= x, h2=0 <= y)
    show(0 <= x + y)
    return linarith


@theorem(theory="int")
def int_zero_less(x: int, y: int):
    show((x < y) == (0 <= y - x - 1))
    if x < y:
        assert 0 <= y - x - 1, by(linarith)
    if 0 <= y - x - 1:
        assert x < y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_zero_less_eq(x: int, y: int):
    show((x <= y) == (0 <= y - x))
    if x <= y:
        assert 0 <= y - x, by(linarith)
    if 0 <= y - x:
        assert x <= y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_zero_greater(x: int, y: int):
    show((x > y) == (0 <= x - y - 1))
    if x > y:
        assert 0 <= x - y - 1, by(linarith)
    if 0 <= x - y - 1:
        assert x > y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_zero_greater_eq(x: int, y: int):
    show((x >= y) == (0 <= x - y))
    if x >= y:
        assert 0 <= x - y, by(linarith)
    if 0 <= x - y:
        assert x >= y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_comp_contr(a: int, b: int, x: int):
    given(h1=0 <= x + a, h2=0 <= -1 * x + b, h3=-a > b)
    show(False)
    return linarith


@theorem(theory="int")
def int_zero_less_eq_neg(x: int):
    given(h1=x < 0, h2=0 <= x)
    show(False)
    return linarith


@theorem(theory="int")
def int_pos_neg_eq_0(x: int):
    show((x == 0) == (-1 * x == 0))
    if x == 0:
        assert -1 * x == 0, by(linarith)
    if -1 * x == 0:
        assert x == 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_eq_leq_geq(x: int, y: int):
    show((x == y) == (x <= y and x >= y))
    if x == y:
        assert x <= y, by(linarith)
        assert x >= y, by(linarith)
    if x <= y and x >= y:
        assert x == y, by(linarith)
    return auto


@theorem(theory="int")
def int_not_less(x: int, y: int):
    show(~(x < y) == (x >= y))
    if ~(x < y):
        assert x >= y, by(linarith)
    if x >= y:
        assert ~(x < y), by(linarith)
    return L.iffI


@theorem(theory="int")
def int_not_less_eq(x: int, y: int):
    show(~(x <= y) == (x > y))
    if ~(x <= y):
        assert x > y, by(linarith)
    if x > y:
        assert ~(x <= y), by(linarith)
    return L.iffI


@theorem(theory="int")
def int_not_greater(x: int, y: int):
    show(~(x > y) == (x <= y))
    if ~(x > y):
        assert x <= y, by(linarith)
    if x <= y:
        assert ~(x > y), by(linarith)
    return L.iffI


@theorem(theory="int")
def int_not_greater_eq(x: int, y: int):
    show(~(x >= y) == (x < y))
    if ~(x >= y):
        assert x < y, by(linarith)
    if x < y:
        assert ~(x >= y), by(linarith)
    return L.iffI


@theorem(theory="int")
def int_eq_geq_leq_conj(x: int, y: int):
    show((x == y) == (x >= y and x <= y))
    if x == y:
        assert x >= y, by(linarith)
        assert x <= y, by(linarith)
    if x >= y and x <= y:
        assert x == y, by(linarith)
    return auto


@theorem(theory="int")
def int_omega_leq_comp_simp(c: int, x: int):
    given(h=c > 0)
    show((0 <= c * x) == (0 <= x))
    if 0 <= c * x:
        assert 0 <= x, by(nlinarith)
    if 0 <= x:
        assert 0 <= c * x, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_simp_gt(c: int, x: int):
    given(h=c > 0)
    show((c * x > 0) == (x > 0))
    if c * x > 0:
        assert x > 0, by(nlinarith)
    if x > 0:
        assert c * x > 0, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_simp_geq(c: int, x: int):
    given(h=c > 0)
    show((c * x >= 0) == (x >= 0))
    if c * x >= 0:
        assert x >= 0, by(nlinarith)
    if x >= 0:
        assert c * x >= 0, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_simp_less(c: int, x: int):
    given(h=c > 0)
    show((c * x < 0) == (x < 0))
    if c * x < 0:
        assert x < 0, by(nlinarith)
    if x < 0:
        assert c * x < 0, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_simp_leq(c: int, x: int):
    given(h=c > 0)
    show((c * x <= 0) == (x <= 0))
    if c * x <= 0:
        assert x <= 0, by(nlinarith)
    if x <= 0:
        assert c * x <= 0, by(nlinarith)
    return L.iffI


@theorem(theory="int")
def int_pos_neq_zero(x: int):
    given(h=x > 0)
    show((x == 0) == False)
    if x == 0:
        assert False, by(linarith)
    return auto


@theorem(theory="int")
def int_neg_neq_zero(x: int):
    given(h=x < 0)
    show((x == 0) == False)
    if x == 0:
        assert False, by(linarith)
    return auto


@theorem(theory="int")
def int_less_to_leq(x: int, y: int):
    show((x < y) == (x <= y - 1))
    if x < y:
        assert x <= y - 1, by(linarith)
    if x <= y - 1:
        assert x < y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_gt_to_geq(x: int, y: int):
    show((x > y) == (x >= y + 1))
    if x > y:
        assert x >= y + 1, by(linarith)
    if x >= y + 1:
        assert x > y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_geq_shift(c: int, x: int):
    show((x + c >= 0) == (x >= -c))
    if x + c >= 0:
        assert x >= -c, by(linarith)
    if x >= -c:
        assert x + c >= 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_leq_shift(c: int, x: int):
    show((x + c <= 0) == (x <= -c))
    if x + c <= 0:
        assert x <= -c, by(linarith)
    if x <= -c:
        assert x + c <= 0, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_neg_equal(c: int, x: int):
    show(~(x == c) == (x > c or x < c))
    if ~(x > c) and ~(x < c):
        assert x == c, by(linarith)
    if x == c:
        assert ~(x > c), by(linarith)
        assert ~(x < c), by(linarith)
    return auto


@theorem(theory="int")
def int_ite_tau(P: bool, x: int, y: int):
    show(~P or x == (x if P else y))
    if P:
        assert x == (x if P else y), by(L.if_P)
    return auto


@theorem(theory="int")
def int_eq_move_left(x: int, y: int):
    show((x == y) == (x - y == 0))
    if x == y:
        assert x - y == 0, by(linarith)
    if x - y == 0:
        assert x == y, by(linarith)
    return L.iffI


@theorem(theory="int")
def int_ite01(P: bool, x: int, y: int, z: int):
    show((x == (y if P else z)) == (P and x == y or ~P and x == z))
    if x == (y if P else z):
        if P:
            p: P
            a: (y if P else z) == y = L.if_P
            e: x == y = linarith
            assert (P and x == y) or (~P and x == z), by(auto, p, e)
        if ~P:
            q: ~P
            b: (y if P else z) == z = L.if_not_P
            f: x == z = linarith
            assert (P and x == y) or (~P and x == z), by(auto, q, f)
        i: implies(P, (P and x == y) or (~P and x == z))
        j: implies(~P, (P and x == y) or (~P and x == z))
        assert (P and x == y) or (~P and x == z), by(auto, i, j)
    if (P and x == y) or (~P and x == z):
        r: (P and x == y) or (~P and x == z)
        if P:
            p2: P
            c: (y if P else z) == y = L.if_P
            g: x == y = by(auto, r, p2)
            assert x == (y if P else z), by(linarith)
        if ~P:
            q2: ~P
            d: (y if P else z) == z = L.if_not_P
            k: x == z = by(auto, r, q2)
            assert x == (y if P else z), by(linarith)
        i2: implies(P, x == (y if P else z))
        j2: implies(~P, x == (y if P else z))
        assert x == (y if P else z), by(auto, i2, j2)
    return L.iffI


@theorem(theory="int")
def int_geq_leq_true(x: int, y: int):
    show((implies(x <= y, False) and implies(x >= y + 1, False)) == False)
    if ~(x <= y):
        assert x >= y + 1, by(linarith)
    return auto


@theorem(theory="int")
def int_le_refl(m: int):
    show(m <= m)
    return linarith


@theorem(theory="int")
def int_le_trans(m: int, n: int, p: int):
    given(h1=m <= n, h2=n <= p)
    show(m <= p)
    return linarith


@theorem(theory="int")
def int_lt_trans(m: int, n: int, p: int):
    given(h1=m < n, h2=n < p)
    show(m < p)
    return linarith


@theorem(theory="int")
def int_let_trans(m: int, n: int, p: int):
    given(h1=m <= n, h2=n < p)
    show(m < p)
    return linarith


@theorem(theory="int")
def int_lte_trans(m: int, n: int, p: int):
    given(h1=m < n, h2=n <= p)
    show(m < p)
    return linarith


@theorem(theory="int")
def int_mul_neq_0(m: int, n: int):
    given(h1=~(m == 0), h2=~(n == 0))
    show(~(m * n == 0))
    c1: m < 0 or m > 0 = L.neg_pos_cases
    c2: n < 0 or n > 0 = L.neg_pos_cases
    if m * n == 0:
        if m < 0:
            a: m < 0
            if n < 0:
                b: n < 0
                p: m * n > 0 = by(nlinarith, a, b)
                assert False, by(linarith)
            if n > 0:
                c: n > 0
                q: m * n < 0 = by(nlinarith, a, c)
                assert False, by(linarith)
            assert False, by(auto)
        if m > 0:
            d: m > 0
            if n < 0:
                e: n < 0
                r: m * n < 0 = by(nlinarith, d, e)
                assert False, by(linarith)
            if n > 0:
                f: n > 0
                s: m * n > 0 = by(nlinarith, d, f)
                assert False, by(linarith)
            assert False, by(auto)
        assert False, by(auto)
    return auto
