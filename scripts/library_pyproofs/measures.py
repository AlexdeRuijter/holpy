# ruff: noqa
"""Proofs of ``measures`` theorems: measures given by their sets of finite measure, the
Lebesgue integral, and the exact layer over a sigma algebra of the user's choice."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain
a = TypeVar('a')
SET = TConst('set', TVar('a'))
register_domain('sets')(lambda _c, _e: Domain(SET))
register_domain('setseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('coeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('funs')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('rsets')(lambda _c, _e: Domain(TConst('set', RealType)))
register_domain('rseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', RealType))))
register_domain('rfuns')(lambda _c, _e: Domain(TFun(RealType, RealType)))
b = TypeVar('b')
register_domain('setsb')(lambda _c, _e: Domain(TConst('set', TVar('b'))))

@theorem(theory='measures')
def measure_empty(D: Set[Set[a]], m: "'a set ⇒ real"):
    h = given(is_measure(D, m))
    show((Set[a]() in D) & (m(Set[a]()) == 0))
    d = L.is_measure_def(h)
    d1 = L.conjD1(d)
    d2 = L.conjD1(L.conjD2(d))
    return L.conjI(d1, d2)

@theorem(theory='measures')
def measure_nonneg(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    h, hA = given(is_measure(D, m), A in D)
    show(0 <= m(A))
    d = L.is_measure_def(h)
    d3 = L.conjD1(L.conjD2(L.conjD2(d)))
    return by(d3, hA)

@theorem(theory='measures')
def measure_diff(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a]):
    h, hA, hB = given(is_measure(D, m), A in D, B in D)
    show(diff(A, B) in D)
    d = L.is_measure_def(h)
    d3 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(d))))
    k = d3(A, B)
    return by(blast, k, hA, hB)

@theorem(theory='measures')
def measure_count(D: Set[Set[a]], m: "'a set ⇒ real", S: Fn[nat, Set[a]], b: real):
    h, hS, dj, bd = given(is_measure(D, m), all(S(n) in D for n in nat), all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), all(psum(lambda n: m(S(n)), k) <= b for k in nat))
    show(({w for w in a if any(w in S(n) for n in nat)} in D) & seq_lim(psum(lambda n: m(S(n))), m({w for w in a if any(w in S(n) for n in nat)})))
    d = L.is_measure_def(h)
    d3 = L.conjD2(L.conjD2(L.conjD2(L.conjD2(d))))
    ex: any(all(psum(lambda n: m(S(n)), k) <= b for k in nat) for b in real) = by(bd, witness=b)
    k = d3(S)
    return by(blast, k, hS, dj, ex)

@theorem(theory='measures')
def measure_inter(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a]):
    h, hA, hB = given(is_measure(D, m), A in D, B in D)
    show(A & B in D)
    k: diff(A, diff(A, B)) in D = measure_diff(h, hA, measure_diff(h, hA, hB))
    for x in a:
        e1: (x in diff(A, diff(A, B))) == ((x in A) & ~(x in diff(A, B))) = L.member_diff
        e2: (x in diff(A, B)) == ((x in A) & ~(x in B)) = L.member_diff
        e3: (x in A & B) == ((x in A) & (x in B)) = L.member_inter_iff
        e: (x in diff(A, diff(A, B))) == (x in A & B) = by(auto, e1, e2, e3)
    q: diff(A, diff(A, B)) == A & B = L.member_ext(e)
    return by(q, k)

@theorem(theory='measures')
def measure_eq(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a]):
    hA, e = given(A in D, all((w in A) == (w in B) for w in a))
    show((B in D) & (m(A) == m(B)))
    q: A == B = L.member_ext(e)
    q2: A == A = L.eq_refl
    h1: B in D = by(q, hA)
    r: m(A) == m(A) = L.eq_refl
    h2: m(A) == m(B) = by(q, r)
    return L.conjI(h1, h2)

@theorem(theory='measures')
def measure_nat_two(n: nat):
    show((n == 0) | (n == 1) | (2 <= n))
    if n < 2:
        l: n < 2
        if n == 0:
            r: (n == 0) | (n == 1) | (2 <= n) = auto
        else:
            z: ~(n == 0)
            o: n == 1 = linarith(l, z)
            r: (n == 0) | (n == 1) | (2 <= n) = auto
    else:
        l: ~(n < 2)
        g: 2 <= n = linarith(l)
        r: (n == 0) | (n == 1) | (2 <= n) = auto
    return r

@theorem(theory='measures')
def measure_seq_exists(A: Set[a], B: Set[a]):
    show(any((S(0) == A) & (S(1) == B) & all(implies(2 <= n, S(n) == Set[a]()) for n in nat) for S in setseqs))

    def S(n: nat):
        return A if n == 0 else (B if n == 1 else Set[a]())

    s0: S(0) == A = L.if_P1
    n1: ~(nat(1) == 0) = linarith
    s10: S(1) == (B if nat(1) == 1 else Set[a]()) = L.if_not_P1(n1)
    s11: (B if nat(1) == 1 else Set[a]()) == B = L.if_P1
    s1: S(1) == B = by(s10, s11)
    for n in nat:
        if 2 <= n:
            g: 2 <= n
            if n == 0:
                z0: n == 0
                b0: False = linarith(g, z0)
            g0: ~(n == 0) = auto
            if n == 1:
                z1: n == 1
                b1: False = linarith(g, z1)
            g1: ~(n == 1) = auto
            t0: S(n) == (B if n == 1 else Set[a]()) = L.if_not_P1(g0)
            t1: (B if n == 1 else Set[a]()) == Set[a]() = L.if_not_P1(g1)
            sn: S(n) == Set[a]() = by(t0, t1)
    r = L.conjI(L.conjI(s0, s1), sn)
    return by(r, witness=lambda n: S(n))

@theorem(theory='measures')
def measure_two_seq(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a], S: Fn[nat, Set[a]], n: nat):
    h, hA, hB, s0, s1, s2 = given(is_measure(D, m), A in D, B in D, S(0) == A, S(1) == B, all(implies(2 <= n, S(n) == Set[a]()) for n in nat))
    show((S(n) in D) & (0 <= m(S(n))) & implies(2 <= n, m(S(n)) == 0))
    e0 = L.conjD1(measure_empty(h))
    e1 = L.conjD2(measure_empty(h))
    c: (n == 0) | (n == 1) | (2 <= n) = measure_nat_two
    if n == 0:
        z0: n == 0
        i0: S(n) in D = by(z0, s0, hA)
    elif n == 1:
        z1: n == 1
        i0: S(n) in D = by(z1, s1, hB)
    else:
        g: 2 <= n = auto
        sn: S(n) == Set[a]() = by(s2, g)
        i0: S(n) in D = by(sn, e0)
    i1: 0 <= m(S(n)) = measure_nonneg(h, i0)
    if 2 <= n:
        g: 2 <= n
        sn: S(n) == Set[a]() = by(s2, g)
        i2: m(S(n)) == 0 = by(sn, e1)
    return L.conjI(L.conjI(i0, i1), i2)

@theorem(theory='measures')
def measure_two_seq_apart(A: Set[a], B: Set[a], S: Fn[nat, Set[a]], i: nat, j: nat, w: a):
    s0, s1, s2, dj, hi, hj = given(S(0) == A, S(1) == B, all(implies(2 <= n, S(n) == Set[a]()) for n in nat), all(~((w in A) & (w in B)) for w in a), w in S(i), w in S(j))
    show(i == j)
    em: ~(w in Set[a]()) = L.member_empty
    ci: (i == 0) | (i == 1) | (2 <= i) = measure_nat_two
    cj: (j == 0) | (j == 1) | (2 <= j) = measure_nat_two
    if 2 <= i:
        g: 2 <= i
        sn: S(i) == Set[a]() = by(s2, g)
        x: w in Set[a]() = by(sn, hi)
        ni: False = by(auto, x, em)
    if 2 <= j:
        g: 2 <= j
        sn: S(j) == Set[a]() = by(s2, g)
        x: w in Set[a]() = by(sn, hj)
        nj: False = by(auto, x, em)
    d: ~((w in A) & (w in B)) = dj
    if i == 0:
        p: i == 0
        x0: w in S(0) = by(p, hi)
        i0: w in A = by(s0, x0)
    if i == 1:
        p: i == 1
        x0: w in S(1) = by(p, hi)
        i1: w in B = by(s1, x0)
    if j == 0:
        p: j == 0
        x0: w in S(0) = by(p, hj)
        j0: w in A = by(s0, x0)
    if j == 1:
        p: j == 1
        x0: w in S(1) = by(p, hj)
        j1: w in B = by(s1, x0)
    r: ((i == 0) & (j == 0)) | ((i == 1) & (j == 1)) = by(auto, ci, cj, ni, nj, d, i0, i1, j0, j1)
    if (i == 0) & (j == 0):
        q: (i == 0) & (j == 0)
        f: i == j = linarith(L.conjD1(q), L.conjD2(q))
    elif (i == 1) & (j == 1):
        q: (i == 1) & (j == 1)
        f: i == j = linarith(L.conjD1(q), L.conjD2(q))
    return f

@theorem(theory='measures')
def measure_two(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a], C: Set[a]):
    h, hA, hB, dj, c = given(is_measure(D, m), A in D, B in D, all(~((w in A) & (w in B)) for w in a), all((w in C) == ((w in A) | (w in B)) for w in a))
    show((C in D) & (m(C) == m(A) + m(B)))
    S, hS = choose(measure_seq_exists(A, B))
    s0 = L.conjD1(L.conjD1(hS))
    s1 = L.conjD2(L.conjD1(hS))
    s2 = L.conjD2(hS)
    for n in nat:
        q: (S(n) in D) & (0 <= m(S(n))) & implies(2 <= n, m(S(n)) == 0) = measure_two_seq(h, hA, hB, s0, s1, s2)
        q0: S(n) in D = L.conjD1(L.conjD1(q))
        q1: 0 <= m(S(n)) = L.conjD2(L.conjD1(q))
        q2: implies(2 <= n, m(S(n)) == 0) = L.conjD2(q)
        q3: psum(lambda n: m(S(n)), Suc(n)) == psum(lambda n: m(S(n)), n) + m(S(n)) = L.psum_def_2
        q4: psum(lambda n: m(S(n)), n) <= psum(lambda n: m(S(n)), Suc(n)) = linarith(q1, q3)
    m0: m(S(0)) == m(A) == m(A) = by(s0, L.eq_refl)
    m1: m(S(1)) == m(B) == m(B) = by(s1, L.eq_refl)
    for n in nat:
        if 2 <= n:
            g: 2 <= n
            t0: psum(lambda n: m(S(n)), n) == m(S(0)) + m(S(1)) = L.psum_two(q2, g)
            t: psum(lambda n: m(S(n)), n) == m(A) + m(B) = linarith(t0, m0, m1)
    for n in nat:
        g: 2 <= n + 2 = linarith
        t1: psum(lambda n: m(S(n)), n + 2) == m(A) + m(B) = by(t, g)
        t2: psum(lambda n: m(S(n)), n) <= psum(lambda n: m(S(n)), n + 2) = L.increasing_steps(q4)
        bd: psum(lambda n: m(S(n)), n) <= m(A) + m(B) = linarith(t1, t2)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in S(i)) & (w in S(j)):
                    x: (w in S(i)) & (w in S(j))
                    ap: i == j = measure_two_seq_apart(s0, s1, s2, dj, L.conjD1(x), L.conjD2(x))
    r = measure_count(h, q0, ap, bd)
    l1: seq_lim(psum(lambda n: m(S(n))), m(A) + m(B)) = L.seq_lim_eventually(t)
    v: m({w for w in a if any(w in S(n) for n in nat)}) == m(A) + m(B) = L.seq_lim_unique(L.conjD2(r), l1)
    for w in a:
        em: ~(w in Set[a]()) = L.member_empty
    for w in a:
        c1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
        if any(w in S(n) for n in nat):
            ex: any(w in S(n) for n in nat)
            n, hn = choose(ex)
            cn: (n == 0) | (n == 1) | (2 <= n) = measure_nat_two
            if n == 0:
                p: n == 0
                x0: w in S(0) = by(p, hn)
                y0: w in A = by(s0, x0)
                y: (w in A) | (w in B) = auto
            elif n == 1:
                p: n == 1
                x0: w in S(1) = by(p, hn)
                y0: w in B = by(s1, x0)
                y: (w in A) | (w in B) = auto
            else:
                p: 2 <= n = auto
                sn: S(n) == Set[a]() = by(s2, p)
                x0: w in Set[a]() = by(sn, hn)
                y: (w in A) | (w in B) = by(auto, x0, em(w))
        if w in A:
            y0: w in A
            y1: w in S(0) = by(s0, y0)
            za: any(w in S(n) for n in nat) = by(y1, witness=0)
        if w in B:
            y0: w in B
            y1: w in S(1) = by(s1, y0)
            zb: any(w in S(n) for n in nat) = by(y1, witness=1)
        c2: (w in C) == ((w in A) | (w in B)) = c
        e: (w in {w for w in a if any(w in S(n) for n in nat)}) == (w in C) = by(auto, c1, c2, y, za, zb)
    f = measure_eq(L.conjD1(r), e, m=m)
    f2: m(C) == m(A) + m(B) = linarith(L.conjD2(f), v)
    return L.conjI(L.conjD1(f), f2)

@theorem(theory='measures')
def measure_union(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a], C: Set[a]):
    h, hA, hB, c = given(is_measure(D, m), A in D, B in D, all((w in C) == ((w in A) | (w in B)) for w in a))
    show((C in D) & (m(C) == m(A) + m(diff(B, A))))
    k: diff(B, A) in D = measure_diff(h, hB, hA)
    for w in a:
        e1: (w in diff(B, A)) == ((w in B) & ~(w in A)) = L.member_diff
        c1: (w in C) == ((w in A) | (w in B)) = c
        dj: ~((w in A) & (w in diff(B, A))) = by(auto, e1)
        c2: (w in C) == ((w in A) | (w in diff(B, A))) = by(auto, e1, c1)
    return measure_two(h, hA, k, dj, c2)

@theorem(theory='measures')
def measure_mono(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], B: Set[a]):
    h, hA, hB, s = given(is_measure(D, m), A in D, B in D, all(implies(w in A, w in B) for w in a))
    show(m(A) <= m(B))
    for w in a:
        s1: implies(w in A, w in B) = by(blast, s)
        c: (w in B) == ((w in A) | (w in B)) = by(auto, s1)
    r = measure_union(h, hA, hB, c)
    p: 0 <= m(diff(B, A)) = measure_nonneg(h, measure_diff(h, hB, hA))
    return linarith(L.conjD2(r), p)

@theorem(theory='measures')
def measure_ex_below_step(Q: Fn[nat, bool], n: nat):
    show(any((k < Suc(n)) & Q(k) for k in nat) == (any((k < n) & Q(k) for k in nat) | Q(n)))
    if any((k < Suc(n)) & Q(k) for k in nat):
        k, hk = choose(any((k < Suc(n)) & Q(k) for k in nat))
        k1 = L.conjD1(hk)
        k2 = L.conjD2(hk)
        if k < n:
            y: k < n
            b: any((k < n) & Q(k) for k in nat) = by(L.conjI(y, k2), witness=k)
            one: any((k < n) & Q(k) for k in nat) | Q(n) = auto
        else:
            y: ~(k < n)
            b1: k == n = linarith(y, k1)
            b2: Q(n) = by(b1, k2)
            one: any((k < n) & Q(k) for k in nat) | Q(n) = auto
    if any((k < n) & Q(k) for k in nat) | Q(n):
        y: any((k < n) & Q(k) for k in nat) | Q(n)
        if Q(n):
            z: Q(n)
            z1: n < Suc(n) = linarith
            two: any((k < Suc(n)) & Q(k) for k in nat) = by(L.conjI(z1, z), witness=n)
        else:
            z: ~Q(n)
            z0: any((k < n) & Q(k) for k in nat) = by(auto, y, z)
            k, hk = choose(z0)
            z1: k < Suc(n) = linarith(L.conjD1(hk))
            two: any((k < Suc(n)) & Q(k) for k in nat) = by(L.conjI(z1, L.conjD2(hk)), witness=k)
    return by(auto, one, two)

@theorem(theory='measures')
def measure_before(D: Set[Set[a]], m: "'a set ⇒ real", S: Fn[nat, Set[a]], n: nat):
    h, hS = given(is_measure(D, m), all(S(n) in D for n in nat))
    show(({w for w in a if any((k < n) & (w in S(k)) for k in nat)} in D) & (psum(lambda n: m(diff(S(n), {w for w in a if any((k < n) & (w in S(k)) for k in nat)})), n) == m({w for w in a if any((k < n) & (w in S(k)) for k in nat)})))
    match n:
        case 0:
            for w in a:
                e1: (w in {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == any((k < 0) & (w in S(k)) for k in nat) = L.member_collect
                if any((k < 0) & (w in S(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (w in S(k)) for k in nat))
                    b: False = linarith(L.conjD1(hk))
                e2: ~(w in Set[a]()) = L.member_empty
                e: (w in Set[a]()) == (w in {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) = by(auto, e1, e2, b)
            r = measure_eq(L.conjD1(measure_empty(h)), e, m=m)
            p: psum(lambda n: m(diff(S(n), {w for w in a if any((k < n) & (w in S(k)) for k in nat)})), 0) == 0 = L.psum_def_1
            q: psum(lambda n: m(diff(S(n), {w for w in a if any((k < n) & (w in S(k)) for k in nat)})), 0) == m({w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) = linarith(p, L.conjD2(r), L.conjD2(measure_empty(h)))
            return L.conjI(L.conjD1(r), q)
        case Suc(j):
            ih = measure_before(D, m, S, j)
            i1 = L.conjD1(ih)
            i2 = L.conjD2(ih)
            sj: S(j) in D = hS
            for w in a:
                e1: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == any((k < Suc(j)) & (w in S(k)) for k in nat) = L.member_collect
                e2: (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
                e3: any((k < Suc(j)) & (w in S(k)) for k in nat) == (any((k < j) & (w in S(k)) for k in nat) | (w in S(j))) = measure_ex_below_step(Q=lambda k: w in S(k))
                e: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) | (w in S(j))) = by(auto, e1, e2, e3)
            r = measure_union(h, i1, sj, e)
            p: psum(lambda n: m(diff(S(n), {w for w in a if any((k < n) & (w in S(k)) for k in nat)})), Suc(j)) == psum(lambda n: m(diff(S(n), {w for w in a if any((k < n) & (w in S(k)) for k in nat)})), j) + m(diff(S(j), {w for w in a if any((k < j) & (w in S(k)) for k in nat)})) = L.psum_def_2
            q: psum(lambda n: m(diff(S(n), {w for w in a if any((k < n) & (w in S(k)) for k in nat)})), Suc(j)) == m({w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) = linarith(p, i2, L.conjD2(r))
            sk: Suc(j) == j + 1 = linarith
            f = L.conjI(L.conjD1(r), q)
            return by(sk, f)

@theorem(theory='measures')
def measure_new_apart(S: Fn[nat, Set[a]], i: nat, j: nat, w: a):
    hi, hj = given(w in diff(S(i), {w for w in a if any((k < i) & (w in S(k)) for k in nat)}), w in diff(S(j), {w for w in a if any((k < j) & (w in S(k)) for k in nat)}))
    show(~(i < j))
    a1: (w in diff(S(i), {w for w in a if any((k < i) & (w in S(k)) for k in nat)})) == ((w in S(i)) & ~(w in {w for w in a if any((k < i) & (w in S(k)) for k in nat)})) = L.member_diff
    a2: (w in diff(S(j), {w for w in a if any((k < j) & (w in S(k)) for k in nat)})) == ((w in S(j)) & ~(w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)})) = L.member_diff
    a3: (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
    b: w in S(i) = by(auto, a1, hi)
    if i < j:
        l: i < j
        e: any((k < j) & (w in S(k)) for k in nat) = by(L.conjI(l, b), witness=i)
        f: False = by(auto, a2, a3, hj, e)
    return auto

@theorem(theory='measures')
def measure_bounded_union(D: Set[Set[a]], m: "'a set ⇒ real", S: Fn[nat, Set[a]], E: Set[a]):
    h, hS, hE, sub = given(is_measure(D, m), all(S(n) in D for n in nat), E in D, all(implies(w in S(n), w in E) for n in nat for w in a))
    show({w for w in a if any(w in S(n) for n in nat)} in D)

    def U(n: nat):
        return {w for w in a if any((k < n) & (w in S(k)) for k in nat)}

    for n in nat:
        u = measure_before(h, hS, n=n)
        u1: U(n) in D = L.conjD1(u)
        s1: S(n) in D = hS
        t1: diff(S(n), U(n)) in D = measure_diff(h, s1, u1)
        for w in a:
            c1: (w in U(n)) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
            if any((k < n) & (w in S(k)) for k in nat):
                k, hk = choose(any((k < n) & (w in S(k)) for k in nat))
                x0 = L.conjD2(hk)
                x: w in E = by(blast, sub, x0)
            c2: implies(w in U(n), w in E) = by(auto, c1, x)
        u2: m(U(n)) <= m(E) = measure_mono(h, u1, hE, c2)
        bd: psum(lambda n: m(diff(S(n), U(n))), n) <= m(E) = linarith(u2, L.conjD2(u))
    for i in nat:
        for j in nat:
            for w in a:
                if (w in diff(S(i), U(i))) & (w in diff(S(j), U(j))):
                    x: (w in diff(S(i), U(i))) & (w in diff(S(j), U(j)))
                    x1 = L.conjD1(x)
                    x2 = L.conjD2(x)
                    y1: ~(i < j) = measure_new_apart(x1, x2)
                    y2: ~(j < i) = measure_new_apart(x2, x1)
                    ap: i == j = linarith(y1, y2)
    r = measure_count(h, t1, ap, bd, S=lambda n: diff(S(n), U(n)))
    r1: {w for w in a if any(w in diff(S(n), U(n)) for n in nat)} in D = L.conjD1(r)
    for w in a:
        c1: (w in {w for w in a if any(w in diff(S(n), U(n)) for n in nat)}) == any(w in diff(S(n), U(n)) for n in nat) = L.member_collect
        c2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
        if any(w in diff(S(n), U(n)) for n in nat):
            n, hn = choose(any(w in diff(S(n), U(n)) for n in nat))
            d1: (w in diff(S(n), U(n))) == ((w in S(n)) & ~(w in U(n))) = L.member_diff
            d2: w in S(n) = by(auto, d1, hn)
            p1: any(w in S(n) for n in nat) = by(d2, witness=n)
        if any(w in S(n) for n in nat):
            n0, h0 = choose(any(w in S(n) for n in nat))
            fi: any((w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat) for k in nat) = L.first_index(h0, Q=lambda k: w in S(k))
            n, hn = choose(fi)
            d1: (w in diff(S(n), U(n))) == ((w in S(n)) & ~(w in U(n))) = L.member_diff
            d3: (w in U(n)) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
            d2: w in diff(S(n), U(n)) = by(auto, d1, d3, hn)
            p2: any(w in diff(S(n), U(n)) for n in nat) = by(d2, witness=n)
        e: (w in {w for w in a if any(w in diff(S(n), U(n)) for n in nat)}) == (w in {w for w in a if any(w in S(n) for n in nat)}) = by(auto, c1, c2, p1, p2)
    return L.conjD1(measure_eq(r1, e, m=m))

@theorem(theory='measures')
def measure_cut_in(D: Set[Set[a]], E: Set[a], A: Set[a]):
    show((A in cut_sets(D, E)) == (A & E in D))
    e: (A in {A for A in sets if A & E in D}) == (A & E in D) = L.member_collect
    return by(L.cut_sets_def, e)

@theorem(theory='measures')
def measure_cut_sigma(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[a]):
    h, hE = given(is_measure(D, m), E in D)
    show(sigma_algebra(cut_sets(D, E)))
    for w in a:
        a1: (w in {w for w in a if True} & E) == ((w in {w for w in a if True}) & (w in E)) = L.member_inter_iff
        a2: (w in {w for w in a if True}) == True = L.member_collect
        a3: (w in E) == (w in {w for w in a if True} & E) = by(auto, a1, a2)
    a4 = L.conjD1(measure_eq(hE, a3, m=m))
    u: {w for w in a if True} in cut_sets(D, E) = by(auto, measure_cut_in(D=D, E=E, A={w for w in a if True}), a4)
    for A in sets:
        if A in cut_sets(D, E):
            x: A in cut_sets(D, E)
            x1: A & E in D = by(auto, measure_cut_in(D=D, E=E, A=A), x)
            x2: diff(E, A & E) in D = measure_diff(h, hE, x1)
            for w in a:
                b1: (w in {w for w in a if ~(w in A)} & E) == ((w in {w for w in a if ~(w in A)}) & (w in E)) = L.member_inter_iff
                b2: (w in {w for w in a if ~(w in A)}) == (~(w in A)) = L.member_collect
                b3: (w in diff(E, A & E)) == ((w in E) & ~(w in A & E)) = L.member_diff
                b4: (w in A & E) == ((w in A) & (w in E)) = L.member_inter_iff
                b5: (w in diff(E, A & E)) == (w in {w for w in a if ~(w in A)} & E) = by(auto, b1, b2, b3, b4)
            x3 = L.conjD1(measure_eq(x2, b5, m=m))
            c: {w for w in a if ~(w in A)} in cut_sets(D, E) = by(auto, measure_cut_in(D=D, E=E, A={w for w in a if ~(w in A)}), x3)
    for S in setseqs:
        if all(S(n) in cut_sets(D, E) for n in nat):
            y: all(S(n) in cut_sets(D, E) for n in nat)
            for n in nat:
                y0: S(n) in cut_sets(D, E) = y
                y1: S(n) & E in D = by(auto, measure_cut_in(D=D, E=E, A=S(n)), y0)
                for w in a:
                    y2: (w in S(n) & E) == ((w in S(n)) & (w in E)) = L.member_inter_iff
                    y3: implies(w in S(n) & E, w in E) = by(auto, y2)
            z: {w for w in a if any(w in S(n) & E for n in nat)} in D = measure_bounded_union(h, y1, hE, y3, S=lambda n: S(n) & E)
            for w in a:
                z1: (w in {w for w in a if any(w in S(n) & E for n in nat)}) == any(w in S(n) & E for n in nat) = L.member_collect
                z2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                z3: (w in {w for w in a if any(w in S(n) for n in nat)} & E) == ((w in {w for w in a if any(w in S(n) for n in nat)}) & (w in E)) = L.member_inter_iff
                for n in nat:
                    z4: (w in S(n) & E) == ((w in S(n)) & (w in E)) = L.member_inter_iff
                z5: any(w in S(n) & E for n in nat) == (any(w in S(n) for n in nat) & (w in E)) = by(blast, z4)
                z6: (w in {w for w in a if any(w in S(n) & E for n in nat)}) == (w in {w for w in a if any(w in S(n) for n in nat)} & E) = by(auto, z1, z2, z3, z5)
            z7 = L.conjD1(measure_eq(z, z6, m=m))
            d: {w for w in a if any(w in S(n) for n in nat)} in cut_sets(D, E) = by(auto, measure_cut_in(D=D, E=E, A={w for w in a if any(w in S(n) for n in nat)}), z7)
    return L.sigma_algebraI(u, c, d)

@theorem(theory='measures')
def measure_count_in(D: Set[Set[a]], m: "'a set ⇒ real", S: Fn[nat, Set[a]], E: Set[a]):
    h, hS, dj, hE, sub = given(is_measure(D, m), all(S(n) in D for n in nat), all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), E in D, all(implies(w in S(n), w in E) for n in nat for w in a))
    show(seq_lim(psum(lambda n: m(S(n))), m({w for w in a if any(w in S(n) for n in nat)})))

    def U(n: nat):
        return {w for w in a if any((k < n) & (w in S(k)) for k in nat)}

    for n in nat:
        u = measure_before(h, hS, n=n)
        u1: U(n) in D = L.conjD1(u)
        s1: S(n) in D = hS
        for w in a:
            c1: (w in U(n)) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
            if any((k < n) & (w in S(k)) for k in nat):
                k, hk = choose(any((k < n) & (w in S(k)) for k in nat))
                x0 = L.conjD2(hk)
                x: w in E = by(blast, sub, x0)
                if w in S(n):
                    y: w in S(n)
                    y1: k == n = by(blast, dj, x0, y)
                    y2: False = linarith(L.conjD1(hk), y1)
                y3: ~(w in S(n)) = auto
            c2: implies(w in U(n), w in E) = by(auto, c1, x)
            c3: (w in diff(S(n), U(n))) == ((w in S(n)) & ~(w in U(n))) = L.member_diff
            c4: (w in diff(S(n), U(n))) == (w in S(n)) = by(auto, c1, c3, y3)
        u2: m(U(n)) <= m(E) = measure_mono(h, u1, hE, c2)
        t0: diff(S(n), U(n)) in D = measure_diff(h, s1, u1)
        t1: m(diff(S(n), U(n))) == m(S(n)) = L.conjD2(measure_eq(t0, c4, m=m))
    for n in nat:
        for i in nat:
            v0: implies(i < n, m(S(i)) == m(diff(S(i), U(i)))) = by(auto, t1(i))
        v: psum(lambda n: m(S(n)), n) == psum(lambda n: m(diff(S(n), U(n))), n) = L.psum_cong(v0)
        u = measure_before(h, hS, n=n)
        bd: psum(lambda n: m(S(n)), n) <= m(E) = linarith(v, L.conjD2(u), u2(n))
    r = measure_count(h, hS, dj, bd)
    return L.conjD2(r)

@theorem(theory='measures')
def measure_apart_of_empty(S: Fn[nat, Set[a]], i: nat, j: nat, w: a):
    d, x, y = given(all(all(implies(~(m == n), S(m) & S(n) == Set[a]()) for n in nat) for m in nat), w in S(i), w in S(j))
    show(i == j)
    if ~(i == j):
        ne: ~(i == j)
        d1: S(i) & S(j) == Set[a]() = by(d, ne)
        d2: (w in S(i) & S(j)) == ((w in S(i)) & (w in S(j))) = L.member_inter_iff
        d3: w in S(i) & S(j) = by(auto, d2, x, y)
        d4: w in Set[a]() = by(d1, d3)
        d5: ~(w in Set[a]()) = L.member_empty
        bad: False = auto
    return by(auto, bad)

@theorem(theory='measures')
def measure_quot_form(x: real, y: real):
    show(x / y == 1 / y * x)
    a1: x / y == x * real_inverse(y) = L.real_divide_def
    b: 1 / y == 1 * real_inverse(y) = L.real_divide_def
    d: 1 / y * x == 1 * real_inverse(y) * x == x * real_inverse(y) = by(b, ring)
    return linarith(a1, d)

@theorem(theory='measures')
def measure_cut_space(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[a]):
    h, hE, pos = given(is_measure(D, m), E in D, 0 < m(E))
    show(prob_space(cut_sets(D, E), cut_prob(m, E)))
    s = L.sigma_algebra_def(measure_cut_sigma(h, hE))
    s1 = L.conjD1(s)
    s2 = L.conjD1(L.conjD2(s))
    s3 = L.conjD2(L.conjD2(s))
    nz: ~(m(E) == 0) = linarith(pos)
    k: 0 < 1 / m(E) = L.real_lt_div(pos)
    k0: 0 <= 1 / m(E) = linarith(k)
    for A in sets:
        f: cut_prob(m, E, A) == m(A & E) / m(E) == 1 / m(E) * m(A & E) = by(L.cut_prob_def, measure_quot_form)
        if A in cut_sets(D, E):
            x: A in cut_sets(D, E)
            x1: A & E in D = by(auto, measure_cut_in(D=D, E=E, A=A), x)
            x2: 0 <= m(A & E) = measure_nonneg(h, x1)
            x3: 0 <= 1 / m(E) * m(A & E) = L.real_le_mul(k0, x2)
            x4: 0 <= cut_prob(m, E, A) = linarith(x3, f)
    for w in a:
        t1: (w in Set[a].univ & E) == ((w in Set[a].univ) & (w in E)) = L.member_inter_iff
        t2: w in Set[a].univ = L.member_univ
        t3: (w in Set[a].univ & E) == (w in E) = by(auto, t1, t2)
    t: Set[a].univ & E == E = L.member_ext(t3)
    u: cut_prob(m, E, Set[a].univ) == m(Set[a].univ & E) / m(E) == m(E) / m(E) == 1 = by(L.cut_prob_def, t, L.real_div_refl)
    for S in setseqs:
        if all(S(n) in cut_sets(D, E) for n in nat):
            y: all(S(n) in cut_sets(D, E) for n in nat)
            if all(all(implies(~(i == j), S(i) & S(j) == Set[a]()) for j in nat) for i in nat):
                d: all(all(implies(~(i == j), S(i) & S(j) == Set[a]()) for j in nat) for i in nat)
                for n in nat:
                    y0: S(n) in cut_sets(D, E) = y
                    y1: S(n) & E in D = by(auto, measure_cut_in(D=D, E=E, A=S(n)), y0)
                    for w in a:
                        y2: (w in S(n) & E) == ((w in S(n)) & (w in E)) = L.member_inter_iff
                        y3: implies(w in S(n) & E, w in E) = by(auto, y2)
                        y4: implies(w in S(n) & E, w in S(n)) = by(auto, y2)
                for i in nat:
                    for j in nat:
                        for w in a:
                            if (w in S(i) & E) & (w in S(j) & E):
                                g: (w in S(i) & E) & (w in S(j) & E)
                                g3 = L.conjD1(g)
                                g4 = L.conjD2(g)
                                g1: w in S(i) = by(y4, g3)
                                g2: w in S(j) = by(y4, g4)
                                ap: i == j = measure_apart_of_empty(d, g1, g2)
                l: seq_lim(psum(lambda n: m(S(n) & E)), m({w for w in a if any(w in S(n) & E for n in nat)})) = measure_count_in(h, y1, ap, hE, y3, S=lambda n: S(n) & E)
                for w in a:
                    z1: (w in {w for w in a if any(w in S(n) & E for n in nat)}) == any(w in S(n) & E for n in nat) = L.member_collect
                    z2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                    z3: (w in {w for w in a if any(w in S(n) for n in nat)} & E) == ((w in {w for w in a if any(w in S(n) for n in nat)}) & (w in E)) = L.member_inter_iff
                    for n in nat:
                        z4: (w in S(n) & E) == ((w in S(n)) & (w in E)) = L.member_inter_iff
                    z5: any(w in S(n) & E for n in nat) == (any(w in S(n) for n in nat) & (w in E)) = by(blast, z4)
                    z6: (w in {w for w in a if any(w in S(n) & E for n in nat)}) == (w in {w for w in a if any(w in S(n) for n in nat)} & E) = by(auto, z1, z2, z3, z5)
                z7: {w for w in a if any(w in S(n) & E for n in nat)} == {w for w in a if any(w in S(n) for n in nat)} & E = L.member_ext(z6)
                l2: seq_lim(psum(lambda n: m(S(n) & E)), m({w for w in a if any(w in S(n) for n in nat)} & E)) = by(z7, l)
                l3: seq_lim(lambda n: 1 / m(E) * psum(lambda n: m(S(n) & E), n), 1 / m(E) * m({w for w in a if any(w in S(n) for n in nat)} & E)) = L.seq_lim_scale(l2)
                for n in nat:
                    q1: psum(lambda i: 1 / m(E) * m(S(i) & E), n) == 1 / m(E) * psum(lambda i: m(S(i) & E), n) = L.psum_scale
                    for i in nat:
                        q2: implies(i < n, cut_prob(m, E, S(i)) == 1 / m(E) * m(S(i) & E)) = by(auto, f(S(i)))
                    q3: psum(lambda i: cut_prob(m, E, S(i)), n) == psum(lambda i: 1 / m(E) * m(S(i) & E), n) = L.psum_cong(q2)
                    q: 1 / m(E) * psum(lambda n: m(S(n) & E), n) == psum(lambda i: cut_prob(m, E, S(i)), n) = linarith(q1, q3)
                l4: seq_lim(psum(lambda n: cut_prob(m, E, S(n))), 1 / m(E) * m({w for w in a if any(w in S(n) for n in nat)} & E)) = L.seq_lim_same(l3, q)
                q4: 1 / m(E) * m({w for w in a if any(w in S(n) for n in nat)} & E) == cut_prob(m, E, {w for w in a if any(w in S(n) for n in nat)}) = linarith(f({w for w in a if any(w in S(n) for n in nat)}))
                l5: seq_lim(psum(lambda n: cut_prob(m, E, S(n))), cut_prob(m, E, {w for w in a if any(w in S(n) for n in nat)})) = L.seq_lim_value(l4, q4)
            l6: implies(all(all(implies(~(i == j), S(i) & S(j) == Set[a]()) for j in nat) for i in nat), seq_lim(psum(lambda n: cut_prob(m, E, S(n))), cut_prob(m, E, {w for w in a if any(w in S(n) for n in nat)}))) = auto
    r = L.conjI(s1, L.conjI(s2, L.conjI(s3, L.conjI(x4, L.conjI(u, l6)))))
    return by(L.prob_space_def, r)

@theorem(theory='measures')
def is_measure_prob_space(M: Set[Set[a]], P: "'a set ⇒ real"):
    h = given(prob_space(M, P))
    show(is_measure(M, P) & (Set[a].univ in M) & (P(Set[a].univ) == 1))
    sg = L.prob_space_sigma(h)
    d = L.prob_space_def(h)
    u1 = L.conjD1(d)
    u3 = L.conjD1(L.conjD2(L.conjD2(d)))
    u2 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(d)))))
    for w in a:
        e1: ~(w in Set[a]()) = L.member_empty
        e2: (w in {w for w in a if False}) == False = L.member_collect
        e3: (w in {w for w in a if False}) == (w in Set[a]()) = by(auto, e1, e2)
    e4: {w for w in a if False} in M = L.event_const(sg)
    e: Set[a]() in M = L.event_eq(e4, e3)
    z: P(Set[a]()) == 0 = L.prob_none(h, e1)
    for A in sets:
        if A in M:
            x: A in M
            n: 0 <= P(A) = L.prob_nonneg(h, x)
    for A in sets:
        for B in sets:
            if A in M:
                x: A in M
                if B in M:
                    y: B in M
                    y1: {w for w in a if ~(w in B)} in M = L.event_not(sg, L.event_member(y))
                    y2: {w for w in a if (w in A) and ~(w in B)} in M = L.event_and(sg, L.event_member(x), y1)
                    for w in a:
                        y3: (w in {w for w in a if (w in A) and ~(w in B)}) == ((w in A) and ~(w in B)) = L.member_collect
                        y4: (w in diff(A, B)) == ((w in A) & ~(w in B)) = L.member_diff
                        y5: (w in {w for w in a if (w in A) and ~(w in B)}) == (w in diff(A, B)) = by(auto, y3, y4)
                    y6: diff(A, B) in M = L.event_eq(y2, y5)
                y7: implies(B in M, diff(A, B) in M) = auto
    for S in setseqs:
        if all(S(n) in M for n in nat):
            s1: all(S(n) in M for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a):
                s2: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a)
                s3: {w for w in a if any(w in S(n) for n in nat)} in M = by(u3, s1)
                for w in a:
                    c1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                for i in nat:
                    for j in nat:
                        for w in a:
                            if w in S(i):
                                x1: w in S(i)
                                if w in S(j):
                                    x2: w in S(j)
                                    x5 = L.conjI(x1, x2)
                                    x3: i == j = by(s2, x5)
                                x4: implies(w in S(j), i == j) = auto
                s4: seq_lim(psum(lambda n: P(S(n))), P({w for w in a if any(w in S(n) for n in nat)})) = L.prob_countable(h, s1, x4, c1)
                s5 = L.conjI(s3, s4)
                s6: implies(any(all(psum(lambda n: P(S(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in S(n) for n in nat)} in M) & seq_lim(psum(lambda n: P(S(n))), P({w for w in a if any(w in S(n) for n in nat)}))) = auto
            s7: implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: P(S(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in S(n) for n in nat)} in M) & seq_lim(psum(lambda n: P(S(n))), P({w for w in a if any(w in S(n) for n in nat)})))) = auto
    r = L.conjI(e, L.conjI(z, L.conjI(n, L.conjI(y7, s7))))
    r1: is_measure(M, P) = by(L.is_measure_def, r)
    return L.conjI(L.conjI(r1, u1), u2)

@theorem(theory='measures')
def prob_space_of_is_measure(M: Set[Set[a]], P: "'a set ⇒ real"):
    h, u, o = given(is_measure(M, P), Set[a].univ in M, P(Set[a].univ) == 1)
    show(prob_space(M, P))
    ps: 0 < P(Set[a].univ) = linarith(o)
    k = measure_cut_space(h, u, ps)
    for A in sets:
        for w in a:
            t1: (w in A & Set[a].univ) == ((w in A) & (w in Set[a].univ)) = L.member_inter_iff
            t2: w in Set[a].univ = L.member_univ
            t3: (w in A & Set[a].univ) == (w in A) = by(auto, t1, t2)
        t: A & Set[a].univ == A = L.member_ext(t3)
        c: (A in cut_sets(M, Set[a].univ)) == (A & Set[a].univ in M) = measure_cut_in
        c2: (A in cut_sets(M, Set[a].univ)) == (A in M) = by(t, c)
        o0: ~(real(1) == 0) = linarith
        o1: P(A) / 1 * 1 == P(A) = L.real_div_rmul(o0)
        o2: P(A) / 1 == P(A) / 1 * 1 == P(A) = by(ring, o1)
        f: cut_prob(P, Set[a].univ, A) == P(A & Set[a].univ) / P(Set[a].univ) == P(A) / 1 == P(A) = by(L.cut_prob_def, (t, o), o2)
    e1: cut_sets(M, Set[a].univ) == M = L.member_ext(c2)
    e2: cut_prob(P, Set[a].univ) == P = L.extension(f)
    return by(e1, e2, k)

@theorem(theory='measures')
def lint_pos_intro(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], p: real):
    u, l = given(all(implies(simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a), s <= p) for Z in funs for s in real), all(implies(all(implies(simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a), s <= b) for Z in funs for s in real), p <= b) for b in real))
    show(expect_pos(D, m, X, p))
    for s in real:
        if lower_sum(D, m, X, s):
            y: lower_sum(D, m, X, s)
            Z, q = choose(L.simple_lower_sum(y))
            r: s <= p = by(u, q)
    for b in real:
        if all(implies(lower_sum(D, m, X, s), s <= b) for s in real):
            hb: all(implies(lower_sum(D, m, X, s), s <= b) for s in real)
            for Z in funs:
                for s in real:
                    if simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a):
                        q: simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a)
                        q1 = L.conjD1(q)
                        q2 = L.conjD2(q)
                        t: lower_sum(D, m, X, s) = L.lower_sum_simple(q1, q2)
                        t1: s <= b = by(hb, t)
            g: p <= b = by(l, t1)
    return by(L.expect_pos_def, L.conjI(r, g))

@theorem(theory='measures')
def lint_pos_exists(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], b: real, Z0: Fn[a, real], s0: real):
    z0, z1, u = given(simple_var(D, m, Z0, s0), all(Z0(w) <= X(w) for w in a), all(implies(simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a), s <= b) for Z in funs for s in real))
    show(any(expect_pos(D, m, X, p) & (p <= b) for p in real))
    l0: lower_sum(D, m, X, s0) = L.lower_sum_simple(z0, z1)
    for s in real:
        i: (s in {s for s in real if lower_sum(D, m, X, s)}) == lower_sum(D, m, X, s) = L.member_collect
        if s in {s for s in real if lower_sum(D, m, X, s)}:
            x: s in {s for s in real if lower_sum(D, m, X, s)}
            l: lower_sum(D, m, X, s) = by(auto, i, x)
            Z, q = choose(L.simple_lower_sum(l))
            r2: s <= b = by(u, q)
    bd: any(all(implies(s in {s for s in real if lower_sum(D, m, X, s)}, s <= c) for s in real) for c in real) = by(r2, witness=b)
    m0: s0 in {s for s in real if lower_sum(D, m, X, s)} = by(auto, i(s0), l0)
    if {s for s in real if lower_sum(D, m, X, s)} == Set[real]():
        e: {s for s in real if lower_sum(D, m, X, s)} == Set[real]()
        m1: s0 in Set[real]() = by(e, m0)
        m2: ~(s0 in Set[real]()) = L.member_empty
        bad: False = auto
    ne: ~({s for s in real if lower_sum(D, m, X, s)} == Set[real]()) = auto
    t = L.sup(ne, bd)
    t1 = L.conjD1(t)
    t2 = L.conjD2(t)
    for s in real:
        if lower_sum(D, m, X, s):
            l: lower_sum(D, m, X, s)
            j: s in {s for s in real if lower_sum(D, m, X, s)} = by(auto, i, l)
            up: s <= sup({s for s in real if lower_sum(D, m, X, s)}) = by(t1, j)
    for d in real:
        if all(implies(lower_sum(D, m, X, s), s <= d) for s in real):
            hd: all(implies(lower_sum(D, m, X, s), s <= d) for s in real)
            for s in real:
                if s in {s for s in real if lower_sum(D, m, X, s)}:
                    x: s in {s for s in real if lower_sum(D, m, X, s)}
                    l: lower_sum(D, m, X, s) = by(auto, i, x)
                    r3: s <= d = by(hd, l)
            least: sup({s for s in real if lower_sum(D, m, X, s)}) <= d = by(t2, r3)
    f: expect_pos(D, m, X, sup({s for s in real if lower_sum(D, m, X, s)})) = by(L.expect_pos_def, L.conjI(up, least))
    g: sup({s for s in real if lower_sum(D, m, X, s)}) <= b = by(t2, r2)
    return by(L.conjI(f, g), witness=sup({s for s in real if lower_sum(D, m, X, s)}))

@theorem(theory='measures')
def measure_zero_simple(D: Set[Set[a]], m: "'a set ⇒ real"):
    h = given(is_measure(D, m))
    show(simple_var(D, m, lambda w: real(0), 0))
    e = measure_empty(h)
    e1 = L.conjD1(e)
    z: 0 <= real(0) = linarith
    k: simple_var(D, m, lambda w: real(0) if w in Set[a]() else 0, 0 * m(Set[a]())) = L.simple_indicator(e1, z)
    for w in a:
        n: ~(w in Set[a]()) = L.member_empty
        v: (real(0) if w in Set[a]() else 0) == 0 = L.if_not_P1(n)
    v2: 0 * m(Set[a]()) == 0 = ring
    return L.simple_same(k, v, v2)

@theorem(theory='measures')
def measure_pos_nonneg(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], p: real):
    h, e, pos = given(is_measure(D, m), expect_pos(D, m, X, p), all(0 <= X(w) for w in a))
    show(0 <= p)
    return L.expect_pos_ge(e, measure_zero_simple(h), pos)

@theorem(theory='measures')
def measure_simple_to_cut(D: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], s: real):
    h, z = given(is_measure(D, m), simple_var(D, m, Z, s))
    show(any((E in D) & (implies(m(E) == 0, s == 0) & implies(0 < m(E), simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s))) for E in sets))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)

    E = {w for w in a if any((k < n) & (w in A(k)) for k in nat)}

    b = measure_before(h, ea, n=n)
    eE: E in D = L.conjD1(b)
    for i in nat:
        ei: A(i) in D = ea
        i0: 0 <= m(A(i)) = measure_nonneg(h, ei)
        i1: A(i) & E in D = measure_inter(h, ei, eE)
        i2: A(i) in cut_sets(D, E) = by(auto, measure_cut_in(D=D, E=E, A=A(i)), i1)
        if i < n:
            l: i < n
            for w in a:
                e1: (w in E) == any((k < n) & (w in A(k)) for k in nat) = L.member_collect
                if w in A(i):
                    y: w in A(i)
                    y1: any((k < n) & (w in A(k)) for k in nat) = by(L.conjI(l, y), witness=i)
                e2: implies(w in A(i), w in E) = by(auto, e1, y1)
                e3: (w in A(i) & E) == ((w in A(i)) & (w in E)) = L.member_inter_iff
                e4: (w in A(i) & E) == (w in A(i)) = by(auto, e2, e3)
            e5: A(i) & E == A(i) = L.member_ext(e4)
            le: m(A(i)) <= m(E) = measure_mono(h, ei, eE, e2)
            f1: cut_prob(m, E, A(i)) == m(A(i) & E) / m(E) == m(A(i)) / m(E) == 1 / m(E) * m(A(i)) = by(L.cut_prob_def, e5, measure_quot_form)
            f2: 1 / m(E) * (c(i) * m(A(i))) == c(i) * (1 / m(E) * m(A(i))) = ring
            f3: c(i) * (1 / m(E) * m(A(i))) == c(i) * cut_prob(m, E, A(i)) == c(i) * cut_prob(m, E, A(i)) = by(f1, L.eq_refl)
            f4: 1 / m(E) * (c(i) * m(A(i))) == c(i) * cut_prob(m, E, A(i)) = linarith(f2, f3)
            f5 = L.conjI(le, f4)
        g0: implies(i < n, (m(A(i)) <= m(E)) & (1 / m(E) * (c(i) * m(A(i))) == c(i) * cut_prob(m, E, A(i)))) = f5
        g1: implies(i < n, m(A(i)) <= m(E)) = auto
        g2: implies(i < n, 1 / m(E) * (c(i) * m(A(i))) == c(i) * cut_prob(m, E, A(i))) = auto
    if m(E) == 0:
        o: m(E) == 0
        for i in nat:
            if i < n:
                l: i < n
                o1: m(A(i)) <= m(E) = by(g1, l)
                o2: 0 <= m(A(i)) = i0
                o3: m(A(i)) == 0 = linarith(o, o1, o2)
                o4: c(i) * m(A(i)) == c(i) * 0 == 0 = by(o3, ring)
        o5: psum(lambda i: c(i) * m(A(i)), n) == psum(lambda i: real(0), n) = L.psum_cong(o4)
        for i in nat:
            o6: real(0) == 0 = auto
        o7: psum(lambda i: real(0), n) == 0 = L.psum_zero(o6)
        r1: s == 0 = linarith(xs, o5, o7)
    if 0 < m(E):
        q: 0 < m(E)
        q1: psum(lambda i: 1 / m(E) * (c(i) * m(A(i))), n) == 1 / m(E) * psum(lambda i: c(i) * m(A(i)), n) = L.psum_scale
        q2: psum(lambda i: 1 / m(E) * (c(i) * m(A(i))), n) == psum(lambda i: c(i) * cut_prob(m, E, A(i)), n) = L.psum_cong(g2)
        q3: 1 / m(E) * s == 1 / m(E) * psum(lambda i: c(i) * m(A(i)), n) == 1 / m(E) * psum(lambda i: c(i) * m(A(i)), n) = by(xs, L.eq_refl)
        q4: 1 / m(E) * s == psum(lambda i: c(i) * cut_prob(m, E, A(i)), n) = linarith(q1, q2, q3)
        r2: simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s) = L.simple_varI(c0, i2, xv, q4)
    return by(L.conjI(eE, L.conjI(r1, r2)), witness=E)

@theorem(theory='measures')
def measure_cut_to_simple(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[a], Z: Fn[a, real], t: real):
    h, eE, pos, z = given(is_measure(D, m), E in D, 0 < m(E), simple_var(cut_sets(D, E), cut_prob(m, E), Z, t))
    show(simple_var(D, m, lambda w: Z(w) if w in E else 0, m(E) * t))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    nz: ~(m(E) == 0) = linarith(pos)
    for i in nat:
        ei: A(i) in cut_sets(D, E) = ea
        i1: A(i) & E in D = by(auto, measure_cut_in(D=D, E=E, A=A(i)), ei)
        f1: cut_prob(m, E, A(i)) == m(A(i) & E) / m(E) = L.cut_prob_def
        f2: m(A(i) & E) / m(E) * m(E) == m(A(i) & E) = L.real_div_rmul(nz)
        f3: m(E) * (c(i) * cut_prob(m, E, A(i))) == m(E) * (c(i) * (m(A(i) & E) / m(E))) == c(i) * (m(A(i) & E) / m(E) * m(E)) == c(i) * m(A(i) & E) = by(f1, ring, f2)
        g: implies(i < n, m(E) * (c(i) * cut_prob(m, E, A(i))) == c(i) * m(A(i) & E)) = by(auto, f3)
    q1: psum(lambda i: m(E) * (c(i) * cut_prob(m, E, A(i))), n) == m(E) * psum(lambda i: c(i) * cut_prob(m, E, A(i)), n) = L.psum_scale
    q2: psum(lambda i: m(E) * (c(i) * cut_prob(m, E, A(i))), n) == psum(lambda i: c(i) * m(A(i) & E), n) = L.psum_cong(g)
    q3: m(E) * t == m(E) * psum(lambda i: c(i) * cut_prob(m, E, A(i)), n) == m(E) * psum(lambda i: c(i) * cut_prob(m, E, A(i)), n) = by(xs, L.eq_refl)
    q4: m(E) * t == psum(lambda i: c(i) * m(A(i) & E), n) = linarith(q1, q2, q3)
    for w in a:
        for i in nat:
            y1: (w in A(i) & E) == ((w in A(i)) & (w in E)) = L.member_inter_iff
        v0: Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        if w in E:
            y: w in E
            for i in nat:
                y2: (w in A(i) & E) == (w in A(i)) = by(auto, y, y1(i))
                y3: (c(i) if w in A(i) & E else 0) == (c(i) if w in A(i) else 0) == (c(i) if w in A(i) else 0) = by(y2, L.eq_refl)
                y4: implies(i < n, (c(i) if w in A(i) & E else 0) == (c(i) if w in A(i) else 0)) = by(auto, y3)
            y5: psum(lambda i: c(i) if w in A(i) & E else 0, n) == psum(lambda i: c(i) if w in A(i) else 0, n) = L.psum_cong(y4)
            y6: (Z(w) if w in E else 0) == Z(w) = L.if_P1(y)
            v: (Z(w) if w in E else 0) == psum(lambda i: c(i) if w in A(i) & E else 0, n) = linarith(v0, y5, y6)
        else:
            y: ~(w in E)
            for i in nat:
                y2: ~(w in A(i) & E) = by(auto, y, y1(i))
                y3: (c(i) if w in A(i) & E else 0) == 0 = L.if_not_P1(y2)
            y5: psum(lambda i: c(i) if w in A(i) & E else 0, n) == 0 = L.psum_zero(y3)
            y6: (Z(w) if w in E else 0) == 0 = L.if_not_P1(y)
            v: (Z(w) if w in E else 0) == psum(lambda i: c(i) if w in A(i) & E else 0, n) = linarith(y5, y6)
    return L.simple_varI(c0, i1, v, q4)

@theorem(theory='measures')
def measure_simple_to_cut2(D: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], s: real):
    h, z = given(is_measure(D, m), simple_var(D, m, Z, s))
    show(any((E in D) & all(implies(G in D, implies(all(implies(w in E, w in G) for w in a), implies(m(G) == 0, s == 0) & implies(0 < m(G), simple_var(cut_sets(D, G), cut_prob(m, G), Z, 1 / m(G) * s)))) for G in sets) for E in sets))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)

    E = {w for w in a if any((k < n) & (w in A(k)) for k in nat)}

    b = measure_before(h, ea, n=n)
    eE: E in D = L.conjD1(b)
    for G in sets:
        if G in D:
            eG: G in D
            if all(implies(w in E, w in G) for w in a):
                sub: all(implies(w in E, w in G) for w in a)
                for i in nat:
                    ei: A(i) in D = ea
                    i0: 0 <= m(A(i)) = measure_nonneg(h, ei)
                    i1: A(i) & G in D = measure_inter(h, ei, eG)
                    i2: A(i) in cut_sets(D, G) = by(auto, measure_cut_in(D=D, E=G, A=A(i)), i1)
                    if i < n:
                        l: i < n
                        for w in a:
                            e1: (w in E) == any((k < n) & (w in A(k)) for k in nat) = L.member_collect
                            if w in A(i):
                                y: w in A(i)
                                y1: any((k < n) & (w in A(k)) for k in nat) = by(L.conjI(l, y), witness=i)
                            e6: implies(w in E, w in G) = by(blast, sub)
                            e2: implies(w in A(i), w in G) = by(auto, e1, y1, e6)
                            e3: (w in A(i) & G) == ((w in A(i)) & (w in G)) = L.member_inter_iff
                            e4: (w in A(i) & G) == (w in A(i)) = by(auto, e2, e3)
                        e5: A(i) & G == A(i) = L.member_ext(e4)
                        le: m(A(i)) <= m(G) = measure_mono(h, ei, eG, e2)
                        f1: cut_prob(m, G, A(i)) == m(A(i) & G) / m(G) == m(A(i)) / m(G) == 1 / m(G) * m(A(i)) = by(L.cut_prob_def, e5, measure_quot_form)
                        f2: 1 / m(G) * (c(i) * m(A(i))) == c(i) * (1 / m(G) * m(A(i))) = ring
                        f3: c(i) * (1 / m(G) * m(A(i))) == c(i) * cut_prob(m, G, A(i)) == c(i) * cut_prob(m, G, A(i)) = by(f1, L.eq_refl)
                        f4: 1 / m(G) * (c(i) * m(A(i))) == c(i) * cut_prob(m, G, A(i)) = linarith(f2, f3)
                        f5 = L.conjI(le, f4)
                    g0: implies(i < n, (m(A(i)) <= m(G)) & (1 / m(G) * (c(i) * m(A(i))) == c(i) * cut_prob(m, G, A(i)))) = f5
                    g1: implies(i < n, m(A(i)) <= m(G)) = auto
                    g2: implies(i < n, 1 / m(G) * (c(i) * m(A(i))) == c(i) * cut_prob(m, G, A(i))) = auto
                if m(G) == 0:
                    o: m(G) == 0
                    for i in nat:
                        if i < n:
                            l: i < n
                            o1: m(A(i)) <= m(G) = by(g1, l)
                            o2: 0 <= m(A(i)) = i0
                            o3: m(A(i)) == 0 = linarith(o, o1, o2)
                            o4: c(i) * m(A(i)) == c(i) * 0 == 0 = by(o3, ring)
                    o5: psum(lambda i: c(i) * m(A(i)), n) == psum(lambda i: real(0), n) = L.psum_cong(o4)
                    for i in nat:
                        o6: real(0) == 0 = auto
                    o7: psum(lambda i: real(0), n) == 0 = L.psum_zero(o6)
                    r1: s == 0 = linarith(xs, o5, o7)
                if 0 < m(G):
                    q: 0 < m(G)
                    q1: psum(lambda i: 1 / m(G) * (c(i) * m(A(i))), n) == 1 / m(G) * psum(lambda i: c(i) * m(A(i)), n) = L.psum_scale
                    q2: psum(lambda i: 1 / m(G) * (c(i) * m(A(i))), n) == psum(lambda i: c(i) * cut_prob(m, G, A(i)), n) = L.psum_cong(g2)
                    q3: 1 / m(G) * s == 1 / m(G) * psum(lambda i: c(i) * m(A(i)), n) == 1 / m(G) * psum(lambda i: c(i) * m(A(i)), n) = by(xs, L.eq_refl)
                    q4: 1 / m(G) * s == psum(lambda i: c(i) * cut_prob(m, G, A(i)), n) = linarith(q1, q2, q3)
                    r2: simple_var(cut_sets(D, G), cut_prob(m, G), Z, 1 / m(G) * s) = L.simple_varI(c0, i2, xv, q4)
                rr = L.conjI(r1, r2)
            r3: implies(all(implies(w in E, w in G) for w in a), implies(m(G) == 0, s == 0) & implies(0 < m(G), simple_var(cut_sets(D, G), cut_prob(m, G), Z, 1 / m(G) * s))) = rr
    return by(L.conjI(eE, r3), witness=E)

@theorem(theory='measures')
def measure_simple_below(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], s: real, t: real):
    h, x, y, le = given(is_measure(D, m), simple_var(D, m, X, s), simple_var(D, m, Y, t), all(X(w) <= Y(w) for w in a))
    show(s <= t)
    E, hE = choose(measure_simple_to_cut2(h, x))
    F, hF = choose(measure_simple_to_cut2(h, y))
    eE = L.conjD1(hE)
    eF = L.conjD1(hF)
    fE = L.conjD2(hE)
    fF = L.conjD2(hF)

    G = {w for w in a if (w in E) | (w in F)}

    for w in a:
        i3: (w in G) == ((w in E) | (w in F)) = L.member_collect
        i4: implies(w in E, w in G) = by(auto, i3)
        i5: implies(w in F, w in G) = by(auto, i3)
    eG = L.conjD1(measure_union(h, eE, eF, i3))
    g1: implies(m(G) == 0, s == 0) & implies(0 < m(G), simple_var(cut_sets(D, G), cut_prob(m, G), X, 1 / m(G) * s)) = by(blast, fE(G), eG, i4)
    g2: implies(m(G) == 0, t == 0) & implies(0 < m(G), simple_var(cut_sets(D, G), cut_prob(m, G), Y, 1 / m(G) * t)) = by(blast, fF(G), eG, i5)
    d1 = L.conjD1(g1)
    d2 = L.conjD1(g2)
    d3 = L.conjD2(g1)
    d4 = L.conjD2(g2)
    if m(G) == 0:
        o: m(G) == 0
        o1: s == 0 = by(d1, o)
        o2: t == 0 = by(d2, o)
        r: s <= t = linarith(o1, o2)
    else:
        o: ~(m(G) == 0)
        o1: 0 <= m(G) = measure_nonneg(h, eG)
        o2: 0 < m(G) = by(arith, o, o1)
        z1: simple_var(cut_sets(D, G), cut_prob(m, G), X, 1 / m(G) * s) = by(d3, o2)
        z2: simple_var(cut_sets(D, G), cut_prob(m, G), Y, 1 / m(G) * t) = by(d4, o2)
        sp = measure_cut_space(h, eG, o2)
        for w in a:
            l0: X(w) <= Y(w) = le
            l1: X(w) <= Y(w) + real(0) = linarith(l0)
        t1: 1 / m(G) * s <= 1 / m(G) * t + real(0) = L.simple_le(sp, z1, z2, l1)
        t1a: 1 / m(G) * s <= 1 / m(G) * t = linarith(t1)
        t2: m(G) * (1 / m(G) * s) <= m(G) * (1 / m(G) * t) = L.real_le_lmul(o1, t1a)
        k1: 1 / m(G) * m(G) == 1 = L.real_div_rmul(o)
        t3: m(G) * (1 / m(G) * s) == 1 / m(G) * m(G) * s == 1 * s = by(ring, k1)
        t4: m(G) * (1 / m(G) * t) == 1 / m(G) * m(G) * t == 1 * t = by(ring, k1)
        r: s <= t = linarith(t2, t3, t4)
    return r

@theorem(theory='measures')
def measure_cut_lift(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[a], Q: Fn[a, bool]):
    c, s = given({w for w in a if Q(w)} in cut_sets(D, E), all(implies(Q(w), w in E) for w in a))
    show({w for w in a if Q(w)} in D)
    k: {w for w in a if Q(w)} & E in D = by(auto, measure_cut_in(D=D, E=E, A={w for w in a if Q(w)}), c)
    for w in a:
        e1: (w in {w for w in a if Q(w)} & E) == ((w in {w for w in a if Q(w)}) & (w in E)) = L.member_inter_iff
        e2: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        s1: implies(Q(w), w in E) = by(blast, s)
        e: (w in {w for w in a if Q(w)} & E) == (w in {w for w in a if Q(w)}) = by(auto, e1, e2, s1)
    t: {w for w in a if Q(w)} & E == {w for w in a if Q(w)} = L.member_ext(e)
    return by(t, k)

@theorem(theory='measures')
def measure_cut_rv(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[a], X: Fn[a, real]):
    h, eE, pos, lv = given(is_measure(D, m), E in D, all(0 <= X(w) for w in a), all(implies(0 < c, {w for w in a if c <= X(w)} in D) for c in real))
    show(random_var(cut_sets(D, E), X))
    sg = measure_cut_sigma(h, eE)
    for c in real:
        if c < 0:
            c0: c < 0
            for w in a:
                p: 0 <= X(w) = pos
                q0: ~(X(w) <= c) = linarith(p, c0)
                q: False == (X(w) <= c) = by(auto, q0)
            f: {w for w in a if False} in cut_sets(D, E) = L.event_const(sg)
            g: {w for w in a if X(w) <= c} in cut_sets(D, E) = L.event_same(f, q)
        else:
            c0: ~(c < 0)
            for n in nat:
                i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
                i1: 0 < c + 1 / (real(n) + 1) = linarith(i, c0)
                i2: {w for w in a if c + 1 / (real(n) + 1) <= X(w)} in D = by(lv, i1)
                i3: {w for w in a if c + 1 / (real(n) + 1) <= X(w)} & E in D = measure_inter(h, i2, eE)
                i4: {w for w in a if c + 1 / (real(n) + 1) <= X(w)} in cut_sets(D, E) = by(auto, measure_cut_in(D=D, E=E, A={w for w in a if c + 1 / (real(n) + 1) <= X(w)}), i3)
            j: {w for w in a if any(c + 1 / (real(n) + 1) <= X(w) for n in nat)} in cut_sets(D, E) = L.event_ex(sg, i4)
            k: {w for w in a if ~any(c + 1 / (real(n) + 1) <= X(w) for n in nat)} in cut_sets(D, E) = L.event_not(sg, j)
            for w in a:
                if any(c + 1 / (real(n) + 1) <= X(w) for n in nat):
                    n, hn = choose(any(c + 1 / (real(n) + 1) <= X(w) for n in nat))
                    x1: ~(X(w) <= c) = linarith(hn, i(n))
                if ~(X(w) <= c):
                    y: ~(X(w) <= c)
                    y1: 0 < X(w) - c = linarith(y)
                    N, hN = choose(L.small_inverse(y1))
                    y2: N <= N = linarith
                    y3: 1 / (real(N) + 1) < X(w) - c = by(hN, y2)
                    y4: c + 1 / (real(N) + 1) <= X(w) = linarith(y3)
                    x2: any(c + 1 / (real(n) + 1) <= X(w) for n in nat) = by(y4, witness=N)
                q: (~any(c + 1 / (real(n) + 1) <= X(w) for n in nat)) == (X(w) <= c) = by(auto, x1, x2)
            g: {w for w in a if X(w) <= c} in cut_sets(D, E) = L.event_same(k, q)
    return by(L.random_var_def, g)

@theorem(theory='measures')
def lint_lev_diff(D: Set[Set[a]], m: "'a set ⇒ real", U: Fn[a, real], V: Fn[a, real], c: real):
    h, pu, pv, lu, lv, c0 = given(is_measure(D, m), all(0 <= U(w) for w in a), all(0 <= V(w) for w in a), all(implies(0 < c, {w for w in a if c <= U(w)} in D) for c in real), all(implies(0 < c, {w for w in a if c <= V(w)} in D) for c in real), 0 < c)
    show({w for w in a if c <= U(w) - V(w)} in D)
    eE: {w for w in a if c <= U(w)} in D = by(lu, c0)
    sg = measure_cut_sigma(h, eE)
    ru = measure_cut_rv(h, eE, pu, lu)
    rv = measure_cut_rv(h, eE, pv, lv)
    r: {w for w in a if c <= U(w) - V(w)} in cut_sets(D, {w for w in a if c <= U(w)}) = L.rv_ge(sg, L.rv_sub(sg, ru, rv))
    for w in a:
        e: (w in {w for w in a if c <= U(w)}) == (c <= U(w)) = L.member_collect
        if c <= U(w) - V(w):
            y: c <= U(w) - V(w)
            p: 0 <= V(w) = pv
            y1: c <= U(w) = linarith(y, p)
            y2: w in {w for w in a if c <= U(w)} = by(auto, e, y1)
    return measure_cut_lift(r, y2, m=m)

@theorem(theory='measures')
def lint_lev_add(D: Set[Set[a]], m: "'a set ⇒ real", U: Fn[a, real], V: Fn[a, real], c: real):
    h, pu, pv, lu, lv, c0 = given(is_measure(D, m), all(0 <= U(w) for w in a), all(0 <= V(w) for w in a), all(implies(0 < c, {w for w in a if c <= U(w)} in D) for c in real), all(implies(0 < c, {w for w in a if c <= V(w)} in D) for c in real), 0 < c)
    show({w for w in a if c <= U(w) + V(w)} in D)
    c1: 0 < c / 2 = linarith(c0)
    e1: {w for w in a if c / 2 <= U(w)} in D = by(lu, c1)
    e2: {w for w in a if c / 2 <= V(w)} in D = by(lv, c1)

    E = {w for w in a if (c / 2 <= U(w)) | (c / 2 <= V(w))}

    for w in a:
        i1: (w in {w for w in a if c / 2 <= U(w)}) == (c / 2 <= U(w)) = L.member_collect
        i2: (w in {w for w in a if c / 2 <= V(w)}) == (c / 2 <= V(w)) = L.member_collect
        i3: (w in E) == ((c / 2 <= U(w)) | (c / 2 <= V(w))) = L.member_collect
        i: (w in E) == ((w in {w for w in a if c / 2 <= U(w)}) | (w in {w for w in a if c / 2 <= V(w)})) = by(auto, i1, i2, i3)
        if c <= U(w) + V(w):
            y: c <= U(w) + V(w)
            if c / 2 <= U(w):
                y1: c / 2 <= U(w)
                y2: w in E = by(auto, i3, y1)
            else:
                y1: ~(c / 2 <= U(w))
                y3: c / 2 <= V(w) = linarith(y, y1)
                y2: w in E = by(auto, i3, y3)
    eE: E in D = L.conjD1(measure_union(h, e1, e2, i))
    sg = measure_cut_sigma(h, eE)
    ru = measure_cut_rv(h, eE, pu, lu)
    rv = measure_cut_rv(h, eE, pv, lv)
    r: {w for w in a if c <= U(w) + V(w)} in cut_sets(D, E) = L.rv_ge(sg, L.rv_add(sg, ru, rv))
    return measure_cut_lift(r, y2, m=m)

@theorem(theory='measures')
def lint_pos_cut(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[a], X: Fn[a, real], p: real):
    h, eE, pE, px, e = given(is_measure(D, m), E in D, 0 < m(E), all(0 <= X(w) for w in a), expect_pos(D, m, X, p))
    show(any(expect_pos(cut_sets(D, E), cut_prob(m, E), X, q) & (m(E) * q <= p) for q in real))
    sp = measure_cut_space(h, eE, pE)
    k: 0 < 1 / m(E) = L.real_lt_div(pE)
    k0: 0 <= 1 / m(E) = linarith(k)
    nz: ~(m(E) == 0) = linarith(pE)
    k1: 1 / m(E) * m(E) == 1 = L.real_div_rmul(nz)
    for Z in funs:
        for t in real:
            if simple_var(cut_sets(D, E), cut_prob(m, E), Z, t) & all(Z(w) <= X(w) for w in a):
                y: simple_var(cut_sets(D, E), cut_prob(m, E), Z, t) & all(Z(w) <= X(w) for w in a)
                y1 = L.conjD1(y)
                y2 = L.conjD2(y)
                z = measure_cut_to_simple(h, eE, pE, y1)
                for w in a:
                    z1: Z(w) <= X(w) = y2
                    z2: 0 <= X(w) = px
                    if w in E:
                        z3: w in E
                        z4: (Z(w) if w in E else 0) == Z(w) = L.if_P1(z3)
                        z5: (Z(w) if w in E else 0) <= X(w) = linarith(z1, z4)
                    else:
                        z3: ~(w in E)
                        z4: (Z(w) if w in E else 0) == 0 = L.if_not_P1(z3)
                        z5: (Z(w) if w in E else 0) <= X(w) = linarith(z2, z4)
                g: m(E) * t <= p = L.expect_pos_ge(e, z, z5)
                g1: 1 / m(E) * (m(E) * t) <= 1 / m(E) * p = L.real_le_lmul(k0, g)
                g2: 1 / m(E) * (m(E) * t) == 1 / m(E) * m(E) * t == 1 * t == t = by(ring, k1, ring)
                g3: t <= 1 / m(E) * p = linarith(g1, g2)
    z0: simple_var(cut_sets(D, E), cut_prob(m, E), lambda w: real(0), 0) = L.simple_const(sp, L.real_le_refl(0))
    q, hq = choose(lint_pos_exists(z0, px, g3))
    m0: 0 <= m(E) = linarith(pE)
    j: m(E) * q <= m(E) * (1 / m(E) * p) = L.real_le_lmul(m0, L.conjD2(hq))
    j1: m(E) * (1 / m(E) * p) == 1 / m(E) * m(E) * p == 1 * p == p = by(ring, k1, ring)
    j2: m(E) * q <= p = linarith(j, j1)
    return by(L.conjI(L.conjD1(hq), j2), witness=q)

@theorem(theory='measures')
def lint_pos_add(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], p: real, q: real):
    h, px, py, lx, ly, ex, ey = given(is_measure(D, m), all(0 <= X(w) for w in a), all(0 <= Y(w) for w in a), all(implies(0 < c, {w for w in a if c <= X(w)} in D) for c in real), all(implies(0 < c, {w for w in a if c <= Y(w)} in D) for c in real), expect_pos(D, m, X, p), expect_pos(D, m, Y, q))
    show(expect_pos(D, m, lambda w: X(w) + Y(w), p + q))
    p0: 0 <= p = measure_pos_nonneg(h, ex, px)
    q0: 0 <= q = measure_pos_nonneg(h, ey, py)
    for Z in funs:
        for s in real:
            if simple_var(D, m, Z, s) & all(Z(w) <= X(w) + Y(w) for w in a):
                y: simple_var(D, m, Z, s) & all(Z(w) <= X(w) + Y(w) for w in a)
                E, hE = choose(measure_simple_to_cut(h, L.conjD1(y)))
                eE = L.conjD1(hE)
                i1 = L.conjD1(L.conjD2(hE))
                i2 = L.conjD2(L.conjD2(hE))
                if m(E) == 0:
                    o: m(E) == 0
                    o1: s == 0 = by(i1, o)
                    up: s <= p + q = linarith(o1, p0, q0)
                else:
                    o: ~(m(E) == 0)
                    o1: 0 <= m(E) = measure_nonneg(h, eE)
                    o2: 0 < m(E) = by(arith, o, o1)
                    z: simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s) = by(i2, o2)
                    sp = measure_cut_space(h, eE, o2)
                    r1, hr1 = choose(lint_pos_cut(h, eE, o2, px, ex))
                    r2, hr2 = choose(lint_pos_cut(h, eE, o2, py, ey))
                    t: expect_pos(cut_sets(D, E), cut_prob(m, E), lambda w: X(w) + Y(w), r1 + r2) = L.expect_pos_add(sp, measure_cut_rv(h, eE, px, lx), measure_cut_rv(h, eE, py, ly), px, py, L.conjD1(hr1), L.conjD1(hr2))
                    t1: 1 / m(E) * s <= r1 + r2 = L.expect_pos_ge(t, z, L.conjD2(y))
                    t2: m(E) * (1 / m(E) * s) <= m(E) * (r1 + r2) = L.real_le_lmul(o1, t1)
                    k1: 1 / m(E) * m(E) == 1 = L.real_div_rmul(o)
                    t3: m(E) * (1 / m(E) * s) == 1 / m(E) * m(E) * s == 1 * s == s = by(ring, k1, ring)
                    t4: m(E) * (r1 + r2) == m(E) * r1 + m(E) * r2 = ring
                    up: s <= p + q = linarith(t2, t3, t4, L.conjD2(hr1), L.conjD2(hr2))
    for b in real:
        if all(implies(simple_var(D, m, Z, s) & all(Z(w) <= X(w) + Y(w) for w in a), s <= b) for Z in funs for s in real):
            hb: all(implies(simple_var(D, m, Z, s) & all(Z(w) <= X(w) + Y(w) for w in a), s <= b) for Z in funs for s in real)
            for Y1 in funs:
                for t in real:
                    if simple_var(D, m, Y1, t) & all(Y1(w) <= Y(w) for w in a):
                        y: simple_var(D, m, Y1, t) & all(Y1(w) <= Y(w) for w in a)
                        for X1 in funs:
                            for s in real:
                                if simple_var(D, m, X1, s) & all(X1(w) <= X(w) for w in a):
                                    x: simple_var(D, m, X1, s) & all(X1(w) <= X(w) for w in a)
                                    z: simple_var(D, m, lambda w: X1(w) + Y1(w), s + t) = L.simple_add(L.conjD1(x), L.conjD1(y))
                                    x9 = L.conjD2(x)
                                    y9 = L.conjD2(y)
                                    for w in a:
                                        z1: X1(w) <= X(w) = x9
                                        z2: Y1(w) <= Y(w) = y9
                                        z3: X1(w) + Y1(w) <= X(w) + Y(w) = linarith(z1, z2)
                                    z6 = L.conjI(z, z3)
                                    z4: s + t <= b = by(hb, z6)
                                    z5: s <= b - t = linarith(z4)
                        g: p <= b - t = L.expect_pos_least(ex, z5)
                        g1: t <= b - p = linarith(g)
            g2: q <= b - p = L.expect_pos_least(ey, g1)
            low: p + q <= b = linarith(g2)
    return lint_pos_intro(up, low)

@theorem(theory='measures')
def lint_pos_below(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], q: real):
    h, e, px, le = given(is_measure(D, m), expect_pos(D, m, Y, q), all(0 <= X(w) for w in a), all(X(w) <= Y(w) for w in a))
    show(any(expect_pos(D, m, X, p) & (p <= q) for p in real))
    for Z in funs:
        for s in real:
            if simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a):
                y: simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a)
                y2 = L.conjD2(y)
                for w in a:
                    y3: Z(w) <= X(w) = y2
                    y4: X(w) <= Y(w) = le
                    y5: Z(w) <= Y(w) = linarith(y3, y4)
                g: s <= q = L.expect_pos_ge(e, L.conjD1(y), y5)
    return lint_pos_exists(measure_zero_simple(h), px, g)

@theorem(theory='measures')
def lebesgue_integral_difference(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], U: Fn[a, real], V: Fn[a, real], p: real, q: real):
    h, pu, pv, lu, lv, eu, ev, e = given(is_measure(D, m), all(0 <= U(w) for w in a), all(0 <= V(w) for w in a), all(implies(0 < c, {w for w in a if c <= U(w)} in D) for c in real), all(implies(0 < c, {w for w in a if c <= V(w)} in D) for c in real), expect_pos(D, m, U, p), expect_pos(D, m, V, q), all(X(w) == U(w) - V(w) for w in a))
    show(has_lebesgue_integral(D, m, X, p - q))

    def up(w):
        return X(w) if 0 <= X(w) else 0

    def down(w):
        return 0 if 0 <= X(w) else -X(w)

    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: {w for w in a if c <= U(w) - V(w)} in D = lint_lev_diff(h, pu, pv, lu, lv, c0)
            l2: {w for w in a if c <= V(w) - U(w)} in D = lint_lev_diff(h, pv, pu, lv, lu, c0)
            for w in a:
                e0: X(w) == U(w) - V(w) = e
                if c <= U(w) - V(w):
                    y: c <= U(w) - V(w)
                    y1: c <= X(w) = linarith(y, e0)
                if c <= X(w):
                    y: c <= X(w)
                    y2: c <= U(w) - V(w) = linarith(y, e0)
                a1: (c <= U(w) - V(w)) == (c <= X(w)) = by(auto, y1, y2)
                if c <= V(w) - U(w):
                    y: c <= V(w) - U(w)
                    y3: X(w) <= -c = linarith(y, e0)
                if X(w) <= -c:
                    y: X(w) <= -c
                    y4: c <= V(w) - U(w) = linarith(y, e0)
                a2: (c <= V(w) - U(w)) == (X(w) <= -c) = by(auto, y3, y4)
            k1: {w for w in a if c <= X(w)} in D = L.event_same(l1, a1)
            k2: {w for w in a if X(w) <= -c} in D = L.event_same(l2, a2)
            k = L.conjI(k1, k2)
            for w in a:
                b: (0 <= up(w) and 0 <= down(w)) and X(w) == up(w) - down(w) = L.part_bounds
                if 0 <= X(w):
                    t: 0 <= X(w)
                    t1: up(w) == X(w) = L.if_P1(t)
                    t2: down(w) == 0 = L.if_P1(t)
                    if c <= X(w):
                        s1: c <= X(w)
                        s2: c <= up(w) = linarith(s1, t1)
                    if c <= up(w):
                        s1: c <= up(w)
                        s3: c <= X(w) = linarith(s1, t1)
                    s4: ~(X(w) <= -c) = linarith(t, c0)
                    s5: ~(c <= down(w)) = linarith(t2, c0)
                    s: ((c <= X(w)) == (c <= up(w))) & ((X(w) <= -c) == (c <= down(w))) = by(auto, s2, s3, s4, s5)
                else:
                    t: ~(0 <= X(w))
                    t1: up(w) == 0 = L.if_not_P1(t)
                    t2: down(w) == -X(w) = L.if_not_P1(t)
                    if X(w) <= -c:
                        s1: X(w) <= -c
                        s2: c <= down(w) = linarith(s1, t2)
                    if c <= down(w):
                        s1: c <= down(w)
                        s3: X(w) <= -c = linarith(s1, t2)
                    s4: ~(c <= X(w)) = linarith(t, c0)
                    s5: ~(c <= up(w)) = linarith(t1, c0)
                    s: ((c <= X(w)) == (c <= up(w))) & ((X(w) <= -c) == (c <= down(w))) = by(auto, s2, s3, s4, s5)
                sa = L.conjD1(s)
                sb = L.conjD2(s)
            v1: {w for w in a if c <= up(w)} in D = L.event_same(k1, sa)
            v2: {w for w in a if c <= down(w)} in D = L.event_same(k2, sb)
            v = L.conjI(k, L.conjI(v1, v2))
        vv: implies(0 < c, (({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D)) & (({w for w in a if c <= up(w)} in D) & ({w for w in a if c <= down(w)} in D))) = v
        w1: implies(0 < c, ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D)) = by(auto, vv)
        w2: implies(0 < c, {w for w in a if c <= up(w)} in D) = by(auto, vv)
        w3: implies(0 < c, {w for w in a if c <= down(w)} in D) = by(auto, vv)
    lx: level_sets(D, X) = by(L.level_sets_def, w1)
    for w in a:
        e0: X(w) == U(w) - V(w) = e
        u0: 0 <= U(w) = pu
        v0: 0 <= V(w) = pv
        b: (0 <= up(w) and 0 <= down(w)) and X(w) == up(w) - down(w) = L.part_bounds
        b1: 0 <= up(w) = L.conjD1(L.conjD1(b))
        b2: 0 <= down(w) = L.conjD2(L.conjD1(b))
        b3: X(w) == up(w) - down(w) = L.conjD2(b)
        c5: up(w) <= U(w) and down(w) <= V(w) = L.part_least(e0, u0, v0)
        c1: up(w) <= U(w) = L.conjD1(c5)
        c2: down(w) <= V(w) = L.conjD2(c5)
        d: up(w) + V(w) == down(w) + U(w) = linarith(b3, e0)
    p1, ep0 = choose(lint_pos_below(h, eu, b1, c1))
    q1, eq0 = choose(lint_pos_below(h, ev, b2, c2))
    ep = L.conjD1(ep0)
    eq = L.conjD1(eq0)
    s1: expect_pos(D, m, lambda w: up(w) + V(w), p1 + q) = lint_pos_add(h, b1, pv, w2, lv, ep, ev)
    s2: expect_pos(D, m, lambda w: down(w) + U(w), q1 + p) = lint_pos_add(h, b2, pu, w3, lu, eq, eu)
    rf: p1 + q == p1 + q = L.eq_refl
    s3: expect_pos(D, m, lambda w: down(w) + U(w), p1 + q) = L.expect_pos_same(s1, d, rf)
    t: p1 + q == q1 + p = L.expect_pos_unique(s3, s2)
    val: p - q == p1 - q1 = linarith(t)
    c6: expect_pos(D, m, lambda w: up(w), p1) and (expect_pos(D, m, lambda w: down(w), q1) and p - q == p1 - q1) = L.conjI(ep, L.conjI(eq, val))
    z1: any(expect_pos(D, m, lambda w: up(w), p1) and (expect_pos(D, m, lambda w: down(w), j) and p - q == p1 - j) for j in real) = by(c6, witness=q1)
    z2: any(any(expect_pos(D, m, lambda w: up(w), i) and (expect_pos(D, m, lambda w: down(w), j) and p - q == i - j) for j in real) for i in real) = by(z1, witness=p1)
    return by(L.has_lebesgue_integral_def, L.conjI(h, L.conjI(lx, z2)))

@theorem(theory='measures')
def measure_level_parts(D: Set[Set[a]], X: Fn[a, real], c: real):
    l, c0 = given(level_sets(D, X), 0 < c)
    show(({w for w in a if c <= (X(w) if 0 <= X(w) else 0)} in D) & ({w for w in a if c <= (0 if 0 <= X(w) else -X(w))} in D))

    def up(w):
        return X(w) if 0 <= X(w) else 0

    def down(w):
        return 0 if 0 <= X(w) else -X(w)

    d = L.level_sets_def(l)
    k: ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D) = by(d, c0)
    for w in a:
        if 0 <= X(w):
            t: 0 <= X(w)
            t1: up(w) == X(w) = L.if_P1(t)
            t2: down(w) == 0 = L.if_P1(t)
            if c <= X(w):
                s1: c <= X(w)
                s2: c <= up(w) = linarith(s1, t1)
            if c <= up(w):
                s1: c <= up(w)
                s3: c <= X(w) = linarith(s1, t1)
            s4: ~(X(w) <= -c) = linarith(t, c0)
            s5: ~(c <= down(w)) = linarith(t2, c0)
            s: ((c <= X(w)) == (c <= up(w))) & ((X(w) <= -c) == (c <= down(w))) = by(auto, s2, s3, s4, s5)
        else:
            t: ~(0 <= X(w))
            t1: up(w) == 0 = L.if_not_P1(t)
            t2: down(w) == -X(w) = L.if_not_P1(t)
            if X(w) <= -c:
                s1: X(w) <= -c
                s2: c <= down(w) = linarith(s1, t2)
            if c <= down(w):
                s1: c <= down(w)
                s3: X(w) <= -c = linarith(s1, t2)
            s4: ~(c <= X(w)) = linarith(t, c0)
            s5: ~(c <= up(w)) = linarith(t1, c0)
            s: ((c <= X(w)) == (c <= up(w))) & ((X(w) <= -c) == (c <= down(w))) = by(auto, s2, s3, s4, s5)
        sa = L.conjD1(s)
        sb = L.conjD2(s)
    v1: {w for w in a if c <= up(w)} in D = L.event_same(L.conjD1(k), sa)
    v2: {w for w in a if c <= down(w)} in D = L.event_same(L.conjD2(k), sb)
    return L.conjI(v1, v2)

@theorem(theory='measures')
def lint_parts(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    h = given(has_lebesgue_integral(D, m, X, r))
    show(any(any(any(any(((all(0 <= U(w) for w in a)) & (all(0 <= V(w) for w in a))) & (((all(implies(0 < c, {w for w in a if c <= U(w)} in D) for c in real)) & (all(implies(0 < c, {w for w in a if c <= V(w)} in D) for c in real))) & (((expect_pos(D, m, U, p)) & (expect_pos(D, m, V, q))) & ((r == p - q) & (all((X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) for w in a))))) for q in real) for p in real) for V in funs) for U in funs))

    def up(w):
        return X(w) if 0 <= X(w) else 0

    def down(w):
        return 0 if 0 <= X(w) else -X(w)

    d = L.has_lebesgue_integral_def(h)
    l = L.conjD1(L.conjD2(d))
    p, d1 = choose(L.conjD2(L.conjD2(d)))
    q, d2 = choose(d1)
    for c in real:
        if 0 < c:
            c0: 0 < c
            k1: {w for w in a if c <= up(w)} in D = L.conjD1(measure_level_parts(l, c0))
        k1a: implies(0 < c, {w for w in a if c <= up(w)} in D) = k1
        if 0 < c:
            c0: 0 < c
            k2: {w for w in a if c <= down(w)} in D = L.conjD2(measure_level_parts(l, c0))
    for w in a:
        b: (0 <= up(w) and 0 <= down(w)) and X(w) == up(w) - down(w) = L.part_bounds
        b1: 0 <= up(w) = L.conjD1(L.conjD1(b))
        b2: 0 <= down(w) = L.conjD2(L.conjD1(b))
        b3: X(w) == up(w) - down(w) = L.conjD2(b)
        if 0 <= X(w):
            t: 0 <= X(w)
            t1: up(w) == X(w) = L.if_P1(t)
            t2: down(w) == 0 = L.if_P1(t)
            t3: abs(X(w)) == X(w) = by(arith, t)
            b4: abs(X(w)) == up(w) + down(w) = linarith(t1, t2, t3)
        else:
            t: ~(0 <= X(w))
            t1: up(w) == 0 = L.if_not_P1(t)
            t2: down(w) == -X(w) = L.if_not_P1(t)
            t3: abs(X(w)) == -X(w) = by(arith, t)
            b4: abs(X(w)) == up(w) + down(w) = linarith(t1, t2, t3)
        b5 = L.conjI(b3, b4)
    g = L.conjI(L.conjI(b1, b2), L.conjI(L.conjI(k1a, k2), L.conjI(L.conjI(L.conjD1(d2), L.conjD1(L.conjD2(d2))), L.conjI(L.conjD2(L.conjD2(d2)), b5))))
    g1: any(((all(0 <= up(w) for w in a)) & (all(0 <= down(w) for w in a))) & (((all(implies(0 < c, {w for w in a if c <= up(w)} in D) for c in real)) & (all(implies(0 < c, {w for w in a if c <= down(w)} in D) for c in real))) & (((expect_pos(D, m, up, p)) & (expect_pos(D, m, down, y))) & ((r == p - y) & (all((X(w) == up(w) - down(w)) & (abs(X(w)) == up(w) + down(w)) for w in a))))) for y in real) = by(g, witness=q)
    g2: any(any(((all(0 <= up(w) for w in a)) & (all(0 <= down(w) for w in a))) & (((all(implies(0 < c, {w for w in a if c <= up(w)} in D) for c in real)) & (all(implies(0 < c, {w for w in a if c <= down(w)} in D) for c in real))) & (((expect_pos(D, m, up, x)) & (expect_pos(D, m, down, y))) & ((r == x - y) & (all((X(w) == up(w) - down(w)) & (abs(X(w)) == up(w) + down(w)) for w in a))))) for y in real) for x in real) = by(g1, witness=p)
    g3: any(any(any(((all(0 <= up(w) for w in a)) & (all(0 <= V(w) for w in a))) & (((all(implies(0 < c, {w for w in a if c <= up(w)} in D) for c in real)) & (all(implies(0 < c, {w for w in a if c <= V(w)} in D) for c in real))) & (((expect_pos(D, m, up, x)) & (expect_pos(D, m, V, y))) & ((r == x - y) & (all((X(w) == up(w) - V(w)) & (abs(X(w)) == up(w) + V(w)) for w in a))))) for y in real) for x in real) for V in funs) = by(g2, witness=lambda w: down(w))
    return by(g3, witness=lambda w: up(w))

@theorem(theory='measures')
def lint_measure(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    h = given(has_lebesgue_integral(D, m, X, r))
    show(is_measure(D, m))
    return L.conjD1(L.has_lebesgue_integral_def(h))

@theorem(theory='measures')
def lebesgue_integral_unique(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, s: real):
    h, k = given(has_lebesgue_integral(D, m, X, r), has_lebesgue_integral(D, m, X, s))
    show(r == s)
    p1, a1 = choose(L.conjD2(L.conjD2(L.has_lebesgue_integral_def(h))))
    q1, a2 = choose(a1)
    p2, b1 = choose(L.conjD2(L.conjD2(L.has_lebesgue_integral_def(k))))
    q2, b2 = choose(b1)
    e1: p1 == p2 = L.expect_pos_unique(L.conjD1(a2), L.conjD1(b2))
    e2: q1 == q2 = L.expect_pos_unique(L.conjD1(L.conjD2(a2)), L.conjD1(L.conjD2(b2)))
    return linarith(e1, e2, L.conjD2(L.conjD2(a2)), L.conjD2(L.conjD2(b2)))

@theorem(theory='measures')
def lebesgue_integral_eq(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    h = given(has_lebesgue_integral(D, m, X, r))
    show(lebesgue_integral(D, m, X) == r)
    for t in real:
        if has_lebesgue_integral(D, m, X, t):
            y: has_lebesgue_integral(D, m, X, t)
            u: t == r = lebesgue_integral_unique(y, h)
    k: The(lambda t: has_lebesgue_integral(D, m, X, t)) == r = L.the_equality(h, u)
    return by(L.lebesgue_integral_def, k)

@theorem(theory='measures')
def lint_same(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    h, e, f = given(has_lebesgue_integral(D, m, X, r), all(X(w) == Y(w) for w in a), r == s)
    show(has_lebesgue_integral(D, m, Y, s))
    q: X == Y = L.extension(e)
    return by(q, f, h)

@theorem(theory='measures')
def lint_pos(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], p: real):
    h, px, lx, e = given(is_measure(D, m), all(0 <= X(w) for w in a), all(implies(0 < c, {w for w in a if c <= X(w)} in D) for c in real), expect_pos(D, m, X, p))
    show(has_lebesgue_integral(D, m, X, p))
    z = measure_zero_simple(h)
    for w in a:
        z1: 0 <= real(0) = linarith
        z3: X(w) == X(w) - real(0) = ring
    for Z in funs:
        for s in real:
            if simple_var(D, m, Z, s) & all(Z(w) <= real(0) for w in a):
                y: simple_var(D, m, Z, s) & all(Z(w) <= real(0) for w in a)
                E, hE = choose(measure_simple_to_cut(h, L.conjD1(y)))
                eE = L.conjD1(hE)
                i1 = L.conjD1(L.conjD2(hE))
                i2 = L.conjD2(L.conjD2(hE))
                if m(E) == 0:
                    o: m(E) == 0
                    o1: s == 0 = by(i1, o)
                    up: s <= 0 = linarith(o1)
                else:
                    o: ~(m(E) == 0)
                    o1: 0 <= m(E) = measure_nonneg(h, eE)
                    o2: 0 < m(E) = by(arith, o, o1)
                    z4: simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s) = by(i2, o2)
                    sp = measure_cut_space(h, eE, o2)
                    z5: simple_var(cut_sets(D, E), cut_prob(m, E), lambda w: real(0), 0) = L.simple_const(sp, L.real_le_refl(0))
                    y2 = L.conjD2(y)
                    for w in a:
                        y3: Z(w) <= real(0) = y2
                        y4: Z(w) <= real(0) + real(0) = linarith(y3)
                    t1: 1 / m(E) * s <= 0 + real(0) = L.simple_le(sp, z4, z5, y4)
                    t2: m(E) * (1 / m(E) * s) <= m(E) * (0 + real(0)) = L.real_le_lmul(o1, t1)
                    k1: 1 / m(E) * m(E) == 1 = L.real_div_rmul(o)
                    t3: m(E) * (1 / m(E) * s) == 1 / m(E) * m(E) * s == 1 * s == s = by(ring, k1, ring)
                    t4: m(E) * (0 + real(0)) == 0 = ring
                    up: s <= 0 = linarith(t2, t3, t4)
    for b in real:
        if all(implies(simple_var(D, m, Z, s) & all(Z(w) <= real(0) for w in a), s <= b) for Z in funs for s in real):
            hb: all(implies(simple_var(D, m, Z, s) & all(Z(w) <= real(0) for w in a), s <= b) for Z in funs for s in real)
            c7 = L.conjI(z, L.real_le_refl(real(0)))
            for w in a:
                r0: real(0) <= real(0) = linarith
            c8 = L.conjI(z, r0)
            low: 0 <= b = by(hb, c8)
    ez: expect_pos(D, m, lambda w: real(0), 0) = lint_pos_intro(up, low)
    for c in real:
        if 0 < c:
            c0: 0 < c
            for w in a:
                n: ~(c <= real(0)) = linarith(c0)
                n1: ~(w in Set[a]()) = L.member_empty
                n2: (w in {w for w in a if c <= real(0)}) == (c <= real(0)) = L.member_collect
                n3: (w in Set[a]()) == (w in {w for w in a if c <= real(0)}) = by(auto, n, n1, n2)
            lz: {w for w in a if c <= real(0)} in D = L.conjD1(measure_eq(L.conjD1(measure_empty(h)), n3, m=m))
    f: has_lebesgue_integral(D, m, X, p - 0) = lebesgue_integral_difference(h, px, z1, lx, lz, e, ez, z3)
    f1: p - 0 == p = ring
    for w in a:
        rf: X(w) == X(w) = L.eq_refl
    return lint_same(f, rf, f1)

@theorem(theory='measures')
def lebesgue_integral_add(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    hx, hy = given(has_lebesgue_integral(D, m, X, r), has_lebesgue_integral(D, m, Y, s))
    show(has_lebesgue_integral(D, m, lambda w: X(w) + Y(w), r + s))
    h = lint_measure(hx)
    U, u1 = choose(lint_parts(hx))
    V, u2 = choose(u1)
    p, u3 = choose(u2)
    q, u4 = choose(u3)
    u = L.conjI(L.conjD1(u4), L.conjD2(u4))
    U2, v1 = choose(lint_parts(hy))
    V2, v2 = choose(v1)
    p2, v3 = choose(v2)
    q2, v4 = choose(v3)
    v = L.conjI(L.conjD1(v4), L.conjD2(v4))
    a1 = L.conjD1(L.conjD1(u))
    a2 = L.conjD2(L.conjD1(u))
    b1 = L.conjD1(L.conjD1(v))
    b2 = L.conjD2(L.conjD1(v))
    la1 = L.conjD1(L.conjD1(L.conjD2(u)))
    la2 = L.conjD2(L.conjD1(L.conjD2(u)))
    lb1 = L.conjD1(L.conjD1(L.conjD2(v)))
    lb2 = L.conjD2(L.conjD1(L.conjD2(v)))
    ea = L.conjD1(L.conjD2(L.conjD2(u)))
    eb = L.conjD1(L.conjD2(L.conjD2(v)))
    fa = L.conjD2(L.conjD2(L.conjD2(u)))
    fb = L.conjD2(L.conjD2(L.conjD2(v)))
    s1 = lint_pos_add(h, a1, b1, la1, lb1, L.conjD1(ea), L.conjD1(eb))
    s2 = lint_pos_add(h, a2, b2, la2, lb2, L.conjD2(ea), L.conjD2(eb))
    ga = L.conjD2(fa)
    gb = L.conjD2(fb)
    for w in a:
        x1: 0 <= U(w) = a1
        x2: 0 <= V(w) = a2
        x3: 0 <= U2(w) = b1
        x4: 0 <= V2(w) = b2
        x5: 0 <= U(w) + U2(w) = linarith(x1, x3)
        x6: 0 <= V(w) + V2(w) = linarith(x2, x4)
        x7: (X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) = ga
        x8: (Y(w) == U2(w) - V2(w)) & (abs(Y(w)) == U2(w) + V2(w)) = gb
        x9: X(w) + Y(w) == U(w) + U2(w) - (V(w) + V2(w)) = linarith(L.conjD1(x7), L.conjD1(x8))
    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: {w for w in a if c <= U(w) + U2(w)} in D = lint_lev_add(h, a1, b1, la1, lb1, c0)
        l1a: implies(0 < c, {w for w in a if c <= U(w) + U2(w)} in D) = l1
        if 0 < c:
            c0: 0 < c
            l2: {w for w in a if c <= V(w) + V2(w)} in D = lint_lev_add(h, a2, b2, la2, lb2, c0)
    f = lebesgue_integral_difference(h, x5, x6, l1a, l2, s1, s2, x9, X=lambda w: X(w) + Y(w))
    f1: p + p2 - (q + q2) == r + s = linarith(L.conjD1(fa), L.conjD1(fb))
    for w in a:
        rf: X(w) + Y(w) == X(w) + Y(w) = L.eq_refl
    return lint_same(f, rf, f1)

@theorem(theory='measures')
def lebesgue_integral_abs(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    hx = given(has_lebesgue_integral(D, m, X, r))
    show(any(has_lebesgue_integral(D, m, lambda w: abs(X(w)), s) & (abs(r) <= s) for s in real))
    h = lint_measure(hx)
    U, u1 = choose(lint_parts(hx))
    V, u2 = choose(u1)
    p, u3 = choose(u2)
    q, u4 = choose(u3)
    u = L.conjI(L.conjD1(u4), L.conjD2(u4))
    a1 = L.conjD1(L.conjD1(u))
    a2 = L.conjD2(L.conjD1(u))
    la1 = L.conjD1(L.conjD1(L.conjD2(u)))
    la2 = L.conjD2(L.conjD1(L.conjD2(u)))
    ea = L.conjD1(L.conjD2(L.conjD2(u)))
    fa = L.conjD2(L.conjD2(L.conjD2(u)))
    s1 = lint_pos_add(h, a1, a2, la1, la2, L.conjD1(ea), L.conjD2(ea))
    ga = L.conjD2(fa)
    for w in a:
        x1: 0 <= U(w) = a1
        x2: 0 <= V(w) = a2
        x5: 0 <= U(w) + V(w) = linarith(x1, x2)
        x7: (X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) = ga
        x8: U(w) + V(w) == abs(X(w)) = linarith(L.conjD2(x7))
    for c in real:
        if 0 < c:
            c0: 0 < c
            l1: {w for w in a if c <= U(w) + V(w)} in D = lint_lev_add(h, a1, a2, la1, la2, c0)
    f = lint_pos(h, x5, l1, s1)
    rf: p + q == p + q = L.eq_refl
    f2: has_lebesgue_integral(D, m, lambda w: abs(X(w)), p + q) = lint_same(f, x8, rf)
    p0: 0 <= p = measure_pos_nonneg(h, L.conjD1(ea), a1)
    q0: 0 <= q = measure_pos_nonneg(h, L.conjD2(ea), a2)
    rr = L.conjD1(fa)
    b: abs(r) <= p + q = by(arith, rr, p0, q0)
    return by(L.conjI(f2, b), witness=p + q)

@theorem(theory='measures')
def lebesgue_integral_neg(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    hx = given(has_lebesgue_integral(D, m, X, r))
    show(has_lebesgue_integral(D, m, lambda w: -X(w), -r))
    h = lint_measure(hx)
    U, u1 = choose(lint_parts(hx))
    V, u2 = choose(u1)
    p, u3 = choose(u2)
    q, u4 = choose(u3)
    u = L.conjI(L.conjD1(u4), L.conjD2(u4))
    a1 = L.conjD1(L.conjD1(u))
    a2 = L.conjD2(L.conjD1(u))
    la1 = L.conjD1(L.conjD1(L.conjD2(u)))
    la2 = L.conjD2(L.conjD1(L.conjD2(u)))
    ea = L.conjD1(L.conjD2(L.conjD2(u)))
    fa = L.conjD2(L.conjD2(L.conjD2(u)))
    ga = L.conjD2(fa)
    for w in a:
        x7: (X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) = ga
        x8: -X(w) == V(w) - U(w) = linarith(L.conjD1(x7))
    f = lebesgue_integral_difference(h, a2, a1, la2, la1, L.conjD2(ea), L.conjD1(ea), x8, X=lambda w: -X(w))
    f1: q - p == -r = linarith(L.conjD1(fa))
    for w in a:
        rf: -X(w) == -X(w) = L.eq_refl
    return lint_same(f, rf, f1)

@theorem(theory='measures')
def has_expect_lebesgue(M: Set[Set[a]], P: "'a set ⇒ real", X: Fn[a, real], r: real):
    show(has_expect(M, P, X, r) == (has_lebesgue_integral(M, P, X, r) & ((Set[a].univ in M) & (P(Set[a].univ) == 1))))
    if has_expect(M, P, X, r):
        h: has_expect(M, P, X, r)
        d = L.has_expect_def(h)
        sp = L.conjD1(d)
        sg = L.prob_space_sigma(sp)
        rv = L.conjD1(L.conjD2(d))
        k = is_measure_prob_space(sp)
        for c in real:
            if 0 < c:
                c0: 0 < c
                l1: {w for w in a if c <= X(w)} in M = L.rv_ge(sg, rv)
                l2: {w for w in a if X(w) <= -c} in M = L.rv_le(rv)
                l = L.conjI(l1, l2)
        lx: level_sets(M, X) = by(L.level_sets_def, l)
        r1: has_lebesgue_integral(M, P, X, r) = by(L.has_lebesgue_integral_def, L.conjI(L.conjD1(L.conjD1(k)), L.conjI(lx, L.conjD2(L.conjD2(d)))))
        one = L.conjI(r1, L.conjI(L.conjD2(L.conjD1(k)), L.conjD2(k)))
    if has_lebesgue_integral(M, P, X, r) & ((Set[a].univ in M) & (P(Set[a].univ) == 1)):
        h: has_lebesgue_integral(M, P, X, r) & ((Set[a].univ in M) & (P(Set[a].univ) == 1))
        d = L.has_lebesgue_integral_def(L.conjD1(h))
        sp = prob_space_of_is_measure(L.conjD1(d), L.conjD1(L.conjD2(h)), L.conjD2(L.conjD2(h)))
        sg = L.prob_space_sigma(sp)
        U, u1 = choose(lint_parts(L.conjD1(h)))
        V, u2 = choose(u1)
        p, u3 = choose(u2)
        q, u4 = choose(u3)
        u = L.conjI(L.conjD1(u4), L.conjD2(u4))
        a1 = L.conjD1(L.conjD1(u))
        a2 = L.conjD2(L.conjD1(u))
        la1 = L.conjD1(L.conjD1(L.conjD2(u)))
        la2 = L.conjD2(L.conjD1(L.conjD2(u)))
        fa = L.conjD2(L.conjD2(L.conjD2(u)))
        ea = L.conjD1(L.conjD2(L.conjD2(u)))
        ga = L.conjD2(fa)
        for A in sets:
            for w in a:
                t1: (w in A & Set[a].univ) == ((w in A) & (w in Set[a].univ)) = L.member_inter_iff
                t2: w in Set[a].univ = L.member_univ
                t3: (w in A & Set[a].univ) == (w in A) = by(auto, t1, t2)
            t: A & Set[a].univ == A = L.member_ext(t3)
            c1: (A in cut_sets(M, Set[a].univ)) == (A & Set[a].univ in M) = measure_cut_in
            c2: (A in cut_sets(M, Set[a].univ)) == (A in M) = by(t, c1)
        e1: cut_sets(M, Set[a].univ) == M = L.member_ext(c2)
        r1a = measure_cut_rv(L.conjD1(d), L.conjD1(L.conjD2(h)), a1, la1)
        r2a = measure_cut_rv(L.conjD1(d), L.conjD1(L.conjD2(h)), a2, la2)
        r1: random_var(M, U) = by(e1, r1a)
        r2: random_var(M, V) = by(e1, r2a)
        for w in a:
            x7: (X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) = ga
            x8: X(w) == U(w) - V(w) = L.conjD1(x7)
        f: has_expect(M, P, X, p - q) = L.expect_difference(sp, r1, r2, a1, a2, L.conjD1(ea), L.conjD2(ea), x8)
        f1: p - q == r = linarith(L.conjD1(fa))
        two: has_expect(M, P, X, r) = by(f1, f)
    return by(auto, one, two)

@theorem(theory='measures')
def lint_pos_scale(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], p: real, c: real):
    e, c0 = given(expect_pos(D, m, X, p), 0 < c)
    show(expect_pos(D, m, lambda w: c * X(w), c * p))
    k0: 0 < 1 / c = L.real_lt_div(c0)
    k1: 0 <= 1 / c = linarith(k0)
    c1: 0 <= c = linarith(c0)
    nz: ~(c == 0) = linarith(c0)
    k2: 1 / c * c == 1 = L.real_div_rmul(nz)
    for Z in funs:
        for s in real:
            if simple_var(D, m, Z, s) & all(Z(w) <= c * X(w) for w in a):
                y: simple_var(D, m, Z, s) & all(Z(w) <= c * X(w) for w in a)
                z = L.simple_scale(L.conjD1(y), k1)
                y2 = L.conjD2(y)
                for w in a:
                    z1: 1 / c * Z(w) <= 1 / c * (c * X(w)) = L.real_le_lmul(k1, y2(w))
                    z2: 1 / c * (c * X(w)) == 1 / c * c * X(w) == 1 * X(w) = by(ring, k2)
                    z3: 1 / c * Z(w) <= X(w) = linarith(z1, z2)
                g: 1 / c * s <= p = L.expect_pos_ge(e, z, z3)
                g1: c * (1 / c * s) <= c * p = L.real_le_lmul(c1, g)
                g2: c * (1 / c * s) == 1 / c * c * s == 1 * s = by(ring, k2)
                up: s <= c * p = linarith(g1, g2)
    for b in real:
        if all(implies(simple_var(D, m, Z, s) & all(Z(w) <= c * X(w) for w in a), s <= b) for Z in funs for s in real):
            hb: all(implies(simple_var(D, m, Z, s) & all(Z(w) <= c * X(w) for w in a), s <= b) for Z in funs for s in real)
            for Z in funs:
                for s in real:
                    if simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a):
                        y: simple_var(D, m, Z, s) & all(Z(w) <= X(w) for w in a)
                        z = L.simple_scale(L.conjD1(y), c1)
                        y2 = L.conjD2(y)
                        for w in a:
                            z1: c * Z(w) <= c * X(w) = L.real_le_lmul(c1, y2(w))
                        zz = L.conjI(z, z1)
                        g: c * s <= b = by(hb, zz)
                        g1: 1 / c * (c * s) <= 1 / c * b = L.real_le_lmul(k1, g)
                        g2: 1 / c * (c * s) == 1 / c * c * s == 1 * s = by(ring, k2)
                        g3: s <= 1 / c * b = linarith(g1, g2)
            g4: p <= 1 / c * b = L.expect_pos_least(e, g3)
            g5: c * p <= c * (1 / c * b) = L.real_le_lmul(c1, g4)
            g6: c * (1 / c * b) == 1 / c * c * b == 1 * b = by(ring, k2)
            low: c * p <= b = linarith(g5, g6)
    return lint_pos_intro(up, low)

@theorem(theory='measures')
def lint_lev_scale(D: Set[Set[a]], X: Fn[a, real], c: real, k: real):
    l, c0, k0 = given(all(implies(0 < k, {w for w in a if k <= X(w)} in D) for k in real), 0 < c, 0 < k)
    show({w for w in a if k <= c * X(w)} in D)
    i: 0 < 1 / c = L.real_lt_div(c0)
    i0: 0 <= 1 / c = linarith(i)
    c1: 0 <= c = linarith(c0)
    nz: ~(c == 0) = linarith(c0)
    k2: 1 / c * c == 1 = L.real_div_rmul(nz)
    p: 0 < 1 / c * k = L.real_lt_mul(i, k0)
    e: {w for w in a if 1 / c * k <= X(w)} in D = by(l, p)
    for w in a:
        if 1 / c * k <= X(w):
            y: 1 / c * k <= X(w)
            y1: c * (1 / c * k) <= c * X(w) = L.real_le_lmul(c1, y)
            y2: c * (1 / c * k) == 1 / c * c * k == 1 * k = by(ring, k2)
            one: k <= c * X(w) = linarith(y1, y2)
        if k <= c * X(w):
            y: k <= c * X(w)
            y1: 1 / c * k <= 1 / c * (c * X(w)) = L.real_le_lmul(i0, y)
            y2: 1 / c * (c * X(w)) == 1 / c * c * X(w) == 1 * X(w) = by(ring, k2)
            two: 1 / c * k <= X(w) = linarith(y1, y2)
        q: (1 / c * k <= X(w)) == (k <= c * X(w)) = by(auto, one, two)
    return L.event_same(e, q)

@theorem(theory='measures')
def lint_scale_pos(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, c: real):
    hx, c0 = given(has_lebesgue_integral(D, m, X, r), 0 < c)
    show(has_lebesgue_integral(D, m, lambda w: c * X(w), c * r))
    h = lint_measure(hx)
    c1: 0 <= c = linarith(c0)
    U, u1 = choose(lint_parts(hx))
    V, u2 = choose(u1)
    p, u3 = choose(u2)
    q, u4 = choose(u3)
    u = L.conjI(L.conjD1(u4), L.conjD2(u4))
    a1 = L.conjD1(L.conjD1(u))
    a2 = L.conjD2(L.conjD1(u))
    la1 = L.conjD1(L.conjD1(L.conjD2(u)))
    la2 = L.conjD2(L.conjD1(L.conjD2(u)))
    ea = L.conjD1(L.conjD2(L.conjD2(u)))
    fa = L.conjD2(L.conjD2(L.conjD2(u)))
    ga = L.conjD2(fa)
    for k in real:
        if 0 < k:
            k0: 0 < k
            l1: {w for w in a if k <= c * U(w)} in D = lint_lev_scale(la1, c0, k0)
        l1a: implies(0 < k, {w for w in a if k <= c * U(w)} in D) = l1
        if 0 < k:
            k0: 0 < k
            l2: {w for w in a if k <= c * V(w)} in D = lint_lev_scale(la2, c0, k0)
    for w in a:
        x1: 0 <= c * U(w) = L.real_le_mul(c1, a1(w))
        x2: 0 <= c * V(w) = L.real_le_mul(c1, a2(w))
        x7: (X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) = ga
        x9 = L.conjD1(x7)
        x8: c * X(w) == c * (U(w) - V(w)) == c * U(w) - c * V(w) = by(x9, ring)
    e1 = lint_pos_scale(L.conjD1(ea), c0)
    e2 = lint_pos_scale(L.conjD2(ea), c0)
    f = lebesgue_integral_difference(h, x1, x2, l1a, l2, e1, e2, x8, X=lambda w: c * X(w))
    rr = L.conjD1(fa)
    f1: c * r == c * (p - q) == c * p - c * q = by(rr, ring)
    f2: c * p - c * q == c * r = linarith(f1)
    for w in a:
        rf: c * X(w) == c * X(w) = L.eq_refl
    return lint_same(f, rf, f2)

@theorem(theory='measures')
def lebesgue_integral_scale(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, c: real):
    hx = given(has_lebesgue_integral(D, m, X, r))
    show(has_lebesgue_integral(D, m, lambda w: c * X(w), c * r))
    hn = lebesgue_integral_neg(hx)
    if 0 < c:
        c0: 0 < c
        g = lint_scale_pos(hx, c0)
    else:
        n: ~(0 < c)
        if c == 0:
            z: c == 0
            s = lebesgue_integral_add(hx, hn)
            for w in a:
                e: X(w) + -X(w) == 0 = ring
                e1: c * X(w) == 0 * X(w) == 0 = by(z, ring)
                e2: X(w) + -X(w) == c * X(w) = linarith(e, e1)
            f1: c * r == 0 * r == 0 = by(z, ring)
            f2: r + -r == c * r = linarith(f1)
            g: has_lebesgue_integral(D, m, lambda w: c * X(w), c * r) = lint_same(s, e2, f2)
        else:
            z: ~(c == 0)
            c0: 0 < -c = linarith(n, z)
            s: has_lebesgue_integral(D, m, lambda w: -c * -X(w), -c * -r) = lint_scale_pos(hn, c0)
            for w in a:
                e2: -c * -X(w) == c * X(w) = ring
            f2: -c * -r == c * r = ring
            g: has_lebesgue_integral(D, m, lambda w: c * X(w), c * r) = lint_same(s, e2, f2)
    return g

@theorem(theory='measures')
def measure_real_in(A: Set[real]):
    show((A in real_measurable_sets) == real_measurable(A))
    e: (A in {A for A in rsets if real_measurable(A)}) == real_measurable(A) = L.member_collect
    return by(L.real_measurable_sets_def, e)

@theorem(theory='measures')
def measure_real_value(A: Set[real]):
    h = given(real_measurable(A))
    show(has_real_measure(A, real_measure(A)))
    e: real_measurable(A) == has_real_measure(A, real_measure(A)) = L.has_real_measure_mesure
    return by(auto, e, h)

@theorem(theory='measures')
def measure_real_parts(S: Fn[nat, Set[real]], n: nat):
    h, d = given(all(real_measurable(S(k)) for k in nat), all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real))
    show(has_real_measure({w for w in real if any((k < n) & (w in S(k)) for k in nat)}, psum(lambda k: real_measure(S(k)), n)))
    match n:
        case 0:
            for w in real:
                e1: (w in {w for w in real if any((k < 0) & (w in S(k)) for k in nat)}) == any((k < 0) & (w in S(k)) for k in nat) = L.member_collect
                if any((k < 0) & (w in S(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (w in S(k)) for k in nat))
                    b: False = linarith(L.conjD1(hk))
                e2: ~(w in Set[real]()) = L.member_empty
                e: (w in {w for w in real if any((k < 0) & (w in S(k)) for k in nat)}) == (w in Set[real]()) = by(auto, e1, e2, b)
            q: {w for w in real if any((k < 0) & (w in S(k)) for k in nat)} == Set[real]() = L.member_ext(e)
            p: psum(lambda k: real_measure(S(k)), 0) == 0 = L.psum_def_1
            z: has_real_measure(Set[real](), 0) = L.has_real_measure_empty
            r: has_real_measure({w for w in real if any((k < 0) & (w in S(k)) for k in nat)}, psum(lambda k: real_measure(S(k)), 0)) = by(q, p, z)
        case Suc(j):
            ih: has_real_measure({w for w in real if any((k < j) & (w in S(k)) for k in nat)}, psum(lambda k: real_measure(S(k)), j)) = measure_real_parts(S, j)
            h1: has_real_measure(S(j), real_measure(S(j))) = measure_real_value(h)
            for w in real:
                e1: (w in {w for w in real if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == any((k < Suc(j)) & (w in S(k)) for k in nat) = L.member_collect
                e2: (w in {w for w in real if any((k < j) & (w in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
                e3: any((k < Suc(j)) & (w in S(k)) for k in nat) == (any((k < j) & (w in S(k)) for k in nat) | (w in S(j))) = measure_ex_below_step(Q=lambda k: w in S(k))
                e: (w in {w for w in real if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in {w for w in real if any((k < j) & (w in S(k)) for k in nat)}) | (w in S(j))) = by(auto, e1, e2, e3)
                if any((k < j) & (w in S(k)) for k in nat) & (w in S(j)):
                    y: any((k < j) & (w in S(k)) for k in nat) & (w in S(j))
                    k, hk = choose(L.conjD1(y))
                    y1 = L.conjI(L.conjD2(hk), L.conjD2(y))
                    y2: k == j = by(d, y1)
                    y3: False = linarith(L.conjD1(hk), y2)
                g: ~((w in {w for w in real if any((k < j) & (w in S(k)) for k in nat)}) & (w in S(j))) = by(auto, e2, y3)
            s: psum(lambda k: real_measure(S(k)), Suc(j)) == psum(lambda k: real_measure(S(k)), j) + real_measure(S(j)) = L.psum_def_2
            r0: has_real_measure({w for w in real if any((k < Suc(j)) & (w in S(k)) for k in nat)}, psum(lambda k: real_measure(S(k)), j) + real_measure(S(j))) = L.measure_joined(ih, h1, e, g)
            r: has_real_measure({w for w in real if any((k < Suc(j)) & (w in S(k)) for k in nat)}, psum(lambda k: real_measure(S(k)), Suc(j))) = by(s, r0)

@theorem(theory='measures')
def measure_nested_union(T: Fn[nat, Set[real]]):
    show(Union({y for y in rsets if any(y == T(n) for n in nat)}) == {w for w in real if any(w in T(n) for n in nat)})
    for w in real:
        e1: (w in Union({y for y in rsets if any(y == T(n) for n in nat)})) == any((w in A) & (A in {y for y in rsets if any(y == T(n) for n in nat)}) for A in rsets) = L.member_Union
        for A in rsets:
            e2: (A in {y for y in rsets if any(y == T(n) for n in nat)}) == any(A == T(n) for n in nat) = L.member_collect
        e3: (w in {w for w in real if any(w in T(n) for n in nat)}) == any(w in T(n) for n in nat) = L.member_collect
        if any((w in A) & (A in {y for y in rsets if any(y == T(n) for n in nat)}) for A in rsets):
            A, hA = choose(any((w in A) & (A in {y for y in rsets if any(y == T(n) for n in nat)}) for A in rsets))
            x1: any(A == T(n) for n in nat) = by(auto, e2, hA)
            n, hn = choose(x1)
            x0 = L.conjD1(hA)
            x2: w in T(n) = by(hn, x0)
            one: any(w in T(n) for n in nat) = by(x2, witness=n)
        if any(w in T(n) for n in nat):
            n, hn = choose(any(w in T(n) for n in nat))
            y0: T(n) == T(n) = L.eq_refl
            y1: any(T(n) == T(k) for k in nat) = by(y0, witness=n)
            y2: T(n) in {y for y in rsets if any(y == T(n) for n in nat)} = by(auto, e2(T(n)), y1)
            two: any((w in A) & (A in {y for y in rsets if any(y == T(n) for n in nat)}) for A in rsets) = by(L.conjI(hn, y2), witness=T(n))
        e: (w in Union({y for y in rsets if any(y == T(n) for n in nat)})) == (w in {w for w in real if any(w in T(n) for n in nat)}) = by(auto, e1, e3, one, two)
    return L.member_ext(e)

@theorem(theory='measures')
def measure_nested_measure(T: Fn[nat, Set[real]], B: real):
    h, b, s = given(all(real_measurable(T(n)) for n in nat), all(real_measure(T(n)) <= B for n in nat), all(implies(w in T(n), w in T(Suc(n))) for n in nat for w in real))
    show(real_measurable({w for w in real if any(w in T(n) for n in nat)}) & seq_lim(lambda n: real_measure(T(n)), real_measure({w for w in real if any(w in T(n) for n in nat)})))
    for n in nat:
        for w in real:
            s1: implies(w in T(n), w in T(Suc(n))) = by(blast, s)
        s2: T(n) <= T(Suc(n)) = L.subsetI(s1)
    t = L.has_real_measure_nested_unions(h, b, s2)
    u = measure_nested_union(T)
    ta = L.conjD1(t)
    tb = L.conjD2(t)
    t0: real_measurable({w for w in real if any(w in T(n) for n in nat)}) = by(u, ta)
    t1: tendsto_real(lambda n: real_measure(T(n)), real_measure({w for w in real if any(w in T(n) for n in nat)}), sequentially) = by(u, tb)
    t2: all(implies(0 < e, any(all(implies(N <= n, abs(real_measure(T(n)) - real_measure({w for w in real if any(w in T(n) for n in nat)})) < e) for n in nat) for N in nat)) for e in real) = L.reallim_sequentially(t1)
    t3: seq_lim(lambda n: real_measure(T(n)), real_measure({w for w in real if any(w in T(n) for n in nat)})) = by(L.seq_lim_def, t2)
    return L.conjI(t0, t3)

@theorem(theory='measures')
def is_measure_real_measure():
    "Lebesgue measure on the line: the sets of finite measure, with the measure of the gauge integral."
    show(is_measure(real_measurable_sets, real_measure))
    e0: real_measurable(Set[real]()) = L.real_measurable_empty
    e: Set[real]() in real_measurable_sets = by(auto, measure_real_in(Set[real]()), e0)
    z: real_measure(Set[real]()) == 0 = L.real_measure_empty
    for A in rsets:
        if A in real_measurable_sets:
            x: A in real_measurable_sets
            x1: real_measurable(A) = by(auto, measure_real_in(A), x)
            n: 0 <= real_measure(A) = L.real_measure_pos_le(x1)
    for A in rsets:
        for B in rsets:
            if A in real_measurable_sets:
                x: A in real_measurable_sets
                if B in real_measurable_sets:
                    y: B in real_measurable_sets
                    x1: real_measurable(A) = by(auto, measure_real_in(A), x)
                    y1: real_measurable(B) = by(auto, measure_real_in(B), y)
                    y2: real_measurable(diff(A, B)) = L.real_measurable_diff(x1, y1)
                    y6: diff(A, B) in real_measurable_sets = by(auto, measure_real_in(diff(A, B)), y2)
                y7: implies(B in real_measurable_sets, diff(A, B) in real_measurable_sets) = auto
    for S in rseqs:
        if all(S(n) in real_measurable_sets for n in nat):
            s1: all(S(n) in real_measurable_sets for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real):
                s2: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real)
                if any(all(psum(lambda n: real_measure(S(n)), k) <= b for k in nat) for b in real):
                    b, hb = choose(any(all(psum(lambda n: real_measure(S(n)), k) <= b for k in nat) for b in real))

                    def T(n: nat):
                        return {w for w in real if any((k < n) & (w in S(k)) for k in nat)}

                    for n in nat:
                        s3: S(n) in real_measurable_sets = s1
                        s4: real_measurable(S(n)) = by(auto, measure_real_in(S(n)), s3)
                    for n in nat:
                        a0: has_real_measure(T(n), psum(lambda k: real_measure(S(k)), n)) = measure_real_parts(s4, s2)
                        a1: real_measurable(T(n)) = L.measured(a0)
                        a2: real_measure(T(n)) == psum(lambda k: real_measure(S(k)), n) = L.real_measure_unique(a0)
                        a3: psum(lambda k: real_measure(S(k)), n) <= b = hb
                        a4: real_measure(T(n)) <= b = linarith(a2, a3)
                        for w in real:
                            c1: (w in T(n)) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
                            c2: (w in T(Suc(n))) == any((k < Suc(n)) & (w in S(k)) for k in nat) = L.member_collect
                            c3: any((k < Suc(n)) & (w in S(k)) for k in nat) == (any((k < n) & (w in S(k)) for k in nat) | (w in S(n))) = measure_ex_below_step(Q=lambda k: w in S(k))
                            c4: implies(w in T(n), w in T(Suc(n))) = by(auto, c1, c2, c3)
                    t = measure_nested_measure(a1, a4, c4, T=T)
                    for w in real:
                        p1: (w in {w for w in real if any(w in T(n) for n in nat)}) == any(w in T(n) for n in nat) = L.member_collect
                        p2: (w in {w for w in real if any(w in S(k) for k in nat)}) == any(w in S(k) for k in nat) = L.member_collect
                        p3: any(w in T(n) for n in nat) == any(w in S(k) for k in nat) = L.some_before
                        p: (w in {w for w in real if any(w in T(n) for n in nat)}) == (w in {w for w in real if any(w in S(k) for k in nat)}) = by(auto, p1, p2, p3)
                    q: {w for w in real if any(w in T(n) for n in nat)} == {w for w in real if any(w in S(k) for k in nat)} = L.member_ext(p)
                    ta = L.conjD1(t)
                    tb = L.conjD2(t)
                    t0: real_measurable({w for w in real if any(w in S(k) for k in nat)}) = by(q, ta)
                    t1: {w for w in real if any(w in S(k) for k in nat)} in real_measurable_sets = by(auto, measure_real_in({w for w in real if any(w in S(k) for k in nat)}), t0)
                    t2: seq_lim(lambda n: real_measure(T(n)), real_measure({w for w in real if any(w in S(k) for k in nat)})) = by(q, tb)
                    t3: seq_lim(psum(lambda n: real_measure(S(n))), real_measure({w for w in real if any(w in S(n) for n in nat)})) = L.seq_lim_same(t2, a2)
                    t4 = L.conjI(t1, t3)
                t5: implies(any(all(psum(lambda n: real_measure(S(n)), k) <= b for k in nat) for b in real), ({w for w in real if any(w in S(n) for n in nat)} in real_measurable_sets) & seq_lim(psum(lambda n: real_measure(S(n))), real_measure({w for w in real if any(w in S(n) for n in nat)}))) = auto
            t6: implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real), implies(any(all(psum(lambda n: real_measure(S(n)), k) <= b for k in nat) for b in real), ({w for w in real if any(w in S(n) for n in nat)} in real_measurable_sets) & seq_lim(psum(lambda n: real_measure(S(n))), real_measure({w for w in real if any(w in S(n) for n in nat)})))) = auto
    r = L.conjI(e, L.conjI(z, L.conjI(n, L.conjI(y7, t6))))
    return by(L.is_measure_def, r)

@theorem(theory='measures')
def measure_indicator_gauge(A: Set[real], d: real):
    h = given(real_measurable(A))
    show(has_real_integral(lambda x: d if x in A else real(0), d * real_measure(A), Set[real].univ))
    a1 = measure_real_value(h)
    e: has_real_measure(A, real_measure(A)) == has_real_integral(lambda x: real(1) if x in A else real(0), real_measure(A), Set[real].univ) = L.has_real_measure
    a2: has_real_integral(lambda x: real(1) if x in A else real(0), real_measure(A), Set[real].univ) = by(auto, e, a1)
    a3: has_real_integral(lambda x: d * (real(1) if x in A else real(0)), d * real_measure(A), Set[real].univ) = L.has_real_integral_lmul(a2)
    for x in real:
        if x in A:
            y: x in A
            y1: (real(1) if x in A else real(0)) == 1 = L.if_P1(y)
            y2: (d if x in A else real(0)) == d = L.if_P1(y)
            y3: d * (real(1) if x in A else real(0)) == d * 1 == d == (d if x in A else real(0)) = by(y1, ring, y2)
        else:
            y: ~(x in A)
            y1: (real(1) if x in A else real(0)) == 0 = L.if_not_P1(y)
            y2: (d if x in A else real(0)) == 0 = L.if_not_P1(y)
            y3: d * (real(1) if x in A else real(0)) == d * 0 == 0 == (d if x in A else real(0)) = by(y1, ring, y2)
        y4: implies(x in Set[real].univ, d * (real(1) if x in A else real(0)) == (d if x in A else real(0))) = by(auto, y3)
    return L.has_real_integral_eq(y4, a3)

@theorem(theory='measures')
def measure_simple_gauge(Z: Fn[real, real], s: real):
    z = given(simple_var(real_measurable_sets, real_measure, Z, s))
    show(has_real_integral(Z, s, Set[real].univ))
    n, x1 = choose(L.simple_var_def(z))
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    for i in nat:
        a0: A(i) in real_measurable_sets = ea
        a1: real_measurable(A(i)) = by(auto, measure_real_in(A(i)), a0)
        a2: has_real_integral(lambda x: c(i) if x in A(i) else real(0), c(i) * real_measure(A(i)), Set[real].univ) = measure_indicator_gauge(a1)
    z0: has_real_integral(Fn[real, real](lambda x: real(0)), 0, Set[real].univ) = L.has_real_integral_0

    def g(i: nat, x: real):
        return c(i) if x in A(i) else real(0)

    k: has_real_integral(lambda x: psum(lambda i: c(i) if x in A(i) else real(0), n), psum(lambda i: c(i) * real_measure(A(i)), n), Set[real].univ) = L.psum_integral(a2, z0, f=g)
    for x in real:
        e0: Z(x) == psum(lambda i: c(i) if x in A(i) else real(0), n) = xv
        e1: psum(lambda i: c(i) if x in A(i) else real(0), n) == Z(x) = linarith(e0)
        e2: implies(x in Set[real].univ, psum(lambda i: c(i) if x in A(i) else real(0), n) == Z(x)) = by(auto, e1)
    k1: has_real_integral(Z, psum(lambda i: c(i) * real_measure(A(i)), n), Set[real].univ) = L.has_real_integral_eq(e2, k)
    return L.integral_value(k1, xs)

@theorem(theory='measures')
def measure_gauge_layers(E: Set[real], V: Fn[real, real], K: real, p: real, e: real):
    hE, pE, pv, bd, off, lv, ev, ep = given(E in real_measurable_sets, 0 < real_measure(E), all(0 <= V(x) for x in real), all(V(x) <= K for x in real), all(implies(~(x in E), V(x) == 0) for x in real), all(implies(0 < c, {w for w in real if c <= V(w)} in real_measurable_sets) for c in real), expect_pos(real_measurable_sets, real_measure, V, p), 0 < e)
    show(any(any(any(any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & (all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real) & (i <= p)))) for j in real) for i in real) for H in rfuns) for G in rfuns))
    h = is_measure_real_measure()
    d1: 0 < 2 * real_measure(E) = linarith(pE)
    dp: 0 < e / (2 * real_measure(E)) = L.real_lt_div(ep, d1)

    d = e / (2 * real_measure(E))

    nz: ~(2 * real_measure(E) == 0) = linarith(d1)
    d2: d * (2 * real_measure(E)) == e = L.real_div_rmul(nz)
    d3: d * (2 * real_measure(E)) == 2 * (d * real_measure(E)) = ring
    al: all(any(v < real(n) * d for n in nat) for v in real) = L.real_arch(dp)
    exN: any(K < real(n) * d for n in nat) = al
    N, big = choose(exN)
    sp = measure_cut_space(h, hE, pE)
    rv = measure_cut_rv(h, hE, pv, lv)
    Z, l1 = choose(L.layers(sp, rv, pv, dp, N=N))
    t, l2 = choose(l1)
    z = measure_cut_to_simple(h, hE, pE, L.conjD1(l2))
    g = measure_simple_gauge(z)
    k: real_measurable(E) = by(auto, measure_real_in(E), hE)
    k1: has_real_integral(lambda x: d if x in E else real(0), d * real_measure(E), Set[real].univ) = measure_indicator_gauge(k)
    f: has_real_integral(lambda x: (Z(x) if x in E else 0) + (d if x in E else real(0)), real_measure(E) * t + d * real_measure(E), Set[real].univ) = L.has_real_integral_add(g, k1)
    cx = L.conjD2(l2)
    dm: 0 < d * real_measure(E) = L.real_lt_mul(dp, pE)
    s: abs(real_measure(E) * t - (real_measure(E) * t + d * real_measure(E))) < e = by(arith, dm, d2, d3)
    for x in real:
        a0: 0 <= V(x) = pv
        a1: V(x) <= K = bd
        a2: (real(N) * d <= V(x) and Z(x) == real(N) * d) or (V(x) < real(N) * d and (Z(x) <= V(x) and V(x) <= Z(x) + d)) = cx
        if real(N) * d <= V(x) and Z(x) == real(N) * d:
            b: real(N) * d <= V(x) and Z(x) == real(N) * d
            b1: False = linarith(L.conjD1(b), a1, big)
        a3: V(x) < real(N) * d and (Z(x) <= V(x) and V(x) <= Z(x) + d) = by(auto, a2, b1)
        a4 = L.conjD1(L.conjD2(a3))
        a5 = L.conjD2(L.conjD2(a3))
        if x in E:
            y: x in E
            y1: (Z(x) if x in E else 0) == Z(x) = L.if_P1(y)
            y2: (d if x in E else real(0)) == d = L.if_P1(y)
            y3: (Z(x) if x in E else 0) <= V(x) = linarith(y1, a4)
            y4: V(x) <= (Z(x) if x in E else 0) + (d if x in E else real(0)) = linarith(y1, y2, a5)
            y5 = L.conjI(y3, y4)
        else:
            y: ~(x in E)
            y0: V(x) == 0 = by(off, y)
            y1: (Z(x) if x in E else 0) == 0 = L.if_not_P1(y)
            y2: (d if x in E else real(0)) == 0 = L.if_not_P1(y)
            y3: (Z(x) if x in E else 0) <= V(x) = linarith(y1, y0)
            y4: V(x) <= (Z(x) if x in E else 0) + (d if x in E else real(0)) = linarith(y1, y2, y0)
            y5 = L.conjI(y3, y4)
        y6: implies(x in Set[real].univ, ((Z(x) if x in E else 0) <= V(x)) & (V(x) <= (Z(x) if x in E else 0) + (d if x in E else real(0)))) = by(auto, y5)
        y7: (Z(x) if x in E else 0) <= V(x) = L.conjD1(y5)
    q: real_measure(E) * t <= p = L.expect_pos_ge(ev, z, y7)

    def G(x: real):
        return Z(x) if x in E else 0

    def H(x: real):
        return (Z(x) if x in E else 0) + (d if x in E else real(0))

    r = L.conjI(g, L.conjI(f, L.conjI(s, L.conjI(y6, q))))
    r1: any(has_real_integral(G, real_measure(E) * t, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(real_measure(E) * t - j) < e) & (all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real) & (real_measure(E) * t <= p)))) for j in real) = by(r, witness=real_measure(E) * t + d * real_measure(E))
    r2: any(any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & (all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real) & (i <= p)))) for j in real) for i in real) = by(r1, witness=real_measure(E) * t)
    r3: any(any(any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & (all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real) & (i <= p)))) for j in real) for i in real) for H in rfuns) = by(r2, witness=H)
    return by(r3, witness=G)

@theorem(theory='measures')
def measure_gauge_bounded(E: Set[real], V: Fn[real, real], K: real, p: real):
    hE, pv, bd, off, lv, ev = given(E in real_measurable_sets, all(0 <= V(x) for x in real), all(V(x) <= K for x in real), all(implies(~(x in E), V(x) == 0) for x in real), all(implies(0 < c, {w for w in real if c <= V(w)} in real_measurable_sets) for c in real), expect_pos(real_measurable_sets, real_measure, V, p))
    show(real_integrable_on(V, Set[real].univ) & (real_integral(Set[real].univ, V) <= p))
    h = is_measure_real_measure()
    k: real_measurable(E) = by(auto, measure_real_in(E), hE)
    p0: 0 <= p = measure_pos_nonneg(h, ev, pv)
    if real_measure(E) == 0:
        o: real_measure(E) == 0
        k1: has_real_integral(lambda x: K if x in E else real(0), K * real_measure(E), Set[real].univ) = measure_indicator_gauge(k)
        k0: K * real_measure(E) == K * 0 == 0 = by(o, ring)
        k2: real(0) == K * real_measure(E) = linarith(k0)
        k3: has_real_integral(lambda x: K if x in E else real(0), 0, Set[real].univ) = L.integral_value(k1, k2)
        for x in real:
            a0: 0 <= V(x) = pv
            a1: V(x) <= K = bd
            if x in E:
                y: x in E
                y1: (K if x in E else real(0)) == K = L.if_P1(y)
                y2: V(x) <= (K if x in E else real(0)) = linarith(y1, a1)
            else:
                y: ~(x in E)
                y0: V(x) == 0 = by(off, y)
                y1: (K if x in E else real(0)) == 0 = L.if_not_P1(y)
                y2: V(x) <= (K if x in E else real(0)) = linarith(y1, y0)
            y3 = L.conjI(a0, y2)
            y4: implies(x in Set[real].univ, (0 <= V(x)) & (V(x) <= (K if x in E else real(0)))) = by(auto, y3)
        i: has_real_integral(V, 0, Set[real].univ) = L.has_real_integral_straddle_null(y4, k3)
        i1: real_integrable_on(V, Set[real].univ) = L.has_real_integral_integrable(i)
        i2: real_integral(Set[real].univ, V) == 0 = L.real_integral_unique(i)
        i3: real_integral(Set[real].univ, V) <= p = linarith(i2, p0)
        r = L.conjI(i1, i3)
    else:
        o: ~(real_measure(E) == 0)
        o1: 0 <= real_measure(E) = measure_nonneg(h, hE)
        pE: 0 < real_measure(E) = by(arith, o, o1)
        for e in real:
            if 0 < e:
                e0: 0 < e
                G, g1 = choose(measure_gauge_layers(hE, pE, pv, bd, off, lv, ev, e0))
                H, g2 = choose(g1)
                i, g3 = choose(g2)
                j, g4 = choose(g3)
                b = L.conjI(L.conjD1(g4), L.conjI(L.conjD1(L.conjD2(g4)), L.conjI(L.conjD1(L.conjD2(L.conjD2(g4))), L.conjD1(L.conjD2(L.conjD2(L.conjD2(g4)))))))
                b1: any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real))) for j in real) = by(b, witness=j)
                b2: any(any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real))) for j in real) for i in real) = by(b1, witness=i)
                b3: any(any(any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real))) for j in real) for i in real) for H in rfuns) = by(b2, witness=H)
                b4: any(any(any(any(has_real_integral(G, i, Set[real].univ) & (has_real_integral(H, j, Set[real].univ) & ((abs(i - j) < e) & all(implies(x in Set[real].univ, (G(x) <= V(x)) & (V(x) <= H(x))) for x in real))) for j in real) for i in real) for H in rfuns) for G in rfuns) = by(b3, witness=G)
        i1: real_integrable_on(V, Set[real].univ) = L.real_integrable_straddle(b4)
        i2: has_real_integral(V, real_integral(Set[real].univ, V), Set[real].univ) = L.real_integrable_integral(i1)
        if p < real_integral(Set[real].univ, V):
            lt: p < real_integral(Set[real].univ, V)
            e0: 0 < real_integral(Set[real].univ, V) - p = linarith(lt)
            G, g1 = choose(measure_gauge_layers(hE, pE, pv, bd, off, lv, ev, e0))
            H, g2 = choose(g1)
            i, g3 = choose(g2)
            j, g4 = choose(g3)
            sq = L.conjD1(L.conjD2(L.conjD2(L.conjD2(g4))))
            for x in real:
                if x in Set[real].univ:
                    u: x in Set[real].univ
                    u1: (G(x) <= V(x)) & (V(x) <= H(x)) = by(sq, u)
                    u2: V(x) <= H(x) = L.conjD2(u1)
            c1: real_integral(Set[real].univ, V) <= j = L.has_real_integral_le(i2, L.conjD1(L.conjD2(g4)), u2)
            c2 = L.conjD1(L.conjD2(L.conjD2(g4)))
            c3 = L.conjD2(L.conjD2(L.conjD2(L.conjD2(g4))))
            bad: False = by(arith, c1, c2, c3)
        i3: ~(p < real_integral(Set[real].univ, V)) = auto
        i4: real_integral(Set[real].univ, V) <= p = linarith(i3)
        r = L.conjI(i1, i4)
    return r

@theorem(theory='measures')
def measure_trunc_near(u: real):
    p = given(0 <= u)
    show(any(all(implies(N <= n, (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == u) for n in nat) for N in nat))
    if 0 < u:
        q: 0 < u
        N, hN = choose(L.small_inverse(q))
        o: 0 < real(1) = linarith
        al: all(any(v < real(n) * 1 for n in nat) for v in real) = L.real_arch(o)
        ex: any(u < real(n) * 1 for n in nat) = al
        K, hK = choose(ex)
        for n in nat:
            if N + K <= n:
                l: N + K <= n
                l1: N <= n = linarith(l)
                l2: K <= n = linarith(l)
                l3: real(K) <= real(n) = by(L.real_of_nat_le, l2)
                a1: 1 / (real(n) + 1) < u = by(hN, l1)
                a2: 1 / (real(n) + 1) <= u = linarith(a1)
                a3: u <= real(n) = linarith(hK, l3)
                a4: min(u, real(n)) == u = by(arith, a3)
                a5: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == min(u, real(n)) = L.if_P1(a2)
                r: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == u = linarith(a4, a5)
        f: any(all(implies(N <= n, (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == u) for n in nat) for N in nat) = by(r, witness=N + K)
    else:
        q: ~(0 < u)
        z: u == 0 = linarith(p, q)
        for n in nat:
            i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
            j: ~(1 / (real(n) + 1) <= u) = linarith(i, z)
            a5: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == 0 = L.if_not_P1(j)
            r1: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == u = linarith(z, a5)
            r2: implies(0 <= n, (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == u) = by(auto, r1)
        f: any(all(implies(N <= n, (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == u) for n in nat) for N in nat) = by(r2, witness=0)
    return f

@theorem(theory='measures')
def measure_trunc_step(u: real, n: nat):
    p = given(0 <= u)
    show(((min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0))) & ((0 <= (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0))) & (((min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= u) & ((min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= real(n)))))
    n0: 0 <= real(n) = L.real_pos
    s: real(Suc(n)) == real(n) + 1 = L.real_of_nat_suc
    s0: 0 <= real(Suc(n)) = linarith(n0, s)
    m0: 0 <= min(u, real(Suc(n))) = by(arith, p, s0)
    if 1 / (real(Suc(n)) + 1) <= u:
        b: 1 / (real(Suc(n)) + 1) <= u
        b1: (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) == min(u, real(Suc(n))) = L.if_P1(b)
        b2: 0 <= (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) = linarith(b1, m0)
    else:
        b: ~(1 / (real(Suc(n)) + 1) <= u)
        b1: (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) == 0 = L.if_not_P1(b)
        b2: 0 <= (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) = linarith(b1)
    if 1 / (real(n) + 1) <= u:
        a1: 1 / (real(n) + 1) <= u
        a2: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == min(u, real(n)) = L.if_P1(a1)
        c1: 0 < real(n) + 1 = linarith(n0)
        c2: real(n) + 1 <= real(Suc(n)) + 1 = linarith(s)
        c6: real_inverse(real(Suc(n)) + 1) <= real_inverse(real(n) + 1) = L.real_le_inv2(c1, c2)
        c7: 1 / (real(Suc(n)) + 1) == 1 * real_inverse(real(Suc(n)) + 1) = L.real_divide_def
        c8: 1 / (real(n) + 1) == 1 * real_inverse(real(n) + 1) = L.real_divide_def
        c3: 1 / (real(Suc(n)) + 1) <= 1 / (real(n) + 1) = linarith(c6, c7, c8)
        c4: 1 / (real(Suc(n)) + 1) <= u = linarith(c3, a1)
        c5: (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) == min(u, real(Suc(n))) = L.if_P1(c4)
        d1: min(u, real(n)) <= min(u, real(Suc(n))) = by(arith, s)
        d2: 0 <= min(u, real(n)) = by(arith, p, n0)
        d3: min(u, real(n)) <= u = arith
        d4: min(u, real(n)) <= real(n) = arith
        r1: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) = linarith(a2, c5, d1)
        r2: 0 <= (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) = linarith(a2, d2)
        r3: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= u = linarith(a2, d3)
        r4: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= real(n) = linarith(a2, d4)
        r = L.conjI(r1, L.conjI(r2, L.conjI(r3, r4)))
    else:
        a1: ~(1 / (real(n) + 1) <= u)
        a2: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) == 0 = L.if_not_P1(a1)
        r1: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= (min(u, real(Suc(n))) if 1 / (real(Suc(n)) + 1) <= u else real(0)) = linarith(a2, b2)
        r2: 0 <= (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) = linarith(a2)
        r3: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= u = linarith(a2, p)
        r4: (min(u, real(n)) if 1 / (real(n) + 1) <= u else real(0)) <= real(n) = linarith(a2, n0)
        r = L.conjI(r1, L.conjI(r2, L.conjI(r3, r4)))
    return r

@theorem(theory='measures')
def measure_trunc_level(U: Fn[real, real], n: nat, c: real):
    pu, lu, c0 = given(all(0 <= U(x) for x in real), all(implies(0 < c, {w for w in real if c <= U(w)} in real_measurable_sets) for c in real), 0 < c)
    show({w for w in real if c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))} in real_measurable_sets)
    i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
    h = is_measure_real_measure()
    e1: {w for w in real if 1 / (real(n) + 1) <= U(w)} in real_measurable_sets = by(lu, i)
    e2: {w for w in real if c <= U(w)} in real_measurable_sets = by(lu, c0)
    e3 = measure_inter(h, e1, e2)
    for w in real:
        m1: (w in {w for w in real if 1 / (real(n) + 1) <= U(w)}) == (1 / (real(n) + 1) <= U(w)) = L.member_collect
        m2: (w in {w for w in real if c <= U(w)}) == (c <= U(w)) = L.member_collect
        m3: (w in {w for w in real if 1 / (real(n) + 1) <= U(w)} & {w for w in real if c <= U(w)}) == ((w in {w for w in real if 1 / (real(n) + 1) <= U(w)}) & (w in {w for w in real if c <= U(w)})) = L.member_inter_iff
        m4: (w in {w for w in real if c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))}) == (c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))) = L.member_collect
        if 1 / (real(n) + 1) <= U(w):
            y: 1 / (real(n) + 1) <= U(w)
            y1: (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0)) == min(U(w), real(n)) = L.if_P1(y)
            if c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0)):
                z: c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))
                z1: c <= min(U(w), real(n)) = linarith(z, y1)
                z2: (c <= U(w)) & (c <= real(n)) = by(L.real_le_min, z1)
            if (c <= U(w)) & (c <= real(n)):
                z: (c <= U(w)) & (c <= real(n))
                z1: c <= min(U(w), real(n)) = by(L.real_le_min, z)
                z3: c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0)) = linarith(z1, y1)
            t: (c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))) == ((1 / (real(n) + 1) <= U(w)) & ((c <= U(w)) & (c <= real(n)))) = by(auto, y, z2, z3)
        else:
            y: ~(1 / (real(n) + 1) <= U(w))
            y1: (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0)) == 0 = L.if_not_P1(y)
            y2: ~(c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))) = linarith(y1, c0)
            t: (c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))) == ((1 / (real(n) + 1) <= U(w)) & ((c <= U(w)) & (c <= real(n)))) = by(auto, y, y2)
    if c <= real(n):
        g: c <= real(n)
        for w in real:
            q: (w in {w for w in real if 1 / (real(n) + 1) <= U(w)} & {w for w in real if c <= U(w)}) == (w in {w for w in real if c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))}) = by(auto, m1(w), m2(w), m3(w), m4(w), t(w), g)
        r = L.conjD1(measure_eq(e3, q, m=real_measure))
    else:
        g: ~(c <= real(n))
        for w in real:
            m0: ~(w in Set[real]()) = L.member_empty
            q: (w in Set[real]()) == (w in {w for w in real if c <= (min(U(w), real(n)) if 1 / (real(n) + 1) <= U(w) else real(0))}) = by(auto, m4(w), t(w), g, m0)
        r = L.conjD1(measure_eq(L.conjD1(measure_empty(h)), q, m=real_measure))
    return r

@theorem(theory='measures')
def lint_gauge_pos(U: Fn[real, real], p: real):
    pu, lu, eu = given(all(0 <= U(x) for x in real), all(implies(0 < c, {w for w in real if c <= U(w)} in real_measurable_sets) for c in real), expect_pos(real_measurable_sets, real_measure, U, p))
    show(has_real_integral(U, p, Set[real].univ))
    h = is_measure_real_measure()

    def V(n: nat, x: real):
        return min(U(x), real(n)) if 1 / (real(n) + 1) <= U(x) else real(0)

    for n in nat:
        for x in real:
            s = measure_trunc_step(pu(x), n=n)
            s1: V(n, x) <= V(Suc(n), x) = L.conjD1(s)
            s2: 0 <= V(n, x) = L.conjD1(L.conjD2(s))
            s3: V(n, x) <= U(x) = L.conjD1(L.conjD2(L.conjD2(s)))
            s4: V(n, x) <= real(n) = L.conjD2(L.conjD2(L.conjD2(s)))
            s5: implies(x in Set[real].univ, V(n, x) <= V(Suc(n), x)) = by(auto, s1)
            s6: implies(x in Set[real].univ, 0 <= V(n, x)) = by(auto, s2)
            m1: (x in {w for w in real if 1 / (real(n) + 1) <= U(w)}) == (1 / (real(n) + 1) <= U(x)) = L.member_collect
            if ~(x in {w for w in real if 1 / (real(n) + 1) <= U(w)}):
                y: ~(x in {w for w in real if 1 / (real(n) + 1) <= U(w)})
                y1: ~(1 / (real(n) + 1) <= U(x)) = by(auto, m1, y)
                y2: V(n, x) == 0 = L.if_not_P1(y1)
        i: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
        e1: {w for w in real if 1 / (real(n) + 1) <= U(w)} in real_measurable_sets = by(lu, i)
        for c in real:
            if 0 < c:
                c0: 0 < c
                l: {w for w in real if c <= V(n, w)} in real_measurable_sets = measure_trunc_level(pu, lu, c0)
        q, hq = choose(lint_pos_below(h, eu, s2, s3, X=lambda x: V(n, x)))
        b = measure_gauge_bounded(e1, s2, s4, y2, l, L.conjD1(hq))
        b1: real_integrable_on(lambda x: V(n, x), Set[real].univ) = L.conjD1(b)
        b2: real_integral(Set[real].univ, lambda x: V(n, x)) <= p = linarith(L.conjD2(b), L.conjD2(hq))
        b3: 0 <= real_integral(Set[real].univ, lambda x: V(n, x)) = L.real_integral_pos(b1, s6)
        b4: abs(real_integral(Set[real].univ, lambda x: V(n, x))) <= p = by(arith, b2, b3)
    for x in real:
        N, hN = choose(measure_trunc_near(pu(x)))
        t1: seq_lim(lambda n: V(n, x), U(x)) = L.seq_lim_eventually(hN)
        t2: all(implies(0 < e, any(all(implies(N <= n, abs(V(n, x) - U(x)) < e) for n in nat) for N in nat)) for e in real) = L.seq_lim_def(t1)
        t3: tendsto_real(lambda n: V(n, x), U(x), sequentially) = by(L.reallim_sequentially, t2)
        t4: implies(x in Set[real].univ, tendsto_real(lambda n: V(n, x), U(x), sequentially)) = by(auto, t3)
    bd: any(all(abs(real_integral(Set[real].univ, lambda x: V(k, x))) <= B for k in nat) for B in real) = by(b4, witness=p)
    bd2: real_bounded({y for y in real if any(y == real_integral(Set[real].univ, lambda x: V(k, x)) for k in nat)}) = L.real_bounded_range(bd)
    r = L.real_monotone_convergence_increasing(b1, s5, t4, bd2)
    r1: has_real_integral(U, real_integral(Set[real].univ, U), Set[real].univ) = L.real_integrable_integral(L.conjD1(r))
    r2: all(implies(0 < e, any(all(implies(N <= n, abs(real_integral(Set[real].univ, lambda x: V(n, x)) - real_integral(Set[real].univ, U)) < e) for n in nat) for N in nat)) for e in real) = L.reallim_sequentially(L.conjD2(r))
    r3: seq_lim(lambda n: real_integral(Set[real].univ, lambda x: V(n, x)), real_integral(Set[real].univ, U)) = by(L.seq_lim_def, r2)
    r4: seq_lim(lambda n: p, p) = L.seq_lim_const
    r5: real_integral(Set[real].univ, U) <= p = L.seq_lim_le(r3, r4, b2)
    for Z in rfuns:
        for s in real:
            if simple_var(real_measurable_sets, real_measure, Z, s) & all(Z(w) <= U(w) for w in real):
                y: simple_var(real_measurable_sets, real_measure, Z, s) & all(Z(w) <= U(w) for w in real)
                g = measure_simple_gauge(L.conjD1(y))
                y3 = L.conjD2(y)
                for x in real:
                    y4: implies(x in Set[real].univ, Z(x) <= U(x)) = by(auto, y3(x))
                g1: s <= real_integral(Set[real].univ, U) = L.has_real_integral_le(g, r1, y4)
    r6: p <= real_integral(Set[real].univ, U) = L.expect_pos_least(eu, g1)
    r7: p == real_integral(Set[real].univ, U) = linarith(r5, r6)
    return L.integral_value(r1, r7)

@theorem(theory='measures')
def measure_ramp_facts(f: Fn[real, real], c: real, k: nat, x: real):
    show(((0 <= min(real(1), real(k) * max(c - f(x), 0))) & (min(real(1), real(k) * max(c - f(x), 0)) <= 1)) & (min(real(1), real(k) * max(c - f(x), 0)) <= min(real(1), real(Suc(k)) * max(c - f(x), 0))))
    n0: 0 <= real(k) = L.real_pos
    s: real(Suc(k)) == real(k) + 1 = L.real_of_nat_suc
    g: 0 <= max(c - f(x), 0) = arith
    a1: 0 <= real(k) * max(c - f(x), 0) = L.real_le_mul(n0, g)
    a2: real(Suc(k)) * max(c - f(x), 0) == (real(k) + 1) * max(c - f(x), 0) == real(k) * max(c - f(x), 0) + max(c - f(x), 0) = by(s, ring)
    r1: 0 <= min(real(1), real(k) * max(c - f(x), 0)) = by(arith, a1)
    r2: min(real(1), real(k) * max(c - f(x), 0)) <= 1 = arith
    r3: min(real(1), real(k) * max(c - f(x), 0)) <= min(real(1), real(Suc(k)) * max(c - f(x), 0)) = by(arith, a2, g)
    return L.conjI(L.conjI(r1, r2), r3)

@theorem(theory='measures')
def measure_ramp_limit(f: Fn[real, real], c: real, x: real):
    show(seq_lim(lambda k: min(real(1), real(k) * max(c - f(x), 0)), real(1) if x in {w for w in real if f(w) < c} else real(0)))
    m: (x in {w for w in real if f(w) < c}) == (f(x) < c) = L.member_collect
    if f(x) < c:
        y: f(x) < c
        y1: x in {w for w in real if f(w) < c} = by(auto, m, y)
        y2: (real(1) if x in {w for w in real if f(w) < c} else real(0)) == 1 = L.if_P1(y1)
        g: 0 < max(c - f(x), 0) = by(arith, y)
        al: all(any(v < real(n) * max(c - f(x), 0) for n in nat) for v in real) = L.real_arch(g)
        ex: any(real(1) < real(n) * max(c - f(x), 0) for n in nat) = al
        N, hN = choose(ex)
        for k in nat:
            if N <= k:
                l: N <= k
                l1: real(N) <= real(k) = by(L.real_of_nat_le, l)
                g0: 0 <= max(c - f(x), 0) = linarith(g)
                l2: real(N) * max(c - f(x), 0) <= real(k) * max(c - f(x), 0) = L.mul_right(l1, g0)
                l3: min(real(1), real(k) * max(c - f(x), 0)) == 1 = by(arith, hN, l2)
                e: min(real(1), real(k) * max(c - f(x), 0)) == (real(1) if x in {w for w in real if f(w) < c} else real(0)) = linarith(l3, y2)
        r = L.seq_lim_eventually(e)
    else:
        y: ~(f(x) < c)
        y1: ~(x in {w for w in real if f(w) < c}) = by(auto, m, y)
        y2: (real(1) if x in {w for w in real if f(w) < c} else real(0)) == 0 = L.if_not_P1(y1)
        g: max(c - f(x), 0) == 0 = by(arith, y)
        for k in nat:
            l0: real(k) * max(c - f(x), 0) == real(k) * 0 == 0 = by(g, ring)
            l3: min(real(1), real(k) * max(c - f(x), 0)) == 0 = by(arith, l0)
            e0: min(real(1), real(k) * max(c - f(x), 0)) == (real(1) if x in {w for w in real if f(w) < c} else real(0)) = linarith(l3, y2)
            e: implies(0 <= k, min(real(1), real(k) * max(c - f(x), 0)) == (real(1) if x in {w for w in real if f(w) < c} else real(0))) = by(auto, e0)
        r = L.seq_lim_eventually(e)
    return r

@theorem(theory='measures')
def measure_below_measurable(f: Fn[real, real], c: real, n: nat):
    i, p = given(real_integrable_on(f, Set[real].univ), all(0 <= f(x) for x in real))
    show(real_measurable({w for w in real if f(w) < c} & real_closed_interval(-real(n), real(n))))
    n0: 0 <= real(n) = L.real_pos

    I = real_closed_interval(-real(n), real(n))

    su: I <= Set[real].univ = L.subset_univ
    i1: real_integrable_on(f, I) = L.real_integrable_on_subinterval(i, su)
    for x in real:
        a0: 0 <= f(x) = p
        a1: f(x) == abs(f(x)) = by(arith, a0)
        a2: implies(x in I, f(x) == abs(f(x))) = by(auto, a1)
    j0: has_real_integral(f, real_integral(I, f), I) = L.real_integrable_integral(i1)
    j1: has_real_integral(lambda x: abs(f(x)), real_integral(I, f), I) = L.has_real_integral_eq(a2, j0)
    i2: real_integrable_on(lambda x: abs(f(x)), I) = L.has_real_integral_integrable(j1)
    b0: absolutely_real_integrable_on(f, I) = by(L.absolutely_real_integrable_on_def, L.conjI(i1, i2))
    b1: absolutely_real_integrable_on(lambda x: c, I) = L.absolutely_real_integrable_const
    b2: absolutely_real_integrable_on(lambda x: real(0), I) = L.absolutely_real_integrable_const
    b3: absolutely_real_integrable_on(lambda x: real(1), I) = L.absolutely_real_integrable_const
    b4: absolutely_real_integrable_on(lambda x: c - f(x), I) = L.absolutely_real_integrable_sub(b1, b0)
    b5: absolutely_real_integrable_on(lambda x: max(c - f(x), 0), I) = L.absolutely_real_integrable_max(b4, b2)
    le: -real(n) <= real(n) = linarith(n0)
    c1: has_real_integral(Fn[real, real](lambda x: real(1)), 1 * (real(n) - -real(n)), I) = L.has_real_integral_const(le)
    for k in nat:
        b6: absolutely_real_integrable_on(lambda x: real(k) * max(c - f(x), 0), I) = L.absolutely_real_integrable_lmul(b5)
        b7: absolutely_real_integrable_on(lambda x: min(real(1), real(k) * max(c - f(x), 0)), I) = L.absolutely_real_integrable_min(b3, b6)
        b8 = L.absolutely_real_integrable_on_def(b7)
        k1: real_integrable_on(lambda x: min(real(1), real(k) * max(c - f(x), 0)), I) = L.conjD1(b8)
        for x in real:
            r = measure_ramp_facts(f=f, c=c, k=k, x=x)
            r1: 0 <= min(real(1), real(k) * max(c - f(x), 0)) = L.conjD1(L.conjD1(r))
            r2: min(real(1), real(k) * max(c - f(x), 0)) <= 1 = L.conjD2(L.conjD1(r))
            r3: min(real(1), real(k) * max(c - f(x), 0)) <= min(real(1), real(Suc(k)) * max(c - f(x), 0)) = L.conjD2(r)
            r4: implies(x in I, 0 <= min(real(1), real(k) * max(c - f(x), 0))) = by(auto, r1)
            r5: implies(x in I, min(real(1), real(k) * max(c - f(x), 0)) <= 1) = by(auto, r2)
            r6: implies(x in I, min(real(1), real(k) * max(c - f(x), 0)) <= min(real(1), real(Suc(k)) * max(c - f(x), 0))) = by(auto, r3)
        k2: has_real_integral(lambda x: min(real(1), real(k) * max(c - f(x), 0)), real_integral(I, lambda x: min(real(1), real(k) * max(c - f(x), 0))), I) = L.real_integrable_integral(k1)
        k3: real_integral(I, lambda x: min(real(1), real(k) * max(c - f(x), 0))) <= 1 * (real(n) - -real(n)) = L.has_real_integral_le(k2, c1, r5)
        k4: 0 <= real_integral(I, lambda x: min(real(1), real(k) * max(c - f(x), 0))) = L.has_real_integral_pos(k2, r4)
        k5: abs(real_integral(I, lambda x: min(real(1), real(k) * max(c - f(x), 0)))) <= 1 * (real(n) - -real(n)) = by(arith, k3, k4)
    for x in real:
        t1 = measure_ramp_limit(f=f, c=c, x=x)
        t2 = L.seq_lim_def(t1)
        t3: tendsto_real(lambda k: min(real(1), real(k) * max(c - f(x), 0)), real(1) if x in {w for w in real if f(w) < c} else real(0), sequentially) = by(L.reallim_sequentially, t2)
        t4: implies(x in I, tendsto_real(lambda k: min(real(1), real(k) * max(c - f(x), 0)), real(1) if x in {w for w in real if f(w) < c} else real(0), sequentially)) = by(auto, t3)
    bd: any(all(abs(real_integral(I, lambda x: min(real(1), real(k) * max(c - f(x), 0)))) <= B for k in nat) for B in real) = by(k5, witness=1 * (real(n) - -real(n)))
    bd2: real_bounded({y for y in real if any(y == real_integral(I, lambda x: min(real(1), real(k) * max(c - f(x), 0))) for k in nat)}) = L.real_bounded_range(bd)

    def F(k: nat, x: real):
        return min(real(1), real(k) * max(c - f(x), 0))

    r = L.real_monotone_convergence_increasing(k1, r6, t4, bd2, f=F, g=lambda x: real(1) if x in {w for w in real if f(w) < c} else real(0))
    q: real_integrable_on(lambda x: real(1) if x in {w for w in real if f(w) < c} else real(0), I) = L.conjD1(r)
    q1: real_integrable_on(lambda x: real(1) if x in {w for w in real if f(w) < c} else real(0), I) == real_integrable_on(lambda x: real(1), {w for w in real if f(w) < c} & I) = L.real_integrable_restrict_inter
    q2: real_integrable_on(lambda x: real(1), {w for w in real if f(w) < c} & I) = by(auto, q1, q)
    return by(L.real_measurable, q2)

@theorem(theory='measures')
def measure_gauge_level(f: Fn[real, real], J: real, c: real):
    j, p, c0 = given(has_real_integral(f, J, Set[real].univ), all(0 <= f(x) for x in real), 0 < c)
    show({w for w in real if c <= f(w)} in real_measurable_sets)
    i: real_integrable_on(f, Set[real].univ) = L.has_real_integral_integrable(j)

    def I(n: nat):
        return real_closed_interval(-real(n), real(n))

    k0: 0 < 1 / c = L.real_lt_div(c0)
    k1: 0 <= 1 / c = linarith(k0)
    nz: ~(c == 0) = linarith(c0)
    k2: 1 / c * c == 1 = L.real_div_rmul(nz)
    for n in nat:
        a1: real_measurable({w for w in real if f(w) < c} & I(n)) = measure_below_measurable(i, p)
        a2: real_measurable(I(n)) = L.real_measurable_real_interval1
        a3: real_measurable(diff(I(n), {w for w in real if f(w) < c} & I(n))) = L.real_measurable_diff(a2, a1)
        for w in real:
            e1: (w in diff(I(n), {w for w in real if f(w) < c} & I(n))) == ((w in I(n)) & ~(w in {w for w in real if f(w) < c} & I(n))) = L.member_diff
            e2: (w in {w for w in real if f(w) < c} & I(n)) == ((w in {w for w in real if f(w) < c}) & (w in I(n))) = L.member_inter_iff
            e3: (w in {w for w in real if f(w) < c}) == (f(w) < c) = L.member_collect
            e4: (w in {w for w in real if c <= f(w)}) == (c <= f(w)) = L.member_collect
            e5: (w in {w for w in real if c <= f(w)} & I(n)) == ((w in {w for w in real if c <= f(w)}) & (w in I(n))) = L.member_inter_iff
            e6: (~(f(w) < c)) == (c <= f(w)) = arith
            e: (w in diff(I(n), {w for w in real if f(w) < c} & I(n))) == (w in {w for w in real if c <= f(w)} & I(n)) = by(auto, e1, e2, e3, e4, e5, e6)
        q: diff(I(n), {w for w in real if f(w) < c} & I(n)) == {w for w in real if c <= f(w)} & I(n) = L.member_ext(e)
        a4: real_measurable({w for w in real if c <= f(w)} & I(n)) = by(q, a3)
        g = measure_indicator_gauge(a4, d=c)
        for x in real:
            f1: (x in {w for w in real if c <= f(w)}) == (c <= f(x)) = L.member_collect
            f2: (x in {w for w in real if c <= f(w)} & I(n)) == ((x in {w for w in real if c <= f(w)}) & (x in I(n))) = L.member_inter_iff
            p0: 0 <= f(x) = p
            if x in {w for w in real if c <= f(w)} & I(n):
                y: x in {w for w in real if c <= f(w)} & I(n)
                y1: (c if x in {w for w in real if c <= f(w)} & I(n) else real(0)) == c = L.if_P1(y)
                y2: c <= f(x) = by(auto, f1, f2, y)
                y3: (c if x in {w for w in real if c <= f(w)} & I(n) else real(0)) <= f(x) = linarith(y1, y2)
            else:
                y: ~(x in {w for w in real if c <= f(w)} & I(n))
                y1: (c if x in {w for w in real if c <= f(w)} & I(n) else real(0)) == 0 = L.if_not_P1(y)
                y3: (c if x in {w for w in real if c <= f(w)} & I(n) else real(0)) <= f(x) = linarith(y1, p0)
            y4: implies(x in Set[real].univ, (c if x in {w for w in real if c <= f(w)} & I(n) else real(0)) <= f(x)) = by(auto, y3)
            v1: (x in I(n)) == ((-real(n) <= x) & (x <= real(n))) = L.in_real_closed_interval
            v2: (x in I(Suc(n))) == ((-real(Suc(n)) <= x) & (x <= real(Suc(n)))) = L.in_real_closed_interval
            v3: real(Suc(n)) == real(n) + 1 = L.real_of_nat_suc
            if (-real(n) <= x) & (x <= real(n)):
                u: (-real(n) <= x) & (x <= real(n))
                u1: -real(Suc(n)) <= x = linarith(L.conjD1(u), v3)
                u2: x <= real(Suc(n)) = linarith(L.conjD2(u), v3)
                u3 = L.conjI(u1, u2)
            f3: (x in {w for w in real if c <= f(w)} & I(Suc(n))) == ((x in {w for w in real if c <= f(w)}) & (x in I(Suc(n)))) = L.member_inter_iff
            mo: implies(x in {w for w in real if c <= f(w)} & I(n), x in {w for w in real if c <= f(w)} & I(Suc(n))) = by(auto, f2, f3, v1, v2, u3)
        g1: c * real_measure({w for w in real if c <= f(w)} & I(n)) <= J = L.has_real_integral_le(g, j, y4)
        g2: 1 / c * (c * real_measure({w for w in real if c <= f(w)} & I(n))) <= 1 / c * J = L.real_le_lmul(k1, g1)
        g3: 1 / c * (c * real_measure({w for w in real if c <= f(w)} & I(n))) == 1 / c * c * real_measure({w for w in real if c <= f(w)} & I(n)) == 1 * real_measure({w for w in real if c <= f(w)} & I(n)) = by(ring, k2)
        g4: real_measure({w for w in real if c <= f(w)} & I(n)) <= 1 / c * J = linarith(g2, g3)

    def T(n: nat):
        return {w for w in real if c <= f(w)} & I(n)

    r = L.conjD1(measure_nested_measure(a4, g4, mo, T=T))
    o: 0 < real(1) = linarith
    al: all(any(v < real(n) * 1 for n in nat) for v in real) = L.real_arch(o)
    for x in real:
        h1: (x in {w for w in real if any(w in T(n) for n in nat)}) == any(x in T(n) for n in nat) = L.member_collect
        if any(x in T(n) for n in nat):
            n, hn = choose(any(x in T(n) for n in nat))
            h2: (x in T(n)) == ((x in {w for w in real if c <= f(w)}) & (x in I(n))) = L.member_inter_iff
            one: x in {w for w in real if c <= f(w)} = by(auto, h2, hn)
        if x in {w for w in real if c <= f(w)}:
            y: x in {w for w in real if c <= f(w)}
            ex: any(abs(x) < real(n) * 1 for n in nat) = al
            n, hn = choose(ex)
            h3: -real(n) <= x = by(arith, hn)
            h4: x <= real(n) = by(arith, hn)
            h5: (x in I(n)) == ((-real(n) <= x) & (x <= real(n))) = L.in_real_closed_interval
            h2: (x in T(n)) == ((x in {w for w in real if c <= f(w)}) & (x in I(n))) = L.member_inter_iff
            h6: x in T(n) = by(auto, h2, h5, h3, h4, y)
            two: any(x in T(n) for n in nat) = by(h6, witness=n)
        h: (x in {w for w in real if any(w in T(n) for n in nat)}) == (x in {w for w in real if c <= f(w)}) = by(auto, h1, one, two)
    s: {w for w in real if any(w in T(n) for n in nat)} == {w for w in real if c <= f(w)} = L.member_ext(h)
    r2: real_measurable({w for w in real if c <= f(w)}) = by(s, r)
    return by(auto, measure_real_in({w for w in real if c <= f(w)}), r2)

@theorem(theory='measures')
def measure_gauge_lint_pos(f: Fn[real, real], J: real):
    j, p = given(has_real_integral(f, J, Set[real].univ), all(0 <= f(x) for x in real))
    show(expect_pos(real_measurable_sets, real_measure, f, J) & all(implies(0 < c, {w for w in real if c <= f(w)} in real_measurable_sets) for c in real))
    h = is_measure_real_measure()
    for c in real:
        if 0 < c:
            c0: 0 < c
            l: {w for w in real if c <= f(w)} in real_measurable_sets = measure_gauge_level(j, p, c0)
    for Z in rfuns:
        for s in real:
            if simple_var(real_measurable_sets, real_measure, Z, s) & all(Z(w) <= f(w) for w in real):
                y: simple_var(real_measurable_sets, real_measure, Z, s) & all(Z(w) <= f(w) for w in real)
                g = measure_simple_gauge(L.conjD1(y))
                y3 = L.conjD2(y)
                for x in real:
                    y4: implies(x in Set[real].univ, Z(x) <= f(x)) = by(auto, y3(x))
                g1: s <= J = L.has_real_integral_le(g, j, y4)
    z = measure_zero_simple(h)
    q, hq = choose(lint_pos_exists(z, p, g1))
    e = L.conjD1(hq)
    k = lint_gauge_pos(p, l, e)
    k1: q == J = L.has_real_integral_unique(k, j)
    e1: expect_pos(real_measurable_sets, real_measure, f, J) = by(k1, e)
    return L.conjI(e1, l)

@theorem(theory='measures')
def lebesgue_gauge(f: Fn[real, real], r: real):
    "The integral of the measure is the gauge integral of the absolutely integrable functions."
    show(has_lebesgue_integral(real_measurable_sets, real_measure, f, r) == (absolutely_real_integrable_on(f, Set[real].univ) & has_real_integral(f, r, Set[real].univ)))
    h = is_measure_real_measure()
    if has_lebesgue_integral(real_measurable_sets, real_measure, f, r):
        y: has_lebesgue_integral(real_measurable_sets, real_measure, f, r)
        U, u1 = choose(lint_parts(y))
        V, u2 = choose(u1)
        p, u3 = choose(u2)
        q, u4 = choose(u3)
        u = L.conjI(L.conjD1(u4), L.conjD2(u4))
        a1 = L.conjD1(L.conjD1(u))
        a2 = L.conjD2(L.conjD1(u))
        la1 = L.conjD1(L.conjD1(L.conjD2(u)))
        la2 = L.conjD2(L.conjD1(L.conjD2(u)))
        ea = L.conjD1(L.conjD2(L.conjD2(u)))
        fa = L.conjD2(L.conjD2(L.conjD2(u)))
        ga = L.conjD2(fa)
        g1 = lint_gauge_pos(a1, la1, L.conjD1(ea))
        g2 = lint_gauge_pos(a2, la2, L.conjD2(ea))
        s1: has_real_integral(lambda x: U(x) - V(x), p - q, Set[real].univ) = L.has_real_integral_sub(g1, g2)
        s2: has_real_integral(lambda x: U(x) + V(x), p + q, Set[real].univ) = L.has_real_integral_add(g1, g2)
        for x in real:
            x7: (f(x) == U(x) - V(x)) & (abs(f(x)) == U(x) + V(x)) = ga
            x8: U(x) - V(x) == f(x) = linarith(L.conjD1(x7))
            x9: U(x) + V(x) == abs(f(x)) = linarith(L.conjD2(x7))
            z1: implies(x in Set[real].univ, U(x) - V(x) == f(x)) = by(auto, x8)
            z2: implies(x in Set[real].univ, U(x) + V(x) == abs(f(x))) = by(auto, x9)
        t1: has_real_integral(f, p - q, Set[real].univ) = L.has_real_integral_eq(z1, s1)
        t2: has_real_integral(lambda x: abs(f(x)), p + q, Set[real].univ) = L.has_real_integral_eq(z2, s2)
        t3: real_integrable_on(f, Set[real].univ) = L.has_real_integral_integrable(t1)
        t4: real_integrable_on(lambda x: abs(f(x)), Set[real].univ) = L.has_real_integral_integrable(t2)
        t5: absolutely_real_integrable_on(f, Set[real].univ) = by(L.absolutely_real_integrable_on_def, L.conjI(t3, t4))
        rr = L.conjD1(fa)
        t6: has_real_integral(f, r, Set[real].univ) = L.integral_value(t1, rr)
        one = L.conjI(t5, t6)
    if absolutely_real_integrable_on(f, Set[real].univ) & has_real_integral(f, r, Set[real].univ):
        y: absolutely_real_integrable_on(f, Set[real].univ) & has_real_integral(f, r, Set[real].univ)
        d = L.absolutely_real_integrable_on_def(L.conjD1(y))
        j2: has_real_integral(lambda x: abs(f(x)), real_integral(Set[real].univ, lambda x: abs(f(x))), Set[real].univ) = L.real_integrable_integral(L.conjD2(d))

        J = real_integral(Set[real].univ, lambda x: abs(f(x)))

        k1: has_real_integral(lambda x: abs(f(x)) + f(x), J + r, Set[real].univ) = L.has_real_integral_add(j2, L.conjD2(y))
        k2: has_real_integral(lambda x: abs(f(x)) - f(x), J - r, Set[real].univ) = L.has_real_integral_sub(j2, L.conjD2(y))
        for x in real:
            p1: 0 <= abs(f(x)) + f(x) = arith
            p2: 0 <= abs(f(x)) - f(x) = arith
            p3: f(x) + f(x) == abs(f(x)) + f(x) - (abs(f(x)) - f(x)) = ring
        w1 = measure_gauge_lint_pos(k1, p1)
        w2 = measure_gauge_lint_pos(k2, p2)
        v: has_lebesgue_integral(real_measurable_sets, real_measure, lambda x: f(x) + f(x), J + r - (J - r)) = lebesgue_integral_difference(h, p1, p2, L.conjD2(w1), L.conjD2(w2), L.conjD1(w1), L.conjD1(w2), p3)
        v1: has_lebesgue_integral(real_measurable_sets, real_measure, lambda x: 1 / 2 * (f(x) + f(x)), 1 / 2 * (J + r - (J - r))) = lebesgue_integral_scale(v)
        for x in real:
            v2: 1 / 2 * (f(x) + f(x)) == f(x) = linarith
        v3: 1 / 2 * (J + r - (J - r)) == r = linarith
        two: has_lebesgue_integral(real_measurable_sets, real_measure, f, r) = lint_same(v1, v2, v3)
    return by(auto, one, two)

@theorem(theory='measures')
def lebesgue_integral_indicator(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a], c: real):
    h, eA, c0 = given(is_measure(D, m), A in D, 0 <= c)
    show(has_lebesgue_integral(D, m, lambda w: c if w in A else 0, c * m(A)))
    s: simple_var(D, m, lambda w: c if w in A else 0, c * m(A)) = L.simple_indicator(eA, c0)
    for w in a:
        if w in A:
            y: w in A
            y1: (c if w in A else 0) == c = L.if_P1(y)
            p: 0 <= (c if w in A else 0) = linarith(y1, c0)
        else:
            y: ~(w in A)
            y1: (c if w in A else 0) == 0 = L.if_not_P1(y)
            p: 0 <= (c if w in A else 0) = linarith(y1)
        q0: (c if w in A else 0) <= (c if w in A else 0) = L.real_le_refl
    for k in real:
        if 0 < k:
            k0: 0 < k
            if k <= c:
                g: k <= c
                for w in a:
                    m1: (w in {w for w in a if k <= (c if w in A else 0)}) == (k <= (c if w in A else 0)) = L.member_collect
                    if w in A:
                        y: w in A
                        y1: (c if w in A else 0) == c = L.if_P1(y)
                        y2: k <= (c if w in A else 0) = linarith(y1, g)
                        q: (w in A) == (k <= (c if w in A else 0)) = by(auto, y, y2)
                    else:
                        y: ~(w in A)
                        y1: (c if w in A else 0) == 0 = L.if_not_P1(y)
                        y2: ~(k <= (c if w in A else 0)) = linarith(y1, k0)
                        q: (w in A) == (k <= (c if w in A else 0)) = by(auto, y, y2)
                    t: (w in A) == (w in {w for w in a if k <= (c if w in A else 0)}) = by(auto, m1, q)
                l: {w for w in a if k <= (c if w in A else 0)} in D = L.conjD1(measure_eq(eA, t, m=m))
            else:
                g: ~(k <= c)
                for w in a:
                    m1: (w in {w for w in a if k <= (c if w in A else 0)}) == (k <= (c if w in A else 0)) = L.member_collect
                    m0: ~(w in Set[a]()) = L.member_empty
                    if w in A:
                        y: w in A
                        y1: (c if w in A else 0) == c = L.if_P1(y)
                        y2: ~(k <= (c if w in A else 0)) = linarith(y1, g)
                    else:
                        y: ~(w in A)
                        y1: (c if w in A else 0) == 0 = L.if_not_P1(y)
                        y2: ~(k <= (c if w in A else 0)) = linarith(y1, k0)
                    t: (w in Set[a]()) == (w in {w for w in a if k <= (c if w in A else 0)}) = by(auto, m1, y2, m0)
                l: {w for w in a if k <= (c if w in A else 0)} in D = L.conjD1(measure_eq(L.conjD1(measure_empty(h)), t, m=m))
    for Z in funs:
        for t in real:
            if simple_var(D, m, Z, t) & all(Z(w) <= (c if w in A else 0) for w in a):
                y: simple_var(D, m, Z, t) & all(Z(w) <= (c if w in A else 0) for w in a)
                up: t <= c * m(A) = measure_simple_below(h, L.conjD1(y), s, L.conjD2(y))
    for b in real:
        if all(implies(simple_var(D, m, Z, t) & all(Z(w) <= (c if w in A else 0) for w in a), t <= b) for Z in funs for t in real):
            hb: all(implies(simple_var(D, m, Z, t) & all(Z(w) <= (c if w in A else 0) for w in a), t <= b) for Z in funs for t in real)
            zz = L.conjI(s, q0)
            low: c * m(A) <= b = by(hb, zz)
    e: expect_pos(D, m, lambda w: c if w in A else 0, c * m(A)) = lint_pos_intro(up, low)
    return lint_pos(h, p, l, e)

@theorem(theory='measures')
def measure_l1_mem(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real]):
    show((X in nset(l1_space(D, m))) == any(has_lebesgue_integral(D, m, X, r) for r in real))
    s: nset(l1_space(D, m)) == {X for X in funs if any(has_lebesgue_integral(D, m, X, r) for r in real)} = by((L.nset_def, L.l1_space_def, L.pair_fst_def_1))
    e: (X in {X for X in funs if any(has_lebesgue_integral(D, m, X, r) for r in real)}) == any(has_lebesgue_integral(D, m, X, r) for r in real) = L.member_collect
    return by(s, e)

@theorem(theory='measures')
def measure_l1_norm(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    h = given(has_lebesgue_integral(D, m, lambda w: abs(X(w)), r))
    show(nnorm(l1_space(D, m), X) == r)
    s: nnorm(l1_space(D, m), X) == lebesgue_integral(D, m, lambda w: abs(X(w))) = by((L.nnorm_def, L.l1_space_def, L.pair_snd_def_1))
    k: lebesgue_integral(D, m, lambda w: abs(X(w))) == r = lebesgue_integral_eq(h)
    return by(s, k)

@theorem(theory='measures')
def lebesgue_integral_mono(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    hx, hy, le = given(has_lebesgue_integral(D, m, X, r), has_lebesgue_integral(D, m, Y, s), all(X(w) <= Y(w) for w in a))
    show(r <= s)
    d: has_lebesgue_integral(D, m, lambda w: Y(w) + -X(w), s + -r) = lebesgue_integral_add(hy, lebesgue_integral_neg(hx))
    for w in a:
        l: X(w) <= Y(w) = le
        e: Y(w) + -X(w) == abs(Y(w) + -X(w)) = by(arith, l)
    rf: s + -r == s + -r = L.eq_refl
    t, ht = choose(lebesgue_integral_abs(d))
    d2: has_lebesgue_integral(D, m, lambda w: abs(Y(w) + -X(w)), s + -r) = lint_same(d, e, rf)
    u: t == s + -r = lebesgue_integral_unique(L.conjD1(ht), d2)
    v = L.conjD2(ht)
    return by(arith, u, v)

@theorem(theory='measures')
def is_nspace_l1_space(D: Set[Set[a]], m: "'a set ⇒ real"):
    "The integrable functions with the integral of the absolute value: a space of the theory vectors."
    h = given(is_measure(D, m))
    show(is_nspace(l1_space(D, m)))
    r0: is_vset(Set[real].univ) = L.is_vset_real
    f0: is_vset(Set[Fn[a, real]].univ) = L.is_vset_fun(r0)
    z: 0 <= real(0) = linarith
    e0 = L.conjD1(measure_empty(h))
    z1 = lebesgue_integral_indicator(h, e0, z)
    z2: any(has_lebesgue_integral(D, m, lambda w: real(0) if w in Set[a]() else 0, r) for r in real) = by(z1, witness=0 * m(Set[a]()))
    z3: Fn[a, real](lambda w: real(0) if w in Set[a]() else 0) in nset(l1_space(D, m)) = by(measure_l1_mem, z2)
    ne: any(X in nset(l1_space(D, m)) for X in funs) = by(z3, witness=lambda w: real(0) if w in Set[a]() else 0)
    for X in funs:
        if X in nset(l1_space(D, m)):
            x: X in nset(l1_space(D, m))
            x1: any(has_lebesgue_integral(D, m, X, r) for r in real) = by(measure_l1_mem, x)
            r, hr = choose(x1)
            s, hs = choose(lebesgue_integral_abs(hr))
            n1: nnorm(l1_space(D, m), X) == s = measure_l1_norm(L.conjD1(hs))
            j = L.conjD2(hs)
            n2: 0 <= nnorm(l1_space(D, m), X) = by(arith, n1, j)
            for Y in funs:
                if Y in nset(l1_space(D, m)):
                    y: Y in nset(l1_space(D, m))
                    y1: any(has_lebesgue_integral(D, m, Y, r) for r in real) = by(measure_l1_mem, y)
                    r2, hr2 = choose(y1)
                    s2, hs2 = choose(lebesgue_integral_abs(hr2))
                    n3: nnorm(l1_space(D, m), Y) == s2 = measure_l1_norm(L.conjD1(hs2))
                    a0 = lebesgue_integral_add(hr, hr2)
                    for w in a:
                        a1: (X + Y)(w) == X(w) + Y(w) = L.vec_plus_at
                        a2: X(w) + Y(w) == (X + Y)(w) = linarith(a1)
                    rf: r + r2 == r + r2 = L.eq_refl
                    a3: has_lebesgue_integral(D, m, X + Y, r + r2) = lint_same(a0, a2, rf)
                    a4: any(has_lebesgue_integral(D, m, X + Y, r) for r in real) = by(a3, witness=r + r2)
                    a5: X + Y in nset(l1_space(D, m)) = by(measure_l1_mem, a4)
                    t, ht = choose(lebesgue_integral_abs(a3))
                    n4: nnorm(l1_space(D, m), X + Y) == t = measure_l1_norm(L.conjD1(ht))
                    b0 = lebesgue_integral_add(L.conjD1(hs), L.conjD1(hs2))
                    for w in a:
                        b1: abs((X + Y)(w)) <= abs(X(w)) + abs(Y(w)) = by(arith, a1(w))
                    b2: t <= s + s2 = lebesgue_integral_mono(L.conjD1(ht), b0, b1)
                    b3: nnorm(l1_space(D, m), X + Y) <= nnorm(l1_space(D, m), X) + nnorm(l1_space(D, m), Y) = linarith(n1, n3, n4, b2)
                    b4 = L.conjI(a5, b3)
            for c in real:
                c0 = lebesgue_integral_scale(hr, c=c)
                for w in a:
                    c1: scale(c, X)(w) == c * X(w) = L.vec_scale_at
                    c2: c * X(w) == scale(c, X)(w) = linarith(c1)
                    c6: abs(c * X(w)) == abs(c) * abs(X(w)) = L.real_abs_mul
                    c7: abs(c) * abs(X(w)) == abs(scale(c, X)(w)) = by(c1, c6)
                rf: c * r == c * r = L.eq_refl
                c3: has_lebesgue_integral(D, m, scale(c, X), c * r) = lint_same(c0, c2, rf)
                c4: any(has_lebesgue_integral(D, m, scale(c, X), r) for r in real) = by(c3, witness=c * r)
                c5: scale(c, X) in nset(l1_space(D, m)) = by(measure_l1_mem, c4)
                d0 = lebesgue_integral_scale(L.conjD1(hs), c=abs(c))
                rf2: abs(c) * s == abs(c) * s = L.eq_refl
                d1: has_lebesgue_integral(D, m, lambda w: abs(scale(c, X)(w)), abs(c) * s) = lint_same(d0, c7, rf2)
                d2: nnorm(l1_space(D, m), scale(c, X)) == abs(c) * s = measure_l1_norm(d1)
                d3: abs(c) * nnorm(l1_space(D, m), X) == abs(c) * s == abs(c) * s = by(n1, L.eq_refl)
                d4: nnorm(l1_space(D, m), scale(c, X)) == abs(c) * nnorm(l1_space(D, m), X) = linarith(d2, d3)
                d5 = L.conjI(c5, d4)
            g = L.conjI(n2, L.conjI(b4, d5))
    k1: all(implies(X in nset(l1_space(D, m)), 0 <= nnorm(l1_space(D, m), X)) for X in funs) = by(blast, g)
    k2: all(implies(X in nset(l1_space(D, m)), implies(Y in nset(l1_space(D, m)), X + Y in nset(l1_space(D, m)))) for X in funs for Y in funs) = by(blast, g)
    k3: all(implies(X in nset(l1_space(D, m)), implies(Y in nset(l1_space(D, m)), nnorm(l1_space(D, m), X + Y) <= nnorm(l1_space(D, m), X) + nnorm(l1_space(D, m), Y))) for X in funs for Y in funs) = by(blast, g)
    k4: all(implies(X in nset(l1_space(D, m)), scale(c, X) in nset(l1_space(D, m))) for c in real for X in funs) = by(blast, g)
    k5: all(implies(X in nset(l1_space(D, m)), nnorm(l1_space(D, m), scale(c, X)) == abs(c) * nnorm(l1_space(D, m), X)) for c in real for X in funs) = by(blast, g)
    vs: is_vset(nset(l1_space(D, m))) = L.vs_subset(f0, ne, k2, k4)
    nm: is_norm(nset(l1_space(D, m)), nnorm(l1_space(D, m))) = L.nm_intro(k1, k3, k5)
    return L.ns_intro(vs, nm)

@theorem(theory='measures')
def measure_measurable_in(D: Set[Set[a]], A: Set[a]):
    show((A in measurable_sets(D)) == all(implies(B in D, A & B in D) for B in sets))
    e: (A in {A for A in sets if all(implies(B in D, A & B in D) for B in sets)}) == all(implies(B in D, A & B in D) for B in sets) = L.member_collect
    return by(L.measurable_sets_def, e)

@theorem(theory='measures')
def measure_measurable_cut(D: Set[Set[a]], A: Set[a]):
    show((A in measurable_sets(D)) == all(implies(B in D, A in cut_sets(D, B)) for B in sets))
    i = measure_measurable_in(D=D, A=A)
    for B in sets:
        c: (A in cut_sets(D, B)) == (A & B in D) = measure_cut_in
    return by(blast, i, c)

@theorem(theory='measures')
def sigma_algebra_measurable_sets(D: Set[Set[a]], m: "'a set ⇒ real"):
    h = given(is_measure(D, m))
    show(sigma_algebra(measurable_sets(D)))
    for B in sets:
        if B in D:
            y: B in D
            s = measure_cut_sigma(h, y)
            f: False == False = L.eq_refl
            u0: {w for w in a if True} in cut_sets(D, B) = L.event_const(s)
    u: {w for w in a if True} in measurable_sets(D) = by(auto, measure_measurable_cut(D=D, A={w for w in a if True}), u0)
    for A in sets:
        if A in measurable_sets(D):
            x: A in measurable_sets(D)
            x1: all(implies(B in D, A in cut_sets(D, B)) for B in sets) = by(auto, measure_measurable_cut(D=D, A=A), x)
            for B in sets:
                if B in D:
                    y: B in D
                    s = measure_cut_sigma(h, y)
                    x2: A in cut_sets(D, B) = by(x1, y)
                    x3: {w for w in a if ~(w in A)} in cut_sets(D, B) = L.event_not(s, L.event_member(x2))
            c: {w for w in a if ~(w in A)} in measurable_sets(D) = by(auto, measure_measurable_cut(D=D, A={w for w in a if ~(w in A)}), x3)
    for S in setseqs:
        if all(S(n) in measurable_sets(D) for n in nat):
            x: all(S(n) in measurable_sets(D) for n in nat)
            for B in sets:
                if B in D:
                    y: B in D
                    s = measure_cut_sigma(h, y)
                    for n in nat:
                        x0: S(n) in measurable_sets(D) = x
                        x1: all(implies(B in D, S(n) in cut_sets(D, B)) for B in sets) = by(auto, measure_measurable_cut(D=D, A=S(n)), x0)
                        x2: S(n) in cut_sets(D, B) = by(x1, y)
                        x3: {w for w in a if w in S(n)} in cut_sets(D, B) = L.event_member(x2)
                    x4: {w for w in a if any(w in S(n) for n in nat)} in cut_sets(D, B) = L.event_ex(s, x3)
            d: {w for w in a if any(w in S(n) for n in nat)} in measurable_sets(D) = by(auto, measure_measurable_cut(D=D, A={w for w in a if any(w in S(n) for n in nat)}), x4)
    return L.sigma_algebraI(u, c, d)

@theorem(theory='measures')
def measure_measurable_finite(D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    h, x = given(is_measure(D, m), A in D)
    show(A in measurable_sets(D))
    for B in sets:
        if B in D:
            y: B in D
            k: A & B in D = measure_inter(h, x, y)
    return by(auto, measure_measurable_in(D=D, A=A), k)

@theorem(theory='measures')
def measure_rect_part(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", A0: Set[a], B0: Set[b], A: Set[a], B: Set[b]):
    h, g, a0, b0, a1, b1 = given(is_measure(D, m), is_measure(E, k), A0 in D, B0 in E, A in D, B in E)
    show(has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0, k(B0 & B) * m(A0 & A)))
    e1: B0 & B in E = measure_inter(g, b0, b1)
    e2: 0 <= k(B0 & B) = measure_nonneg(g, e1)
    e3: A0 & A in D = measure_inter(h, a0, a1)
    z = L.conjD2(measure_empty(g))
    f = lebesgue_integral_indicator(h, e3, e2)
    for x in a:
        i1: (x in A0 & A) == ((x in A0) & (x in A)) = L.member_inter_iff
        for y in b:
            j1: (y in {y for y in b if (x in A0) & (y in B0)}) == ((x in A0) & (y in B0)) = L.member_collect
            j2: (y in {y for y in b if (x in A0) & (y in B0)} & B) == ((y in {y for y in b if (x in A0) & (y in B0)}) & (y in B)) = L.member_inter_iff
            j3: (y in B0 & B) == ((y in B0) & (y in B)) = L.member_inter_iff
            j4: ~(y in Set[b]()) = L.member_empty
        if x in A:
            u: x in A
            u1: (k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0) == k({y for y in b if (x in A0) & (y in B0)} & B) = L.if_P1(u)
            if x in A0:
                v: x in A0
                for y in b:
                    j5: (y in {y for y in b if (x in A0) & (y in B0)} & B) == (y in B0 & B) = by(auto, j1(y), j2(y), j3(y), v)
                q: {y for y in b if (x in A0) & (y in B0)} & B == B0 & B = L.member_ext(j5)
                v1: k({y for y in b if (x in A0) & (y in B0)} & B) == k(B0 & B) == k(B0 & B) = by(q, L.eq_refl)
                v2: x in A0 & A = by(auto, i1, u, v)
                v3: (k(B0 & B) if x in A0 & A else 0) == k(B0 & B) = L.if_P1(v2)
                r: (k(B0 & B) if x in A0 & A else 0) == (k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0) = linarith(u1, v1, v3)
            else:
                v: ~(x in A0)
                for y in b:
                    j5: (y in {y for y in b if (x in A0) & (y in B0)} & B) == (y in Set[b]()) = by(auto, j1(y), j2(y), j4(y), v)
                q: {y for y in b if (x in A0) & (y in B0)} & B == Set[b]() = L.member_ext(j5)
                v1: k({y for y in b if (x in A0) & (y in B0)} & B) == k(Set[b]()) == k(Set[b]()) = by(q, L.eq_refl)
                v2: ~(x in A0 & A) = by(auto, i1, v)
                v3: (k(B0 & B) if x in A0 & A else 0) == 0 = L.if_not_P1(v2)
                r: (k(B0 & B) if x in A0 & A else 0) == (k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0) = linarith(u1, v1, v3, z)
        else:
            u: ~(x in A)
            u1: (k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0) == 0 = L.if_not_P1(u)
            v2: ~(x in A0 & A) = by(auto, i1, u)
            v3: (k(B0 & B) if x in A0 & A else 0) == 0 = L.if_not_P1(v2)
            r: (k(B0 & B) if x in A0 & A else 0) == (k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0) = linarith(u1, v3)
    rf: k(B0 & B) * m(A0 & A) == k(B0 & B) * m(A0 & A) = L.eq_refl
    return lint_same(f, r, rf)

@theorem(theory='measures')
def measure_product_rectangle(D: Set[Set[a]], m: "'a set ⇒ real", E: Set[Set[b]], k: "'b set ⇒ real", A0: Set[a], B0: Set[b]):
    "A rectangle has the product of the measures of its sides."
    h, g, a0, b0 = given(is_measure(D, m), is_measure(E, k), A0 in D, B0 in E)
    show(has_product(D, m, E, k, lambda x, y: (x in A0) & (y in B0), k(B0) * m(A0)))
    j: joint_event(measurable_sets(D), measurable_sets(E), lambda x, y: (x in A0) & (y in B0)) = L.joint_event_rectangle(sigma_algebra_measurable_sets(h), sigma_algebra_measurable_sets(g), measure_measurable_finite(h, a0), measure_measurable_finite(g, b0))
    p0: 0 <= k(B0) = measure_nonneg(g, b0)
    for A in sets:
        for B in setsb:
            if A in D:
                a1: A in D
                if B in E:
                    b1: B in E
                    f = measure_rect_part(h, g, a0, b0, a1, b1)
                    e1: B0 & B in E = measure_inter(g, b0, b1)
                    e3: A0 & A in D = measure_inter(h, a0, a1)
                    for y in b:
                        s0: (y in B0 & B) == ((y in B0) & (y in B)) = L.member_inter_iff
                        s1: implies(y in B0 & B, y in B0) = by(auto, s0)
                    for x in a:
                        t0: (x in A0 & A) == ((x in A0) & (x in A)) = L.member_inter_iff
                        t1: implies(x in A0 & A, x in A0) = by(auto, t0)
                    l1: k(B0 & B) <= k(B0) = measure_mono(g, e1, b0, s1)
                    l2: m(A0 & A) <= m(A0) = measure_mono(h, e3, a0, t1)
                    q0: 0 <= m(A0 & A) = measure_nonneg(h, e3)
                    l3: k(B0 & B) * m(A0 & A) <= k(B0) * m(A0 & A) = L.mul_right(l1, q0)
                    l4: k(B0) * m(A0 & A) <= k(B0) * m(A0) = L.real_le_lmul(p0, l2)
                    l5: k(B0 & B) * m(A0 & A) <= k(B0) * m(A0) = linarith(l3, l4)
                    ex: any((s <= k(B0) * m(A0)) & has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0, s) for s in real) = by(L.conjI(l5, f), witness=k(B0 & B) * m(A0 & A))
                ex1: implies(B in E, any((s <= k(B0) * m(A0)) & has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0, s) for s in real)) = auto
    f0 = measure_rect_part(h, g, a0, b0, a0, b0)
    for y in b:
        s0: (y in B0 & B0) == ((y in B0) & (y in B0)) = L.member_inter_iff
        s1: (y in B0 & B0) == (y in B0) = by(auto, s0)
    for x in a:
        t0: (x in A0 & A0) == ((x in A0) & (x in A0)) = L.member_inter_iff
        t1: (x in A0 & A0) == (x in A0) = by(auto, t0)
    q1: B0 & B0 == B0 = L.member_ext(s1)
    q2: A0 & A0 == A0 = L.member_ext(t1)
    f1: has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) & (y in B0)} & B0) if x in A0 else 0, k(B0) * m(A0)) = by(q1, q2, f0)
    for d in real:
        if all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0, s), s <= d))) for A in sets for B in setsb for s in real):
            hd: all(implies(A in D, implies(B in E, implies(has_lebesgue_integral(D, m, lambda x: k({y for y in b if (x in A0) & (y in B0)} & B) if x in A else 0, s), s <= d))) for A in sets for B in setsb for s in real)
            hd1 = hd(A0, B0, k(B0) * m(A0))
            low: k(B0) * m(A0) <= d = by(blast, hd1, a0, b0, f1)
    return by(L.has_product_def, L.conjI(j, L.conjI(ex1, low)))


@theorem(theory='measures')
def measure_on_parts(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real"):
    h = given(measure_on(M, D, m))
    show(is_measure(D, m) & (sigma_algebra(M) & (all(implies(A in D, A in M) for A in sets) & all(implies(A in M, implies(B in D, A & B in D)) for A in sets for B in sets))))
    return by(L.measure_on_def, h)

@theorem(theory='measures')
def measure_on_intro(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real"):
    h, s, sub, i = given(is_measure(D, m), sigma_algebra(M), all(implies(A in D, A in M) for A in sets), all(implies(A in M, implies(B in D, A & B in D)) for A in sets for B in sets))
    show(measure_on(M, D, m))
    return by(L.measure_on_def, L.conjI(h, L.conjI(s, L.conjI(sub, i))))

@theorem(theory='measures')
def measure_on_measurable_sets(D: Set[Set[a]], m: "'a set ⇒ real"):
    "Without a sigma algebra of your own, the measurable sets are used."
    h = given(is_measure(D, m))
    show(measure_on(measurable_sets(D), D, m))
    s = sigma_algebra_measurable_sets(h)
    for A in sets:
        if A in D:
            hA: A in D
            for B in sets:
                if B in D:
                    hB: B in D
                    i1: A & B in D = measure_inter(h, hA, hB)
                i2: implies(B in D, A & B in D) = auto
            i3: A in measurable_sets(D) = by(auto, measure_measurable_in(D=D, A=A), i2)
        sub: implies(A in D, A in measurable_sets(D)) = auto
    for A in sets:
        if A in measurable_sets(D):
            x: A in measurable_sets(D)
            y: all(implies(C in D, A & C in D) for C in sets) = by(auto, measure_measurable_in(D=D, A=A), x)
            for B in sets:
                if B in D:
                    hB: B in D
                    y1: A & B in D = by(y, hB)
                y2: implies(B in D, A & B in D) = auto
        for B in sets:
            i: implies(A in measurable_sets(D), implies(B in D, A & B in D)) = auto
    return measure_on_intro(h, s, sub, i)

@theorem(theory='measures')
def measure_on_largest(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", A: Set[a]):
    "The measurable sets are the largest sigma algebra that fits a measure."
    h, hA = given(measure_on(M, D, m), A in M)
    show(A in measurable_sets(D))
    p = measure_on_parts(h)
    i = L.conjD2(L.conjD2(L.conjD2(p)))
    for B in sets:
        if B in D:
            hB: B in D
            y: A & B in D = by(i, hA, hB)
        z: implies(B in D, A & B in D) = auto
    return by(auto, measure_measurable_in(D=D, A=A), z)

@theorem(theory='measures')
def random_var_measurable_sets(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "An integrable function is a random variable of the measurable sets."
    h = given(has_lebesgue_integral(D, m, X, r))
    show(random_var(measurable_sets(D), X))
    g = lint_measure(h)
    U, u1 = choose(lint_parts(h))
    V, u2 = choose(u1)
    p, u3 = choose(u2)
    q, u4 = choose(u3)
    u = L.conjI(L.conjD1(u4), L.conjD2(u4))
    a1 = L.conjD1(L.conjD1(u))
    a2 = L.conjD2(L.conjD1(u))
    la1 = L.conjD1(L.conjD1(L.conjD2(u)))
    la2 = L.conjD2(L.conjD1(L.conjD2(u)))
    ga = L.conjD2(L.conjD2(L.conjD2(L.conjD2(u))))
    for c in real:
        for B in sets:
            if B in D:
                hB: B in D
                sg = measure_cut_sigma(g, hB)
                r1 = measure_cut_rv(g, hB, a1, la1)
                r2 = measure_cut_rv(g, hB, a2, la2)
                r3 = L.rv_sub(sg, r1, r2)
                for w in a:
                    x7: (X(w) == U(w) - V(w)) & (abs(X(w)) == U(w) + V(w)) = ga
                    x8: U(w) - V(w) == X(w) = linarith(L.conjD1(x7))
                r4: random_var(cut_sets(D, B), X) = L.rv_same(r3, x8)
                r5: {w for w in a if X(w) <= c} in cut_sets(D, B) = L.rv_le(r4)
            r6: implies(B in D, {w for w in a if X(w) <= c} in cut_sets(D, B)) = auto
        r7: {w for w in a if X(w) <= c} in measurable_sets(D) = by(auto, measure_measurable_cut(D=D, A={w for w in a if X(w) <= c}), r6)
    return by(L.random_var_def, r7)

@theorem(theory='measures')
def has_integral_on_parts(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    h = given(has_integral_on(M, D, m, X, r))
    show(measure_on(M, D, m) & (random_var(M, X) & has_lebesgue_integral(D, m, X, r)))
    return by(L.has_integral_on_def, h)

@theorem(theory='measures')
def has_integral_on_intro(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    h, x, i = given(measure_on(M, D, m), random_var(M, X), has_lebesgue_integral(D, m, X, r))
    show(has_integral_on(M, D, m, X, r))
    return by(L.has_integral_on_def, L.conjI(h, L.conjI(x, i)))

@theorem(theory='measures')
def has_integral_on_measurable_sets(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "The simple integral is the exact one with the measurable sets."
    show(has_integral_on(measurable_sets(D), D, m, X, r) == has_lebesgue_integral(D, m, X, r))
    if has_integral_on(measurable_sets(D), D, m, X, r):
        h: has_integral_on(measurable_sets(D), D, m, X, r)
        one: has_lebesgue_integral(D, m, X, r) = L.conjD2(L.conjD2(has_integral_on_parts(h)))
    if has_lebesgue_integral(D, m, X, r):
        k: has_lebesgue_integral(D, m, X, r)
        two: has_integral_on(measurable_sets(D), D, m, X, r) = has_integral_on_intro(measure_on_measurable_sets(lint_measure(k)), random_var_measurable_sets(k), k)
    return by(auto, one, two)

@theorem(theory='measures')
def has_integral_on_value(M: Set[Set[a]], N: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, s: real):
    "The value of the integral does not depend on the sigma algebra."
    h, k = given(has_integral_on(M, D, m, X, r), has_integral_on(N, D, m, X, s))
    show(r == s)
    return lebesgue_integral_unique(L.conjD2(L.conjD2(has_integral_on_parts(h))), L.conjD2(L.conjD2(has_integral_on_parts(k))))

@theorem(theory='measures')
def has_integral_on_add(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    h, k = given(has_integral_on(M, D, m, X, r), has_integral_on(M, D, m, Y, s))
    show(has_integral_on(M, D, m, lambda w: X(w) + Y(w), r + s))
    p = has_integral_on_parts(h)
    q = has_integral_on_parts(k)
    o = L.conjD1(p)
    sg = L.conjD1(L.conjD2(measure_on_parts(o)))
    rv = L.rv_add(sg, L.conjD1(L.conjD2(p)), L.conjD1(L.conjD2(q)))
    i = lebesgue_integral_add(L.conjD2(L.conjD2(p)), L.conjD2(L.conjD2(q)))
    return has_integral_on_intro(o, rv, i)

@theorem(theory='measures')
def has_integral_on_scale(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real, c: real):
    h = given(has_integral_on(M, D, m, X, r))
    show(has_integral_on(M, D, m, lambda w: c * X(w), c * r))
    p = has_integral_on_parts(h)
    o = L.conjD1(p)
    sg = L.conjD1(L.conjD2(measure_on_parts(o)))
    rv = L.rv_scale(sg, L.conjD1(L.conjD2(p)), c=c)
    i = lebesgue_integral_scale(L.conjD2(L.conjD2(p)), c=c)
    return has_integral_on_intro(o, rv, i)

@theorem(theory='measures')
def has_integral_on_mono(M: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    h, k, le = given(has_integral_on(M, D, m, X, r), has_integral_on(M, D, m, Y, s), all(X(w) <= Y(w) for w in a))
    show(r <= s)
    return lebesgue_integral_mono(L.conjD2(L.conjD2(has_integral_on_parts(h))), L.conjD2(L.conjD2(has_integral_on_parts(k))), le)

@theorem(theory='measures')
def measure_on_prob(M: Set[Set[a]], P: "'a set ⇒ real"):
    "A probability space is a measure on its sigma algebra with total mass 1."
    show(prob_space(M, P) == (measure_on(M, M, P) & (P(Set[a].univ) == 1)))
    if prob_space(M, P):
        h: prob_space(M, P)
        k = is_measure_prob_space(h)
        g = L.conjD1(L.conjD1(k))
        sg = L.prob_space_sigma(h)
        for A in sets:
            sub: implies(A in M, A in M) = auto
            for B in sets:
                if A in M:
                    hA: A in M
                    if B in M:
                        hB: B in M
                        i1: A & B in M = measure_inter(g, hA, hB)
                i: implies(A in M, implies(B in M, A & B in M)) = auto
        o = measure_on_intro(g, sg, sub, i)
        one = L.conjI(o, L.conjD2(k))
    if measure_on(M, M, P) & (P(Set[a].univ) == 1):
        y: measure_on(M, M, P) & (P(Set[a].univ) == 1)
        p = measure_on_parts(L.conjD1(y))
        sg = L.conjD1(L.conjD2(p))
        u: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(sg))
        two: prob_space(M, P) = prob_space_of_is_measure(L.conjD1(p), u, L.conjD2(y))
    return by(auto, one, two)

@theorem(theory='measures')
def has_expect_integral_on(M: Set[Set[a]], P: "'a set ⇒ real", X: Fn[a, real], r: real):
    "The expectation of ``probability`` is this integral for a measure of total mass 1."
    show(has_expect(M, P, X, r) == (has_integral_on(M, M, P, X, r) & (P(Set[a].univ) == 1)))
    if has_expect(M, P, X, r):
        h: has_expect(M, P, X, r)
        d = L.has_expect_def(h)
        sp = L.conjD1(d)
        rv = L.conjD1(L.conjD2(d))
        k: has_lebesgue_integral(M, P, X, r) & ((Set[a].univ in M) & (P(Set[a].univ) == 1)) = by(auto, has_expect_lebesgue(M, P, X, r), h)
        e: (measure_on(M, M, P) & (P(Set[a].univ) == 1)) = by(auto, measure_on_prob(M, P), sp)
        i = has_integral_on_intro(L.conjD1(e), rv, L.conjD1(k))
        one = L.conjI(i, L.conjD2(e))
    if has_integral_on(M, M, P, X, r) & (P(Set[a].univ) == 1):
        y: has_integral_on(M, M, P, X, r) & (P(Set[a].univ) == 1)
        p = has_integral_on_parts(L.conjD1(y))
        o = L.conjD1(p)
        sg = L.conjD1(L.conjD2(measure_on_parts(o)))
        u: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(sg))
        z = L.conjI(L.conjD2(L.conjD2(p)), L.conjI(u, L.conjD2(y)))
        two: has_expect(M, P, X, r) = by(auto, has_expect_lebesgue(M, P, X, r), z)
    return by(auto, one, two)

# Partial information: a sigma algebra F inside M.

@theorem(theory='measures')
def measure_sigma_inter(F: Set[Set[a]], A: Set[a], B: Set[a]):
    s, hA, hB = given(sigma_algebra(F), A in F, B in F)
    show(A & B in F)
    a1: {w for w in a if w in A} in F = L.event_member(hA)
    a2: {w for w in a if w in B} in F = L.event_member(hB)
    k: {w for w in a if (w in A) & (w in B)} in F = L.event_and(s, a1, a2)
    for w in a:
        c1: (w in {w for w in a if (w in A) & (w in B)}) == ((w in A) & (w in B)) = L.member_collect
        c2: (w in A & B) == ((w in A) & (w in B)) = L.member_inter_iff
        e: (w in {w for w in a if (w in A) & (w in B)}) == (w in A & B) = by(auto, c1, c2)
    return L.event_eq(k, e)

@theorem(theory='measures')
def measure_sigma_diff(F: Set[Set[a]], A: Set[a], B: Set[a]):
    s, hA, hB = given(sigma_algebra(F), A in F, B in F)
    show(diff(A, B) in F)
    a1: {w for w in a if w in A} in F = L.event_member(hA)
    a2: {w for w in a if w in B} in F = L.event_member(hB)
    a3 = L.event_not(s, a2)
    k: {w for w in a if (w in A) & ~(w in B)} in F = L.event_and(s, a1, a3)
    for w in a:
        c1: (w in {w for w in a if (w in A) & ~(w in B)}) == ((w in A) & ~(w in B)) = L.member_collect
        c2: (w in diff(A, B)) == ((w in A) & ~(w in B)) = L.member_diff
        e: (w in {w for w in a if (w in A) & ~(w in B)}) == (w in diff(A, B)) = by(auto, c1, c2)
    return L.event_eq(k, e)

@theorem(theory='measures')
def measure_on_sub(M: Set[Set[a]], F: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real"):
    "A measure restricted to a smaller sigma algebra."
    h, sg, sub = given(measure_on(M, D, m), sigma_algebra(F), all(implies(A in F, A in M) for A in sets))
    show(measure_on(F, F & D, m))
    p = measure_on_parts(h)
    g = L.conjD1(p)
    mi = L.conjD2(L.conjD2(L.conjD2(p)))
    sd = L.sigma_algebra_def(sg)
    u: Set[a].univ in F = L.conjD1(sd)
    for A in sets:
        mem: (A in F & D) == ((A in F) & (A in D)) = L.member_inter_iff
    for x in a:
        d1: ~(x in Set[a]()) = L.member_empty
        d4: x in Set[a].univ = L.member_univ
        d2: (x in diff(Set[a].univ, Set[a].univ)) == ((x in Set[a].univ) & ~(x in Set[a].univ)) = L.member_diff
        d3: (x in diff(Set[a].univ, Set[a].univ)) == (x in Set[a]()) = by(auto, d1, d2, d4)
    ee: diff(Set[a].univ, Set[a].univ) == Set[a]() = L.member_ext(d3)
    e1: Set[a]() in F = by(ee, measure_sigma_diff(sg, u, u))
    em = measure_empty(g)
    z1: Set[a]() in F & D = by(auto, mem(Set[a]()), e1, L.conjD1(em))
    z2: m(Set[a]()) == 0 = L.conjD2(em)
    for A in sets:
        if A in F & D:
            y: A in F & D
            y1: A in D = by(auto, mem(A), y)
            y2: 0 <= m(A) = measure_nonneg(g, y1)
        z3: implies(A in F & D, 0 <= m(A)) = auto
    for A in sets:
        for B in sets:
            if A in F & D:
                y: A in F & D
                if B in F & D:
                    k: B in F & D
                    y1: A in F = by(auto, mem(A), y)
                    y2: A in D = by(auto, mem(A), y)
                    k1: B in F = by(auto, mem(B), k)
                    k2: B in D = by(auto, mem(B), k)
                    d1: diff(A, B) in F = measure_sigma_diff(sg, y1, k1)
                    d2: diff(A, B) in D = measure_diff(g, y2, k2)
                    d3: diff(A, B) in F & D = by(auto, mem(diff(A, B)), d1, d2)
            z4: implies(A in F & D, implies(B in F & D, diff(A, B) in F & D)) = auto
    for S in setseqs:
        if all(S(n) in F & D for n in nat):
            s1: all(S(n) in F & D for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a):
                dj: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a)
                if any(all(psum(lambda n: m(S(n)), k) <= b for k in nat) for b in real):
                    bd: any(all(psum(lambda n: m(S(n)), k) <= b for k in nat) for b in real)
                    for n in nat:
                        q1: S(n) in F & D = s1
                        q2: S(n) in F = by(auto, mem(S(n)), q1)
                        q3: S(n) in D = by(auto, mem(S(n)), q1)
                    b, hb = choose(bd)
                    c = measure_count(g, q3, dj, hb)
                    f1: {w for w in a if any(w in S(n) for n in nat)} in F = by(blast, sd, q2)
                    f2: {w for w in a if any(w in S(n) for n in nat)} in F & D = by(auto, mem({w for w in a if any(w in S(n) for n in nat)}), f1, L.conjD1(c))
                    f3 = L.conjI(f2, L.conjD2(c))
                t5: implies(any(all(psum(lambda n: m(S(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in S(n) for n in nat)} in F & D) & seq_lim(psum(lambda n: m(S(n))), m({w for w in a if any(w in S(n) for n in nat)}))) = auto
            t6: implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: m(S(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in S(n) for n in nat)} in F & D) & seq_lim(psum(lambda n: m(S(n))), m({w for w in a if any(w in S(n) for n in nat)})))) = auto
        t7: implies(all(S(n) in F & D for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: m(S(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in S(n) for n in nat)} in F & D) & seq_lim(psum(lambda n: m(S(n))), m({w for w in a if any(w in S(n) for n in nat)}))))) = auto
    conj = L.conjI(z1, L.conjI(z2, L.conjI(z3, L.conjI(z4, t7))))
    gs: is_measure(F & D, m) = by(L.is_measure_def, conj)
    for A in sets:
        if A in F & D:
            y: A in F & D
            y1: A in F = by(auto, mem(A), y)
        sub2: implies(A in F & D, A in F) = auto
    for A in sets:
        for B in sets:
            if A in F:
                hA: A in F
                if B in F & D:
                    k: B in F & D
                    k1: B in F = by(auto, mem(B), k)
                    k2: B in D = by(auto, mem(B), k)
                    j1: A & B in F = measure_sigma_inter(sg, hA, k1)
                    j0: A in M = by(sub, hA)
                    j2: A & B in D = by(mi, j0, k2)
                    j3: A & B in F & D = by(auto, mem(A & B), j1, j2)
            i: implies(A in F, implies(B in F & D, A & B in F & D)) = auto
    return measure_on_intro(gs, sg, sub2, i)

@theorem(theory='measures')
def measure_simple_sub(D: Set[Set[a]], E: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], s: real):
    "A simple variable of fewer sets is one of more sets."
    z, sub = given(simple_var(E, m, Z, s), all(implies(A in E, A in D) for A in sets))
    show(simple_var(D, m, Z, s))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    x5 = L.conjD2(x4)
    xv = L.conjD1(x5)
    xs = L.conjD2(x5)
    for i in nat:
        ei: A(i) in E = ea
        di: A(i) in D = by(sub, ei)
    return L.simple_varI(c0, di, xv, xs)

@theorem(theory='measures')
def measure_simple_support(D: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], s: real):
    "A simple variable vanishes outside a set of finite measure."
    h, z = given(is_measure(D, m), simple_var(D, m, Z, s))
    show(any((E in D) & all(implies(~(w in E), Z(w) == 0) for w in a) for E in sets))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    xv = L.conjD1(L.conjD2(x4))

    E = {w for w in a if any((k < n) & (w in A(k)) for k in nat)}

    b = measure_before(h, ea, n=n)
    eE: E in D = L.conjD1(b)
    for w in a:
        e1: (w in E) == any((k < n) & (w in A(k)) for k in nat) = L.member_collect
        if ~(w in E):
            y: ~(w in E)
            for i in nat:
                if i < n:
                    l: i < n
                    if w in A(i):
                        k: w in A(i)
                        k1: any((k < n) & (w in A(k)) for k in nat) = by(L.conjI(l, k), witness=i)
                        no: False = by(auto, e1, k1, y)
                    nk: ~(w in A(i)) = auto
                    t: (c(i) if w in A(i) else 0) == 0 = L.if_not_P1(nk)
                g: implies(i < n, (c(i) if w in A(i) else 0) == real(0)) = auto
                zz: real(0) == 0 = auto
            p1: psum(lambda i: c(i) if w in A(i) else 0, n) == psum(lambda i: real(0), n) = L.psum_cong(g)
            p2: psum(lambda i: real(0), n) == 0 = L.psum_zero(zz)
            v0: Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
            r: Z(w) == 0 = linarith(v0, p1, p2)
        out: implies(~(w in E), Z(w) == 0) = auto
    return by(L.conjI(eE, out), witness=E)

@theorem(theory='measures')
def measure_simple_restrict(D: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], s: real, G: Set[a]):
    h, z, eG = given(is_measure(D, m), simple_var(D, m, Z, s), G in D)
    show(any(simple_var(D, m, lambda w: Z(w) if w in G else 0, t) for t in real))
    x0 = L.simple_var_def(z)
    n, x1 = choose(x0)
    c, x2 = choose(x1)
    A, x3 = choose(x2)
    c0 = L.conjD1(x3)
    x4 = L.conjD2(x3)
    ea = L.conjD1(x4)
    xv = L.conjD1(L.conjD2(x4))

    def B(i: nat):
        return A(i) & G

    t: psum(lambda i: c(i) * m(A(i) & G), n) == psum(lambda i: c(i) * m(B(i)), n) = auto
    for i in nat:
        ei: A(i) in D = ea
        bi: B(i) in D = measure_inter(h, ei, eG)
    for w in a:
        for i in nat:
            y1: (w in A(i) & G) == ((w in A(i)) & (w in G)) = L.member_inter_iff
        v0: Z(w) == psum(lambda i: c(i) if w in A(i) else 0, n) = xv
        if w in G:
            y: w in G
            for i in nat:
                y2: (w in B(i)) == (w in A(i)) = by(auto, y, y1(i))
                y3: (c(i) if w in B(i) else 0) == (c(i) if w in A(i) else 0) == (c(i) if w in A(i) else 0) = by(y2, L.eq_refl)
                y4: implies(i < n, (c(i) if w in B(i) else 0) == (c(i) if w in A(i) else 0)) = by(auto, y3)
            y5: psum(lambda i: c(i) if w in B(i) else 0, n) == psum(lambda i: c(i) if w in A(i) else 0, n) = L.psum_cong(y4)
            y6: (Z(w) if w in G else 0) == Z(w) = L.if_P1(y)
            v: (Z(w) if w in G else 0) == psum(lambda i: c(i) if w in B(i) else 0, n) = linarith(v0, y5, y6)
        else:
            y: ~(w in G)
            for i in nat:
                y2: ~(w in B(i)) = by(auto, y, y1(i))
                y3: (c(i) if w in B(i) else 0) == 0 = L.if_not_P1(y2)
            y5: psum(lambda i: c(i) if w in B(i) else 0, n) == 0 = L.psum_zero(y3)
            y6: (Z(w) if w in G else 0) == 0 = L.if_not_P1(y)
            v: (Z(w) if w in G else 0) == psum(lambda i: c(i) if w in B(i) else 0, n) = linarith(y5, y6)
    q: psum(lambda i: c(i) * m(B(i)), n) == psum(lambda i: c(i) * m(B(i)), n) = L.eq_refl
    r: simple_var(D, m, lambda w: Z(w) if w in G else 0, psum(lambda i: c(i) * m(B(i)), n)) = L.simple_varI(c0, bi, v, q)
    return by(r, witness=psum(lambda i: c(i) * m(B(i)), n))

@theorem(theory='measures')
def measure_le_all(x: real, y: real, c: real):
    "x is at most y if it is within every small multiple of c."
    c0, k = given(0 <= c, all(implies(0 < d, x <= y + d * c) for d in real))
    show(x <= y)
    if ~(x <= y):
        n: ~(x <= y)
        g: 0 < x - y = linarith(n)
        cp: 0 < c + 1 = linarith(c0)
        d0: 0 < (x - y) / (c + 1) = L.real_lt_div(g, cp)
        k1: x <= y + (x - y) / (c + 1) * c = by(k, d0)
        nz: ~(c + 1 == 0) = linarith(cp)
        e: (x - y) / (c + 1) * (c + 1) == x - y = L.real_div_rmul(nz)
        e2: (x - y) / (c + 1) * (c + 1) == (x - y) / (c + 1) * c + (x - y) / (c + 1) = ring
        bad: False = linarith(k1, e, e2, d0)
    return auto

@theorem(theory='measures')
def measure_simple_le_sub(D: Set[Set[a]], E: Set[Set[a]], m: "'a set ⇒ real", Z: Fn[a, real], U: Fn[a, real], s: real, q: real):
    "A simple variable below a variable with level sets in the smaller family is no larger than its integral there."
    h, g, sub, z, le, pos, lv, ex = given(is_measure(D, m), is_measure(E, m), all(implies(A in E, A in D) for A in sets), simple_var(D, m, Z, s), all(Z(w) <= U(w) for w in a), all(0 <= U(w) for w in a), all(implies(0 < c, {w for w in a if c <= U(w)} in E) for c in real), expect_pos(E, m, U, q))
    show(s <= q)
    Es, hEs = choose(measure_simple_support(h, z))
    eEs = L.conjD1(hEs)
    off = L.conjD2(hEs)
    K, hK = choose(L.simple_bounds(z))
    q0: 0 <= q = measure_pos_nonneg(g, ex, pos)
    mEs: 0 <= m(Es) = measure_nonneg(h, eEs)
    for d in real:
        if 0 < d:
            dp: 0 < d
            G = {w for w in a if d <= U(w)}
            eG: {w for w in a if d <= U(w)} in E = by(lv, dp)
            eGD: {w for w in a if d <= U(w)} in D = by(sub, eG)
            mG: 0 <= m(G) = measure_nonneg(h, eGD)

            t, hz1 = choose(measure_simple_restrict(h, z, eGD))
            d0: 0 <= d = linarith(dp)
            ind: simple_var(D, m, lambda w: d if w in Es else 0, d * m(Es)) = L.simple_indicator(eEs, d0)
            sm = L.simple_add(hz1, ind)
            for w in a:
                inG: (w in G) == (d <= U(w)) = L.member_collect
                zl: Z(w) <= U(w) = le
                if w in G:
                    y: w in G
                    r1: (Z(w) if w in G else 0) == Z(w) = L.if_P1(y)
                    if w in Es:
                        v: w in Es
                        r2: (d if w in Es else 0) == d = L.if_P1(v)
                        k: Z(w) <= (Z(w) if w in G else 0) + (d if w in Es else 0) = linarith(r1, r2, d0)
                    else:
                        v: ~(w in Es)
                        r2: (d if w in Es else 0) == 0 = L.if_not_P1(v)
                        k: Z(w) <= (Z(w) if w in G else 0) + (d if w in Es else 0) = linarith(r1, r2)
                else:
                    y: ~(w in G)
                    r1: (Z(w) if w in G else 0) == 0 = L.if_not_P1(y)
                    nd: ~(d <= U(w)) = by(auto, inG, y)
                    if w in Es:
                        v: w in Es
                        r2: (d if w in Es else 0) == d = L.if_P1(v)
                        k: Z(w) <= (Z(w) if w in G else 0) + (d if w in Es else 0) = linarith(r1, r2, nd, zl)
                    else:
                        v: ~(w in Es)
                        r2: (d if w in Es else 0) == 0 = L.if_not_P1(v)
                        z0: Z(w) == 0 = by(off, v)
                        k: Z(w) <= (Z(w) if w in G else 0) + (d if w in Es else 0) = linarith(r1, r2, z0)
            st: s <= t + d * m(Es) = measure_simple_below(h, z, sm, k)
            if m(G) == 0:
                o: m(G) == 0

                def Kf(w: a):
                    return K if w in G else 0

                for w in a:
                    bz: 0 <= Z(w) and Z(w) <= K = hK
                    if w in G:
                        y: w in G
                        r1: (Z(w) if w in G else 0) == Z(w) = L.if_P1(y)
                        r2: (K if w in G else 0) == K = L.if_P1(y)
                        c1: (Z(w) if w in G else 0) <= (K if w in G else 0) = linarith(r1, r2, L.conjD2(bz))
                    else:
                        y: ~(w in G)
                        r1: (Z(w) if w in G else 0) == 0 = L.if_not_P1(y)
                        r2: (K if w in G else 0) == 0 = L.if_not_P1(y)
                        c1: (Z(w) if w in G else 0) <= (K if w in G else 0) = linarith(r1, r2)
                if any(w in G for w in a):
                    ne: any(w in G for w in a)
                    w0, hw = choose(ne)
                    bz0: 0 <= Z(w0) and Z(w0) <= K = hK
                    Kp: 0 <= K = linarith(L.conjD1(bz0), L.conjD2(bz0))
                    kk: simple_var(D, m, lambda w: K if w in G else 0, K * m(G)) = L.simple_indicator(eGD, Kp)
                    tk: t <= K * m(G) = measure_simple_below(h, hz1, kk, c1)
                    km: K * m(G) == K * 0 == 0 = by(o, ring)
                    tq1: t <= q = linarith(tk, km, q0)
                else:
                    ne: ~any(w in G for w in a)
                    for w in a:
                        nw: ~(w in G) = by(blast, ne)
                        zz: (Z(w) if w in G else 0) == 0 = L.if_not_P1(nw)
                        zle: (Z(w) if w in G else 0) <= real(0) = linarith(zz)
                    zs: simple_var(D, m, lambda w: real(0), 0) = measure_zero_simple(h)
                    tk0: t <= 0 = measure_simple_below(h, hz1, zs, zle)
                    tq2: t <= q = linarith(tk0, q0)
                tq: t <= q = auto
            else:
                o: ~(m(G) == 0)
                gp: 0 < m(G) = by(arith, o, mG)
                sp = measure_cut_space(g, eG, gp)
                sc = L.prob_space_sigma(sp)
                ur = measure_cut_rv(g, eG, pos, lv)

                def X(w: a):
                    return min(U(w), K)

                xr = L.rv_min(sc, ur, L.rv_const(sc, c=K))
                if any(w in G for w in a):
                    ne: any(w in G for w in a)
                    w0, hw = choose(ne)
                    bz0: 0 <= Z(w0) and Z(w0) <= K = hK
                    Kp: 0 <= K = linarith(L.conjD1(bz0), L.conjD2(bz0))
                    for w in a:
                        u0: 0 <= U(w) = pos
                        x0: 0 <= min(U(w), K) = by(linarith, u0, Kp)
                        xk: min(U(w), K) <= K = by(linarith)
                        bz: 0 <= Z(w) and Z(w) <= K = hK
                        zl: Z(w) <= U(w) = le
                        zx: Z(w) <= min(U(w), K) = by(linarith, zl, L.conjD2(bz))
                    for e in real:
                        if 0 < e:
                            ep: 0 < e
                            arch: all(any(y < real(N) * e for N in nat) for y in real) = L.real_arch(ep)
                            ex2: any(K < real(N) * e for N in nat) = by(arch)
                            N, hN = choose(ex2)
                            lay = L.layers(sp, xr, x0, ep, N=N)
                            W, l1 = choose(lay)
                            sw, l2 = choose(l1)
                            wv = L.conjD1(l2)
                            wc = L.conjD2(l2)
                            wd = measure_cut_to_simple(g, eG, gp, wv)
                            wD = measure_simple_sub(wd, sub)
                            for w in a:
                                cc: (real(N) * e <= min(U(w), K) and W(w) == real(N) * e) or (min(U(w), K) < real(N) * e and (W(w) <= min(U(w), K) and min(U(w), K) <= W(w) + e)) = wc
                                nb: ~(real(N) * e <= min(U(w), K)) = by(arith, xk, hN)
                                c3: W(w) <= min(U(w), K) and min(U(w), K) <= W(w) + e = by(auto, cc, nb)
                                wu: W(w) <= U(w) = by(linarith, L.conjD1(c3))
                                if w in G:
                                    y: w in G
                                    r1: (Z(w) if w in G else 0) == Z(w) = L.if_P1(y)
                                    r2: (W(w) if w in G else 0) == W(w) = L.if_P1(y)
                                    r3: (e if w in G else 0) == e = L.if_P1(y)
                                    m1: (Z(w) if w in G else 0) <= (W(w) if w in G else 0) + (e if w in G else 0) = linarith(r1, r2, r3, zx(w), L.conjD2(c3))
                                    m2: (W(w) if w in G else 0) <= U(w) = linarith(r2, wu)
                                else:
                                    y: ~(w in G)
                                    r1: (Z(w) if w in G else 0) == 0 = L.if_not_P1(y)
                                    r2: (W(w) if w in G else 0) == 0 = L.if_not_P1(y)
                                    r3: (e if w in G else 0) == 0 = L.if_not_P1(y)
                                    m1: (Z(w) if w in G else 0) <= (W(w) if w in G else 0) + (e if w in G else 0) = linarith(r1, r2, r3)
                                    u1: 0 <= U(w) = pos
                                    m2: (W(w) if w in G else 0) <= U(w) = linarith(r2, u1)
                            e0: 0 <= e = linarith(ep)
                            ie: simple_var(D, m, lambda w: e if w in G else 0, e * m(G)) = L.simple_indicator(eGD, e0)
                            sm2 = L.simple_add(wD, ie)
                            t1: t <= m(G) * sw + e * m(G) = measure_simple_below(h, hz1, sm2, m1)
                            t2: m(G) * sw <= q = L.expect_pos_ge(ex, wd, m2)
                            t3: t <= q + e * m(G) = linarith(t1, t2)
                        t4: implies(0 < e, t <= q + e * m(G)) = auto
                    tq1: t <= q = measure_le_all(mG, t4)
                else:
                    ne: ~any(w in G for w in a)
                    for w in a:
                        nw: ~(w in G) = by(blast, ne)
                        zz: (Z(w) if w in G else 0) == 0 = L.if_not_P1(nw)
                        zle: (Z(w) if w in G else 0) <= real(0) = linarith(zz)
                    zs: simple_var(D, m, lambda w: real(0), 0) = measure_zero_simple(h)
                    tk0: t <= 0 = measure_simple_below(h, hz1, zs, zle)
                    tq2: t <= q = linarith(tk0, q0)
                tq: t <= q = auto
            fin: s <= q + d * m(Es) = linarith(st, tq)
        all_d: implies(0 < d, s <= q + d * m(Es)) = auto
    return measure_le_all(mEs, all_d)

@theorem(theory='measures')
def measure_expect_pos_sub(D: Set[Set[a]], E: Set[Set[a]], m: "'a set ⇒ real", U: Fn[a, real], p: real):
    "A nonnegative variable with level sets in a smaller family has the same integral there."
    h, g, sub, pos, lv = given(is_measure(D, m), is_measure(E, m), all(implies(A in E, A in D) for A in sets), all(0 <= U(w) for w in a), all(implies(0 < c, {w for w in a if c <= U(w)} in E) for c in real))
    show(expect_pos(D, m, U, p) == expect_pos(E, m, U, p))
    zs: simple_var(E, m, lambda w: real(0), 0) = measure_zero_simple(g)
    for w in a:
        z0: real(0) <= U(w) = pos
    if expect_pos(D, m, U, p):
        hd: expect_pos(D, m, U, p)
        for Z in funs:
            for s in real:
                if simple_var(E, m, Z, s) & all(Z(w) <= U(w) for w in a):
                    y: simple_var(E, m, Z, s) & all(Z(w) <= U(w) for w in a)
                    zd: simple_var(D, m, Z, s) = measure_simple_sub(L.conjD1(y), sub)
                    up: s <= p = L.expect_pos_ge(hd, zd, L.conjD2(y))
        ex = lint_pos_exists(zs, z0, up)
        q, hq = choose(ex)
        eq = L.conjD1(hq)
        qp = L.conjD2(hq)
        for Z in funs:
            for s in real:
                if simple_var(D, m, Z, s) & all(Z(w) <= U(w) for w in a):
                    y: simple_var(D, m, Z, s) & all(Z(w) <= U(w) for w in a)
                    up2: s <= q = measure_simple_le_sub(h, g, sub, L.conjD1(y), L.conjD2(y), pos, lv, eq)
        pq: p <= q = L.expect_pos_least(hd, up2)
        e: q == p = linarith(pq, qp)
        one: expect_pos(E, m, U, p) = by(e, eq)
    if expect_pos(E, m, U, p):
        he: expect_pos(E, m, U, p)
        for Z in funs:
            for s in real:
                if simple_var(D, m, Z, s) & all(Z(w) <= U(w) for w in a):
                    y: simple_var(D, m, Z, s) & all(Z(w) <= U(w) for w in a)
                    up3: s <= p = measure_simple_le_sub(h, g, sub, L.conjD1(y), L.conjD2(y), pos, lv, he)
        zd0: simple_var(D, m, lambda w: real(0), 0) = measure_zero_simple(h)
        ex3 = lint_pos_exists(zd0, z0, up3)
        r, hr = choose(ex3)
        er = L.conjD1(hr)
        rp = L.conjD2(hr)
        for Z in funs:
            for s in real:
                if simple_var(E, m, Z, s) & all(Z(w) <= U(w) for w in a):
                    y: simple_var(E, m, Z, s) & all(Z(w) <= U(w) for w in a)
                    zd1: simple_var(D, m, Z, s) = measure_simple_sub(L.conjD1(y), sub)
                    up4: s <= r = L.expect_pos_ge(er, zd1, L.conjD2(y))
        pr: p <= r = L.expect_pos_least(he, up4)
        e2: r == p = linarith(pr, rp)
        two: expect_pos(D, m, U, p) = by(e2, er)
    return by(auto, one, two)

@theorem(theory='measures')
def has_integral_on_sub(M: Set[Set[a]], F: Set[Set[a]], D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "A variable of the smaller sigma algebra: integrate there or in the larger one."
    h, sg, sub, rv = given(measure_on(M, D, m), sigma_algebra(F), all(implies(A in F, A in M) for A in sets), random_var(F, X))
    show(has_integral_on(M, D, m, X, r) == has_integral_on(F, F & D, m, X, r))
    o = measure_on_sub(h, sg, sub)
    g = L.conjD1(measure_on_parts(h))
    ge = L.conjD1(measure_on_parts(o))
    sm = L.conjD1(L.conjD2(measure_on_parts(h)))
    for A in sets:
        mem: (A in F & D) == ((A in F) & (A in D)) = L.member_inter_iff
        sb: implies(A in F & D, A in D) = by(auto, mem)
    for c in real:
        x1: {w for w in a if X(w) <= c} in F = L.rv_le(rv)
        x2: {w for w in a if X(w) <= c} in M = by(sub, x1)
    xm: random_var(M, X) = by(L.random_var_def, x2)

    def up(w):
        return X(w) if 0 <= X(w) else 0

    def down(w):
        return 0 if 0 <= X(w) else -X(w)

    ru: random_var(F, lambda w: up(w)) = L.rv_up(sg, rv)
    rd: random_var(F, lambda w: down(w)) = L.rv_down(sg, rv)
    for w in a:
        b: (0 <= up(w) and 0 <= down(w)) and X(w) == up(w) - down(w) = L.part_bounds
        b1: 0 <= up(w) = L.conjD1(L.conjD1(b))
        b2: 0 <= down(w) = L.conjD2(L.conjD1(b))
    ld: level_sets(D, X) == all(implies(0 < c, ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D)) for c in real) = L.level_sets_def
    le: level_sets(F & D, X) == all(implies(0 < c, ({w for w in a if c <= X(w)} in F & D) & ({w for w in a if X(w) <= -c} in F & D)) for c in real) = L.level_sets_def
    for c in real:
        f1: {w for w in a if c <= X(w)} in F = L.rv_ge(sg, rv)
        f2: {w for w in a if X(w) <= -c} in F = L.rv_le(rv)
        m1: ({w for w in a if c <= X(w)} in F & D) == (({w for w in a if c <= X(w)} in F) & ({w for w in a if c <= X(w)} in D)) = L.member_inter_iff
        m2: ({w for w in a if X(w) <= -c} in F & D) == (({w for w in a if X(w) <= -c} in F) & ({w for w in a if X(w) <= -c} in D)) = L.member_inter_iff
    if level_sets(D, X):
        y: level_sets(D, X)
        y1: all(implies(0 < c, ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D)) for c in real) = by(ld, y)
        for c in real:
            if 0 < c:
                c0: 0 < c
                lz1: ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D) = by(y1, c0)
                lz2: ({w for w in a if c <= X(w)} in F & D) & ({w for w in a if X(w) <= -c} in F & D) = by(auto, lz1, f1(c), f2(c), m1(c), m2(c))
            lz3: implies(0 < c, ({w for w in a if c <= X(w)} in F & D) & ({w for w in a if X(w) <= -c} in F & D)) = auto
        fw: level_sets(F & D, X) = by(le, lz3)
    if level_sets(F & D, X):
        z: level_sets(F & D, X)
        z1: all(implies(0 < c, ({w for w in a if c <= X(w)} in F & D) & ({w for w in a if X(w) <= -c} in F & D)) for c in real) = by(le, z)
        for c in real:
            if 0 < c:
                c0: 0 < c
                e1: ({w for w in a if c <= X(w)} in F & D) & ({w for w in a if X(w) <= -c} in F & D) = by(z1, c0)
                e2: ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D) = by(auto, e1, m1(c), m2(c))
            e3: implies(0 < c, ({w for w in a if c <= X(w)} in D) & ({w for w in a if X(w) <= -c} in D)) = auto
        bw: level_sets(D, X) = by(ld, e3)
    lse: level_sets(D, X) == level_sets(F & D, X) = by(auto, fw, bw)
    for p in real:
        if level_sets(F & D, X):
            lvE: level_sets(F & D, X)
            for c in real:
                if 0 < c:
                    c0: 0 < c
                    lp = measure_level_parts(lvE, c0)
                    l1: {w for w in a if c <= up(w)} in F & D = L.conjD1(lp)
                l1a: implies(0 < c, {w for w in a if c <= up(w)} in F & D) = l1
                if 0 < c:
                    c0: 0 < c
                    lp2 = measure_level_parts(lvE, c0)
                    l2: {w for w in a if c <= down(w)} in F & D = L.conjD2(lp2)
            l2a: all(implies(0 < c, {w for w in a if c <= down(w)} in F & D) for c in real) = auto
            u0: expect_pos(D, m, lambda w: up(w), p) == expect_pos(F & D, m, lambda w: up(w), p) = measure_expect_pos_sub(g, ge, sb, b1, l1a)
            v0: expect_pos(D, m, lambda w: down(w), p) == expect_pos(F & D, m, lambda w: down(w), p) = measure_expect_pos_sub(g, ge, sb, b2, l2a)
            both = L.conjI(u0, v0)
        ep: implies(level_sets(F & D, X), expect_pos(D, m, lambda w: up(w), p) == expect_pos(F & D, m, lambda w: up(w), p)) = auto
        eq: implies(level_sets(F & D, X), expect_pos(D, m, lambda w: down(w), p) == expect_pos(F & D, m, lambda w: down(w), p)) = auto
    if has_lebesgue_integral(D, m, X, r):
        h1: has_lebesgue_integral(D, m, X, r)
        d = L.has_lebesgue_integral_def(h1)
        lv0: level_sets(D, X) = L.conjD1(L.conjD2(d))
        lv1: level_sets(F & D, X) = by(lse, lv0)
        p, d1 = choose(L.conjD2(L.conjD2(d)))
        q, d2 = choose(d1)
        j1: expect_pos(D, m, lambda w: up(w), p) == expect_pos(F & D, m, lambda w: up(w), p) = by(ep(p), lv1)
        j2: expect_pos(D, m, lambda w: down(w), q) == expect_pos(F & D, m, lambda w: down(w), q) = by(eq(q), lv1)
        f1: expect_pos(D, m, lambda w: up(w), p) = L.conjD1(d2)
        e1: expect_pos(F & D, m, lambda w: up(w), p) = by(j1, f1)
        f2: expect_pos(D, m, lambda w: down(w), q) = L.conjD1(L.conjD2(d2))
        e2: expect_pos(F & D, m, lambda w: down(w), q) = by(j2, f2)
        e3 = L.conjI(e1, L.conjI(e2, L.conjD2(L.conjD2(d2))))
        x1: any(expect_pos(F & D, m, lambda w: up(w), p) & (expect_pos(F & D, m, lambda w: down(w), y) & (r == p - y)) for y in real) = by(e3, witness=q)
        x2: any(any(expect_pos(F & D, m, lambda w: up(w), x) & (expect_pos(F & D, m, lambda w: down(w), y) & (r == x - y)) for y in real) for x in real) = by(x1, witness=p)
        one: has_lebesgue_integral(F & D, m, X, r) = by(L.has_lebesgue_integral_def, L.conjI(ge, L.conjI(lv1, x2)))
    if has_lebesgue_integral(F & D, m, X, r):
        h2: has_lebesgue_integral(F & D, m, X, r)
        d = L.has_lebesgue_integral_def(h2)
        lv2: level_sets(F & D, X) = L.conjD1(L.conjD2(d))
        lv3: level_sets(D, X) = by(lse, lv2)
        p, d1 = choose(L.conjD2(L.conjD2(d)))
        q, d2 = choose(d1)
        j1: expect_pos(D, m, lambda w: up(w), p) == expect_pos(F & D, m, lambda w: up(w), p) = by(ep(p), lv2)
        j2: expect_pos(D, m, lambda w: down(w), q) == expect_pos(F & D, m, lambda w: down(w), q) = by(eq(q), lv2)
        f1: expect_pos(F & D, m, lambda w: up(w), p) = L.conjD1(d2)
        e1: expect_pos(D, m, lambda w: up(w), p) = by(auto, j1, f1)
        f2: expect_pos(F & D, m, lambda w: down(w), q) = L.conjD1(L.conjD2(d2))
        e2: expect_pos(D, m, lambda w: down(w), q) = by(auto, j2, f2)
        e3 = L.conjI(e1, L.conjI(e2, L.conjD2(L.conjD2(d2))))
        x1: any(expect_pos(D, m, lambda w: up(w), p) & (expect_pos(D, m, lambda w: down(w), y) & (r == p - y)) for y in real) = by(e3, witness=q)
        x2: any(any(expect_pos(D, m, lambda w: up(w), x) & (expect_pos(D, m, lambda w: down(w), y) & (r == x - y)) for y in real) for x in real) = by(x1, witness=p)
        two: has_lebesgue_integral(D, m, X, r) = by(L.has_lebesgue_integral_def, L.conjI(g, L.conjI(lv3, x2)))
    lint: has_lebesgue_integral(D, m, X, r) == has_lebesgue_integral(F & D, m, X, r) = by(auto, one, two)
    if has_integral_on(M, D, m, X, r):
        y: has_integral_on(M, D, m, X, r)
        k1: has_lebesgue_integral(F & D, m, X, r) = by(auto, lint, L.conjD2(L.conjD2(has_integral_on_parts(y))))
        t1: has_integral_on(F, F & D, m, X, r) = has_integral_on_intro(o, rv, k1)
    if has_integral_on(F, F & D, m, X, r):
        y: has_integral_on(F, F & D, m, X, r)
        k2: has_lebesgue_integral(D, m, X, r) = by(auto, lint, L.conjD2(L.conjD2(has_integral_on_parts(y))))
        t2: has_integral_on(M, D, m, X, r) = has_integral_on_intro(h, xm, k2)
    return by(auto, t1, t2)

@theorem(theory='measures')
def measure_coarse_example(c: real):
    "Why the exact layer: with no set of finite measure but the empty one, every set is measurable."
    show(is_measure({A for A in rsets if A == Set[real]()}, lambda A: real(0)) & ((measurable_sets({A for A in rsets if A == Set[real]()}) == Set[Set[real]].univ) & measure_on(borel_reals, {A for A in rsets if A == Set[real]()}, lambda A: real(0))))

    D = {A for A in rsets if A == Set[real]()}
    for A in rsets:
        mD: (A in D) == (A == Set[real]()) = L.member_collect
    em: Set[real]() == Set[real]() = L.eq_refl
    e0: Set[real]() in D = by(auto, mD(Set[real]()), em)
    z0: (lambda A: real(0))(Set[real]()) == 0 = auto
    for A in rsets:
        nn: implies(A in D, 0 <= (lambda A: real(0))(A)) = auto
    for A in rsets:
        for B in rsets:
            if A in D:
                hA: A in D
                if B in D:
                    hB: B in D
                    a0: A == Set[real]() = by(auto, mD(A), hA)
                    for x in real:
                        d1: (x in diff(A, B)) == ((x in A) & ~(x in B)) = L.member_diff
                        d2: ~(x in Set[real]()) = L.member_empty
                        d3: (x in diff(A, B)) == (x in Set[real]()) = by(auto, d1, d2, a0)
                    d4: diff(A, B) == Set[real]() = L.member_ext(d3)
                    d5: diff(A, B) in D = by(auto, mD(diff(A, B)), d4)
            df: implies(A in D, implies(B in D, diff(A, B) in D)) = auto
    for S in rseqs:
        if all(S(n) in D for n in nat):
            s1: all(S(n) in D for n in nat)
            for n in nat:
                q1: S(n) in D = s1
                q2: S(n) == Set[real]() = by(auto, mD(S(n)), q1)
            for x in real:
                d2: ~(x in Set[real]()) = L.member_empty
                for n in nat:
                    ne: ~(x in S(n)) = by(auto, d2, q2(n))
                u1: (x in {w for w in real if any(w in S(n) for n in nat)}) == any(x in S(n) for n in nat) = L.member_collect
                u2: (x in {w for w in real if any(w in S(n) for n in nat)}) == (x in Set[real]()) = by(blast, u1, ne, d2)
            u: {w for w in real if any(w in S(n) for n in nat)} == Set[real]() = L.member_ext(u2)
            u3: {w for w in real if any(w in S(n) for n in nat)} in D = by(auto, mD({w for w in real if any(w in S(n) for n in nat)}), u)
            for n in nat:
                z1: real(0) == 0 = auto
            for k in nat:
                z2: psum(lambda n: real(0), k) == 0 = L.psum_zero(z1)
            for k in nat:
                z4: implies(0 <= k, psum(lambda n: real(0), k) == 0) = by(auto, z2(k))
            sl: seq_lim(psum(lambda n: real(0)), 0) = L.seq_lim_eventually(z4)
            z3: real(0) == 0 = auto
            sl2: seq_lim(psum(lambda n: real(0)), real(0)) = by(z3, sl)
            f3 = L.conjI(u3, sl2)
        t: implies(all(S(n) in D for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real), implies(any(all(psum(lambda n: real(0), k) <= b for k in nat) for b in real), ({w for w in real if any(w in S(n) for n in nat)} in D) & seq_lim(psum(lambda n: real(0)), real(0))))) = auto
    ms: is_measure(D, lambda A: real(0)) = by(L.is_measure_def, L.conjI(e0, L.conjI(z0, L.conjI(nn, L.conjI(df, t)))))
    for A in rsets:
        for B in rsets:
            if B in D:
                hB: B in D
                b0: B == Set[real]() = by(auto, mD(B), hB)
                for x in real:
                    i1: (x in A & B) == ((x in A) & (x in B)) = L.member_inter_iff
                    d2: ~(x in Set[real]()) = L.member_empty
                    i2: (x in A & B) == (x in Set[real]()) = by(auto, i1, d2, b0)
                i3: A & B == Set[real]() = L.member_ext(i2)
                i4: A & B in D = by(auto, mD(A & B), i3)
            all_i: implies(B in D, A & B in D) = auto
        mm: A in measurable_sets(D) = by(auto, measure_measurable_in(D=D, A=A), all_i)
    for A in rsets:
        uu: A in Set[Set[real]].univ = L.member_univ
        mu: (A in measurable_sets(D)) == (A in Set[Set[real]].univ) = by(auto, mm(A), uu)
    me: measurable_sets(D) == Set[Set[real]].univ = L.member_ext(mu)
    bs: sigma_algebra(borel_reals) = L.borel_sigma
    sd = L.sigma_algebra_def(bs)
    u: Set[real].univ in borel_reals = L.conjD1(sd)
    du = measure_sigma_diff(bs, u, u)
    for x in real:
        a1: (x in diff(Set[real].univ, Set[real].univ)) == ((x in Set[real].univ) & ~(x in Set[real].univ)) = L.member_diff
        a2: ~(x in Set[real]()) = L.member_empty
        a3: (x in diff(Set[real].univ, Set[real].univ)) == (x in Set[real]()) = by(auto, a1, a2)
    ee: diff(Set[real].univ, Set[real].univ) == Set[real]() = L.member_ext(a3)
    eb: Set[real]() in borel_reals = by(ee, du)
    for A in rsets:
        if A in D:
            hA: A in D
            a0: A == Set[real]() = by(auto, mD(A), hA)
            s1: A in borel_reals = by(a0, eb)
        sub: implies(A in D, A in borel_reals) = auto
    for A in rsets:
        for B in rsets:
            if A in borel_reals:
                if B in D:
                    hB: B in D
                    b0: B == Set[real]() = by(auto, mD(B), hB)
                    for x in real:
                        j1: (x in A & B) == ((x in A) & (x in B)) = L.member_inter_iff
                        j2: ~(x in Set[real]()) = L.member_empty
                        j3: (x in A & B) == (x in Set[real]()) = by(auto, j1, j2, b0)
                    j4: A & B == Set[real]() = L.member_ext(j3)
                    j5: A & B in D = by(auto, mD(A & B), j4)
            ai: implies(A in borel_reals, implies(B in D, A & B in D)) = auto
    mo: measure_on(borel_reals, D, lambda A: real(0)) = measure_on_intro(ms, bs, sub, ai)
    return L.conjI(ms, L.conjI(me, mo))

# Convergence theorems.

@theorem(theory='measures')
def lint_nonneg_pos(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], r: real):
    "The integral of a nonnegative function is its integral by lower sums."
    h, pos = given(has_lebesgue_integral(D, m, X, r), all(0 <= X(w) for w in a))
    show(expect_pos(D, m, X, r))
    g = lint_measure(h)

    def up(w: a):
        return X(w) if 0 <= X(w) else 0

    def down(w: a):
        return 0 if 0 <= X(w) else -X(w)

    d = L.has_lebesgue_integral_def(h)
    p, d1 = choose(L.conjD2(L.conjD2(d)))
    q, d2 = choose(d1)
    ep: expect_pos(D, m, lambda w: up(w), p) = L.conjD1(d2)
    en: expect_pos(D, m, lambda w: down(w), q) = L.conjD1(L.conjD2(d2))
    e: r == p - q = L.conjD2(L.conjD2(d2))
    zs: simple_var(D, m, lambda w: real(0), 0) = measure_zero_simple(g)
    for w in a:
        x0: 0 <= X(w) = pos
        u1: up(w) == X(w) = L.if_P1(x0)
        d0: down(w) == 0 = L.if_P1(x0)
        z1: real(0) <= down(w) = linarith(d0)
    q0: 0 <= q = L.expect_pos_ge(en, zs, z1)
    for Z in funs:
        for s in real:
            if simple_var(D, m, Z, s) & all(Z(w) <= down(w) for w in a):
                y: simple_var(D, m, Z, s) & all(Z(w) <= down(w) for w in a)
                y2 = L.conjD2(y)
                for w in a:
                    k1: Z(w) <= down(w) = y2
                    k2: down(w) == 0 = d0
                    k3: Z(w) <= real(0) = linarith(k1, k2)
                up0: s <= 0 = measure_simple_below(g, L.conjD1(y), zs, k3)
    q1: q <= 0 = L.expect_pos_least(en, up0)
    pr: p == r = linarith(e, q0, q1)
    return L.expect_pos_same(ep, u1, pr)

@theorem(theory='measures')
def measure_increasing_union(D: Set[Set[a]], m: "'a set ⇒ real", T: Fn[nat, Set[a]], b: real):
    "The union of increasing sets of bounded measure has finite measure."
    h, hT, inc, bd = given(is_measure(D, m), all(T(n) in D for n in nat), all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat), all(m(T(n)) <= b for n in nat))
    show({w for w in a if any(w in T(n) for n in nat)} in D)

    def U(n: nat):
        return {w for w in a if any((k < n) & (w in T(k)) for k in nat)}

    for n in nat:
        u = measure_before(h, hT, n=n)
        u1: U(n) in D = L.conjD1(u)
        t1: T(n) in D = hT
        for w in a:

            def f(j: nat):
                return real(1) if w in T(j) else real(0)

            for j in nat:
                s0: implies(w in T(j), w in T(Suc(j))) = by(blast, inc)
                if w in T(j):
                    y: w in T(j)
                    y1: w in T(Suc(j)) = by(s0, y)
                    z1: f(j) == 1 = L.if_P1(y)
                    z2: f(Suc(j)) == 1 = L.if_P1(y1)
                    z3: f(j) <= f(Suc(j)) = linarith(z1, z2)
                else:
                    y: ~(w in T(j))
                    z1: f(j) == 0 = L.if_not_P1(y)
                    if w in T(Suc(j)):
                        k1: w in T(Suc(j))
                        z2: f(Suc(j)) == 1 = L.if_P1(k1)
                        z3: f(j) <= f(Suc(j)) = linarith(z1, z2)
                    else:
                        k1: ~(w in T(Suc(j)))
                        z2: f(Suc(j)) == 0 = L.if_not_P1(k1)
                        z3: f(j) <= f(Suc(j)) = linarith(z1, z2)
            c1: (w in U(n)) == any((k < n) & (w in T(k)) for k in nat) = L.member_collect
            if any((k < n) & (w in T(k)) for k in nat):
                k, hk = choose(any((k < n) & (w in T(k)) for k in nat))
                lt: k < n = L.conjD1(hk)
                kin: w in T(k) = L.conjD2(hk)
                st: f(k) <= f(k + (n - k)) = L.increasing_steps(z3, u=lambda j: f(j), n=k, m=n - k)
                nn: k + (n - k) == n = linarith(lt)
                fk: f(k) == 1 = L.if_P1(kin)
                le: f(k) <= f(n) = by(nn, st)
                if ~(w in T(n)):
                    no: ~(w in T(n))
                    fn: f(n) == 0 = L.if_not_P1(no)
                    bad: False = linarith(fk, fn, le)
                x: w in T(n) = auto
            c2: implies(w in U(n), w in T(n)) = by(auto, c1, x)
        u2: m(U(n)) <= m(T(n)) = measure_mono(h, u1, t1, c2)
        tb: m(T(n)) <= b = bd
        u3: psum(lambda n: m(diff(T(n), U(n))), n) <= b = linarith(u2, tb, L.conjD2(u))
        v1: diff(T(n), U(n)) in D = measure_diff(h, t1, u1)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in diff(T(i), U(i))) & (w in diff(T(j), U(j))):
                    x: (w in diff(T(i), U(i))) & (w in diff(T(j), U(j)))
                    x1 = L.conjD1(x)
                    x2 = L.conjD2(x)
                    y1: ~(i < j) = measure_new_apart(x1, x2)
                    y2: ~(j < i) = measure_new_apart(x2, x1)
                    ap: i == j = linarith(y1, y2)
    r = measure_count(h, v1, ap, u3, S=lambda n: diff(T(n), U(n)))
    r1: {w for w in a if any(w in diff(T(n), U(n)) for n in nat)} in D = L.conjD1(r)
    for w in a:
        c1: (w in {w for w in a if any(w in diff(T(n), U(n)) for n in nat)}) == any(w in diff(T(n), U(n)) for n in nat) = L.member_collect
        c2: (w in {w for w in a if any(w in T(n) for n in nat)}) == any(w in T(n) for n in nat) = L.member_collect
        if any(w in diff(T(n), U(n)) for n in nat):
            n, hn = choose(any(w in diff(T(n), U(n)) for n in nat))
            d1: (w in diff(T(n), U(n))) == ((w in T(n)) & ~(w in U(n))) = L.member_diff
            d2: w in T(n) = by(auto, d1, hn)
            p1: any(w in T(n) for n in nat) = by(d2, witness=n)
        if any(w in T(n) for n in nat):
            n0, h0 = choose(any(w in T(n) for n in nat))
            fi: any((w in T(k)) & ~any((l < k) & (w in T(l)) for l in nat) for k in nat) = L.first_index(h0, Q=lambda k: w in T(k))
            n, hn = choose(fi)
            d1: (w in diff(T(n), U(n))) == ((w in T(n)) & ~(w in U(n))) = L.member_diff
            d3: (w in U(n)) == any((k < n) & (w in T(k)) for k in nat) = L.member_collect
            d2: w in diff(T(n), U(n)) = by(auto, d1, d3, hn)
            p2: any(w in diff(T(n), U(n)) for n in nat) = by(d2, witness=n)
        e: (w in {w for w in a if any(w in diff(T(n), U(n)) for n in nat)}) == (w in {w for w in a if any(w in T(n) for n in nat)}) = by(auto, c1, c2, p1, p2)
    return L.conjD1(measure_eq(r1, e, m=m))

@theorem(theory='measures')
def lebesgue_integral_monotone_pos(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], Y: Fn[a, real], p: Fn[nat, real], r: real):
    hx, px, inc, lim, pl = given(all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat), all(all(0 <= X(n, w) for w in a) for n in nat), all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a), seq_lim(p, r))
    show(has_lebesgue_integral(D, m, Y, r))
    h0: has_lebesgue_integral(D, m, X(0), p(0)) = hx
    g = lint_measure(h0)
    for n in nat:
        hn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
        pn: all(0 <= X(n, w) for w in a) = by(blast, px)
        ex: expect_pos(D, m, X(n), p(n)) = lint_nonneg_pos(hn, pn)
        hs: has_lebesgue_integral(D, m, X(Suc(n)), p(Suc(n))) = hx
        i1: all(X(n, w) <= X(Suc(n), w) for w in a) = by(blast, inc)
        pi: p(n) <= p(Suc(n)) = lebesgue_integral_mono(hn, hs, i1)
        sm = sigma_algebra_measurable_sets(g)
        rv: random_var(measurable_sets(D), X(n)) = random_var_measurable_sets(hn)
    for n in nat:
        pr: p(n) <= r = L.increasing_le_limit(pl, pi)
    sm = sigma_algebra_measurable_sets(g)
    rvY: random_var(measurable_sets(D), Y) = L.rv_limit(sm, rv, lim)
    for n in nat:
        for w in a:
            mono: all(X(k, w) <= X(Suc(k), w) for k in nat) = by(blast, inc)
            below: X(n, w) <= Y(w) = L.increasing_le_limit(lim(w), mono, u=lambda k: X(k, w), n=n)
    for w in a:
        y0: 0 <= Y(w) = linarith(px(0, w), below(0, w))
    zs: simple_var(D, m, lambda w: real(0), 0) = measure_zero_simple(g)

    # The level sets of the limit have finite measure.
    for c in real:
        if 0 < c:
            c0: 0 < c
            d = c / 2
            d0: 0 < d = linarith(c0)
            d1: 0 <= d = linarith(c0)
            for n in nat:
                hn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
                d9 = L.has_lebesgue_integral_def(hn)
                lv: level_sets(D, X(n)) = L.conjD1(L.conjD2(d9))
            T = lambda n: {w for w in a if d <= X(n, w)}
            for n in nat:
                hn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
                d9 = L.has_lebesgue_integral_def(hn)
                lv: level_sets(D, X(n)) = L.conjD1(L.conjD2(d9))
                lv2: all(implies(0 < e, ({w for w in a if e <= X(n, w)} in D) & ({w for w in a if X(n, w) <= -e} in D)) for e in real) = by(L.level_sets_def, lv)
                lv3: ({w for w in a if d <= X(n, w)} in D) & ({w for w in a if X(n, w) <= -d} in D) = by(lv2, d0)
                t0: T(n) in D = L.conjD1(lv3)
                zi: simple_var(D, m, lambda w: d if w in T(n) else 0, d * m(T(n))) = L.simple_indicator(t0, d1)
                for w in a:
                    mc: (w in T(n)) == (d <= X(n, w)) = L.member_collect
                    pn: 0 <= X(n, w) = px
                    if w in T(n):
                        y: w in T(n)
                        y1: d <= X(n, w) = by(auto, mc, y)
                        v: (d if w in T(n) else 0) == d = L.if_P1(y)
                        le0: (d if w in T(n) else 0) <= X(n, w) = linarith(y1, v)
                    else:
                        y: ~(w in T(n))
                        v: (d if w in T(n) else 0) == 0 = L.if_not_P1(y)
                        le0: (d if w in T(n) else 0) <= X(n, w) = linarith(v, pn)
                ex: expect_pos(D, m, X(n), p(n)) = lint_nonneg_pos(hn, px(n))
                m1: d * m(T(n)) <= p(n) = L.expect_pos_ge(ex, zi, le0)
                prn: p(n) <= r = pr
                m2: m(T(n)) <= r / d = by(arith, m1, prn, d0)
                for w in a:
                    i: X(n, w) <= X(Suc(n), w) = inc
                    a1: (w in T(n)) == (d <= X(n, w)) = L.member_collect
                    a2: (w in T(Suc(n))) == (d <= X(Suc(n), w)) = L.member_collect
                    if w in T(n):
                        y: w in T(n)
                        y1: d <= X(n, w) = by(auto, a1, y)
                        y2: d <= X(Suc(n), w) = linarith(y1, i)
                        y3: w in T(Suc(n)) = by(auto, a2, y2)
                    st: implies(w in T(n), w in T(Suc(n))) = auto
            U = {w for w in a if any(w in T(n) for n in nat)}
            uD: U in D = measure_increasing_union(g, t0, st, m2, T=lambda n: T(n))
            A = {w for w in a if c <= Y(w)}
            ms: A in measurable_sets(D) = L.rv_ge(sm, rvY)
            for w in a:
                a0: (w in A) == (c <= Y(w)) = L.member_collect
                au: (w in U) == any(w in T(n) for n in nat) = L.member_collect
                if w in A:
                    y: w in A
                    y1: c <= Y(w) = by(auto, a0, y)
                    if ~any(w in T(n) for n in nat):
                        no: ~any(w in T(n) for n in nat)
                        for n in nat:
                            tn: (w in T(n)) == (d <= X(n, w)) = L.member_collect
                            nn: ~(w in T(n)) = by(blast, no)
                            sm2: X(n, w) <= d = by(arith, tn, nn)
                        u: seq_lim(lambda n: X(n, w), Y(w)) = lim
                        cd: seq_lim(lambda n: d, d) = L.seq_lim_const
                        k: Y(w) <= d = L.seq_lim_le(u, cd, sm2, u=lambda n: X(n, w), v=lambda n: d)
                        bad: False = linarith(y1, k, d0)
                    z: any(w in T(n) for n in nat) = auto
                sub: implies(w in A, w in U) = by(auto, au, z)
            for x in a:
                e1: (x in A & U) == ((x in A) & (x in U)) = L.member_inter_iff
                e2: (x in A & U) == (x in A) = by(blast, e1, sub)
            eq: A & U == A = L.member_ext(e2)
            c1: (A in measurable_sets(D)) == all(implies(B in D, A & B in D) for B in sets) = measure_measurable_in(D=D, A=A)
            c2: all(implies(B in D, A & B in D) for B in sets) = by(c1, ms)
            c3: A & U in D = by(c2, uD)
            up: A in D = by(eq, c3)
        k1: implies(0 < c, {w for w in a if c <= Y(w)} in D) = up
    # The integral: below r on simple functions, and no bound below r.
    for Z in funs:
        for s in real:
            if simple_var(D, m, Z, s) & all(Z(w) <= Y(w) for w in a):
                y: simple_var(D, m, Z, s) & all(Z(w) <= Y(w) for w in a)
                z = L.conjD1(y)
                zy = L.conjD2(y)
                E, hE = choose(measure_simple_to_cut2(g, z))
                eE = L.conjD1(hE)
                fE = L.conjD2(hE)
                for w in a:
                    ee: implies(w in E, w in E) = auto
                k1: implies(m(E) == 0, s == 0) & implies(0 < m(E), simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s)) = by(blast, fE(E), eE, ee)
                r0: 0 <= r = linarith(pr(0), measure_pos_nonneg(g, lint_nonneg_pos(h0, px(0)), px(0)))
                if m(E) == 0:
                    o: m(E) == 0
                    kk1: implies(m(E) == 0, s == 0) = L.conjD1(k1)
                    o1: s == 0 = by(kk1, o)
                    up: s <= r = linarith(o1, r0)
                else:
                    o: ~(m(E) == 0)
                    o1: 0 <= m(E) = measure_nonneg(g, eE)
                    o2: 0 < m(E) = by(arith, o, o1)
                    kk2: implies(0 < m(E), simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s)) = L.conjD2(k1)
                    zc: simple_var(cut_sets(D, E), cut_prob(m, E), Z, 1 / m(E) * s) = by(kk2, o2)
                    sp = measure_cut_space(g, eE, o2)
                    bnd = r / m(E)

                    def qf(n: nat):
                        return The(lambda v: expect_pos(cut_sets(D, E), cut_prob(m, E), X(n), v))

                    for n in nat:
                        hn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
                        d9 = L.has_lebesgue_integral_def(hn)
                        lv: level_sets(D, X(n)) = L.conjD1(L.conjD2(d9))
                        lv2: all(implies(0 < e, ({w for w in a if e <= X(n, w)} in D) & ({w for w in a if X(n, w) <= -e} in D)) for e in real) = by(L.level_sets_def, lv)
                        for e in real:
                            if 0 < e:
                                ep: 0 < e
                                lv3: ({w for w in a if e <= X(n, w)} in D) & ({w for w in a if X(n, w) <= -e} in D) = by(lv2, ep)
                                lv4: {w for w in a if e <= X(n, w)} in D = L.conjD1(lv3)
                            lv5: implies(0 < e, {w for w in a if e <= X(n, w)} in D) = lv4
                        rv1: random_var(cut_sets(D, E), X(n)) = measure_cut_rv(g, eE, px(n), lv5)
                        ex: expect_pos(D, m, X(n), p(n)) = lint_nonneg_pos(hn, px(n))
                        for W in funs:
                            for t in real:
                                if simple_var(cut_sets(D, E), cut_prob(m, E), W, t) & all(W(w) <= X(n, w) for w in a):
                                    v: simple_var(cut_sets(D, E), cut_prob(m, E), W, t) & all(W(w) <= X(n, w) for w in a)
                                    wd = measure_cut_to_simple(g, eE, o2, L.conjD1(v))
                                    vle = L.conjD2(v)
                                    for w in a:
                                        pn: 0 <= X(n, w) = px
                                        if w in E:
                                            y1: w in E
                                            q1: (W(w) if w in E else 0) == W(w) = L.if_P1(y1)
                                            q2: W(w) <= X(n, w) = vle
                                            wle: (W(w) if w in E else 0) <= X(n, w) = linarith(q1, q2)
                                        else:
                                            y1: ~(w in E)
                                            q1: (W(w) if w in E else 0) == 0 = L.if_not_P1(y1)
                                            wle: (W(w) if w in E else 0) <= X(n, w) = linarith(q1, pn)
                                    t1: m(E) * t <= p(n) = L.expect_pos_ge(ex, wd, wle)
                                    prn: p(n) <= r = pr
                                    tb: t <= bnd = by(arith, t1, prn, o2)
                        for w in a:
                            pn: 0 <= X(n, w) = px
                        q = L.expect_pos_exists(sp, pn, tb, X=X(n))
                        qv, hq = choose(q)
                        qb: qv <= bnd = L.expect_pos_least(hq, tb)
                        for v in real:
                            if expect_pos(cut_sets(D, E), cut_prob(m, E), X(n), v):
                                vv: expect_pos(cut_sets(D, E), cut_prob(m, E), X(n), v)
                                uq: v == qv = L.expect_pos_unique(vv, hq)
                        th: The(lambda v: expect_pos(cut_sets(D, E), cut_prob(m, E), X(n), v)) == qv = L.the_equality(hq, uq)
                        f1: expect_pos(cut_sets(D, E), cut_prob(m, E), X(n), qf(n)) = by(th, hq)
                        f2: qf(n) <= bnd = by(th, qb)
                    lim2: all(seq_lim(lambda n: X(n, w), Y(w)) for w in a) = lim
                    ll: 1 / m(E) * s <= bnd = L.expect_pos_limit_le(sp, rv1, px, f1, inc, lim2, zy, zc, f2)
                    l1: m(E) * (1 / m(E) * s) <= m(E) * bnd = L.real_le_lmul(o1, ll)
                    k3: 1 / m(E) * m(E) == 1 = L.real_div_rmul(o)
                    l2: m(E) * (1 / m(E) * s) == 1 / m(E) * m(E) * s == 1 * s == s = by(ring, k3, ring)
                    l3: r / m(E) * m(E) == r = L.real_div_rmul(o)
                    l4: m(E) * bnd == r / m(E) * m(E) = ring
                    up: s <= r = linarith(l1, l2, l3, l4)
    for bb in real:
        if all(implies(simple_var(D, m, Z, s) & all(Z(w) <= Y(w) for w in a), s <= bb) for Z in funs for s in real):
            hb: all(implies(simple_var(D, m, Z, s) & all(Z(w) <= Y(w) for w in a), s <= bb) for Z in funs for s in real)
            for n in nat:
                hn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
                ex: expect_pos(D, m, X(n), p(n)) = lint_nonneg_pos(hn, px(n))
                for Z in funs:
                    for t in real:
                        if simple_var(D, m, Z, t) & all(Z(w) <= X(n, w) for w in a):
                            v: simple_var(D, m, Z, t) & all(Z(w) <= X(n, w) for w in a)
                            vle = L.conjD2(v)
                            for w in a:
                                q1: Z(w) <= X(n, w) = vle
                                q2: X(n, w) <= Y(w) = below
                                q3: Z(w) <= Y(w) = linarith(q1, q2)
                            c9 = L.conjI(L.conjD1(v), q3)
                            g1: t <= bb = by(hb, c9)
                pb: p(n) <= bb = L.expect_pos_least(ex, g1)
            cb: seq_lim(lambda n: bb, bb) = L.seq_lim_const
            low: r <= bb = L.seq_lim_le(pl, cb, pb, v=lambda n: bb)
    e: expect_pos(D, m, Y, r) = lint_pos_intro(up, low)
    return lint_pos(g, y0, k1, e)

@theorem(theory='measures')
def lebesgue_integral_monotone(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], Y: Fn[a, real], p: Fn[nat, real], r: real):
    "Monotone convergence."
    hx, inc, lim, pl = given(all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat), all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a), seq_lim(p, r))
    show(has_lebesgue_integral(D, m, Y, r))
    h0: has_lebesgue_integral(D, m, X(0), p(0)) = hx

    def V(n: nat, w: a):
        return X(n, w) - X(0, w)

    def q(n: nat):
        return p(n) - p(0)

    for n in nat:
        hn: has_lebesgue_integral(D, m, X(n), p(n)) = hx
        neg = lebesgue_integral_neg(h0)
        ad = lebesgue_integral_add(hn, neg)
        for w in a:
            e1: X(n, w) + -X(0, w) == V(n, w) = ring
        rf: p(n) + -p(0) == q(n) = ring
        v1: has_lebesgue_integral(D, m, lambda w: V(n, w), q(n)) = lint_same(ad, e1, rf)
    for n in nat:
        for w in a:
            u: seq_lim(lambda n: X(n, w), Y(w)) = lim
            i: X(n, w) <= X(Suc(n), w) = inc
        for w in a:
            st0: X(0, w) <= X(nat(0) + n, w) = L.increasing_steps(i(w), u=lambda k: X(k, w), n=nat(0), m=n)
            nn: nat(0) + n == n = linarith
            st: X(0, w) <= X(n, w) = by(nn, st0)
            pos: 0 <= V(n, w) = linarith(st)
            vi: V(n, w) <= V(Suc(n), w) = linarith(i(w))
    for w in a:
        u: seq_lim(lambda n: X(n, w), Y(w)) = lim
        cx: seq_lim(lambda n: -X(0, w), -X(0, w)) = L.seq_lim_const
        c: seq_lim(lambda n: X(n, w) + -X(0, w), Y(w) + -X(0, w)) = L.seq_lim_add(u, cx)
        for n in nat:
            e2: X(n, w) + -X(0, w) == V(n, w) = ring
        e3: (lambda n: X(n, w) + -X(0, w)) == (lambda n: V(n, w)) = L.extension(e2)
        e4: Y(w) + -X(0, w) == Y(w) - X(0, w) = ring
        vl: seq_lim(lambda n: V(n, w), Y(w) - X(0, w)) = by(auto, c, e3, e4)
    cq: seq_lim(lambda n: -p(0), -p(0)) = L.seq_lim_const
    cp: seq_lim(lambda n: p(n) + -p(0), r + -p(0)) = L.seq_lim_add(pl, cq)
    for n in nat:
        f2: p(n) + -p(0) == q(n) = ring
    f3: (lambda n: p(n) + -p(0)) == (lambda n: q(n)) = L.extension(f2)
    f4: r + -p(0) == r - p(0) = ring
    ql: seq_lim(lambda n: q(n), r - p(0)) = by(auto, cp, f3, f4)
    main = lebesgue_integral_monotone_pos(v1, pos, vi, vl, ql, X=lambda n: lambda w: V(n, w), p=lambda n: q(n))
    fin = lebesgue_integral_add(main, h0)
    for w in a:
        e6: Y(w) - X(0, w) + X(0, w) == Y(w) = ring
    rf2: r - p(0) + p(0) == r = ring
    return lint_same(fin, e6, rf2)
register_domain('processes')(lambda _c, _e: Domain(TFun(NatType, TVar('a'), RealType)))


@theorem(theory='measures')
def lebesgue_integral_sub(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], r: real, s: real):
    hx, hy = given(has_lebesgue_integral(D, m, X, r), has_lebesgue_integral(D, m, Y, s))
    show(has_lebesgue_integral(D, m, lambda w: X(w) - Y(w), r - s))
    ad = lebesgue_integral_add(hx, lebesgue_integral_neg(hy))
    for w in a:
        e: X(w) + -Y(w) == X(w) - Y(w) = ring
    f: r + -s == r - s = ring
    return lint_same(ad, e, f)

@theorem(theory='measures')
def measure_measurable_subset(D: Set[Set[a]], A: Set[a], B: Set[a]):
    ha, hb, sub = given(A in measurable_sets(D), B in D, all(implies(w in A, w in B) for w in a))
    show(A in D)
    c1: (A in measurable_sets(D)) == all(implies(C in D, A & C in D) for C in sets) = measure_measurable_in(D=D, A=A)
    c2: all(implies(C in D, A & C in D) for C in sets) = by(c1, ha)
    c3: A & B in D = by(c2, hb)
    for x in a:
        e1: (x in A & B) == ((x in A) & (x in B)) = L.member_inter_iff
        e2: (x in A & B) == (x in A) = by(blast, e1, sub)
    eq: A & B == A = L.member_ext(e2)
    return by(eq, c3)

@theorem(theory='measures')
def lebesgue_integral_dominated(D: Set[Set[a]], m: "'a set ⇒ real", Y: Fn[a, real], Z: Fn[a, real], q: real):
    "A variable of the measurable sets between -Y and Y is integrable if Y is."
    y, rv, zl, zu = given(has_lebesgue_integral(D, m, Y, q), random_var(measurable_sets(D), Z), all(-Y(w) <= Z(w) for w in a), all(Z(w) <= Y(w) for w in a))
    show(any(has_lebesgue_integral(D, m, Z, p) for p in real))
    g = lint_measure(y)
    sg = sigma_algebra_measurable_sets(g)

    def up(w: a):
        return Z(w) if 0 <= Z(w) else 0

    def down(w: a):
        return 0 if 0 <= Z(w) else -Z(w)

    ru: random_var(measurable_sets(D), lambda w: up(w)) = L.rv_up(sg, rv)
    rd: random_var(measurable_sets(D), lambda w: down(w)) = L.rv_down(sg, rv)
    for w in a:
        l1: -Y(w) <= Z(w) = zl
        l2: Z(w) <= Y(w) = zu
        y0: 0 <= Y(w) = linarith(l1, l2)
        b: (0 <= up(w) and 0 <= down(w)) and Z(w) == up(w) - down(w) = L.part_bounds
        b1: 0 <= up(w) = L.conjD1(L.conjD1(b))
        b2: 0 <= down(w) = L.conjD2(L.conjD1(b))
        b3: Z(w) == up(w) - down(w) = L.conjD2(b)
        if 0 <= Z(w):
            t: 0 <= Z(w)
            t1: up(w) == Z(w) = L.if_P1(t)
            t2: down(w) == 0 = L.if_P1(t)
            u1: up(w) <= Y(w) = linarith(t1, l2)
            u2: down(w) <= Y(w) = linarith(t2, y0)
        else:
            t: ~(0 <= Z(w))
            t1: up(w) == 0 = L.if_not_P1(t)
            t2: down(w) == -Z(w) = L.if_not_P1(t)
            u1: up(w) <= Y(w) = linarith(t1, y0)
            u2: down(w) <= Y(w) = linarith(t2, l1)
    yp: expect_pos(D, m, Y, q) = lint_nonneg_pos(y, y0)
    d = L.has_lebesgue_integral_def(y)
    lv: level_sets(D, Y) = L.conjD1(L.conjD2(d))
    lv2: all(implies(0 < c, ({w for w in a if c <= Y(w)} in D) & ({w for w in a if Y(w) <= -c} in D)) for c in real) = by(L.level_sets_def, lv)
    for c in real:
        if 0 < c:
            c0: 0 < c
            lv3: ({w for w in a if c <= Y(w)} in D) & ({w for w in a if Y(w) <= -c} in D) = by(lv2, c0)
            yD: {w for w in a if c <= Y(w)} in D = L.conjD1(lv3)
            A = {w for w in a if c <= up(w)}
            B = {w for w in a if c <= down(w)}
            ma: A in measurable_sets(D) = L.rv_ge(sg, ru)
            mb: B in measurable_sets(D) = L.rv_ge(sg, rd)
            for w in a:
                a1: (w in A) == (c <= up(w)) = L.member_collect
                a2: (w in B) == (c <= down(w)) = L.member_collect
                a3: (w in {w for w in a if c <= Y(w)}) == (c <= Y(w)) = L.member_collect
                k1: up(w) <= Y(w) = u1
                k2: down(w) <= Y(w) = u2
                if w in A:
                    ya: w in A
                    z1: c <= up(w) = by(auto, a1, ya)
                    z2: c <= Y(w) = linarith(z1, k1)
                    z3: w in {w for w in a if c <= Y(w)} = by(auto, a3, z2)
                sa: implies(w in A, w in {w for w in a if c <= Y(w)}) = auto
                if w in B:
                    yb: w in B
                    z4: c <= down(w) = by(auto, a2, yb)
                    z5: c <= Y(w) = linarith(z4, k2)
                    z6: w in {w for w in a if c <= Y(w)} = by(auto, a3, z5)
                sb: implies(w in B, w in {w for w in a if c <= Y(w)}) = auto
            ad: A in D = measure_measurable_subset(ma, yD, sa)
            bd: B in D = measure_measurable_subset(mb, yD, sb)
        la: implies(0 < c, {w for w in a if c <= up(w)} in D) = ad
        if 0 < c:
            c0: 0 < c
            lv4: ({w for w in a if c <= Y(w)} in D) & ({w for w in a if Y(w) <= -c} in D) = by(lv2, c0)
            yD2: {w for w in a if c <= Y(w)} in D = L.conjD1(lv4)
            B2 = {w for w in a if c <= down(w)}
            mb2: B2 in measurable_sets(D) = L.rv_ge(sg, rd)
            for w in a:
                a2: (w in B2) == (c <= down(w)) = L.member_collect
                a3: (w in {w for w in a if c <= Y(w)}) == (c <= Y(w)) = L.member_collect
                k2: down(w) <= Y(w) = u2
                if w in B2:
                    yb: w in B2
                    z4: c <= down(w) = by(auto, a2, yb)
                    z5: c <= Y(w) = linarith(z4, k2)
                    z6: w in {w for w in a if c <= Y(w)} = by(auto, a3, z5)
                sb2: implies(w in B2, w in {w for w in a if c <= Y(w)}) = auto
            bd2: B2 in D = measure_measurable_subset(mb2, yD2, sb2)
        lb: implies(0 < c, {w for w in a if c <= down(w)} in D) = bd2
    zs: simple_var(D, m, lambda w: real(0), 0) = measure_zero_simple(g)
    for w in a:
        za: real(0) <= up(w) = b1
        zb: real(0) <= down(w) = b2
    for W in funs:
        for s in real:
            if simple_var(D, m, W, s) & all(W(w) <= up(w) for w in a):
                v: simple_var(D, m, W, s) & all(W(w) <= up(w) for w in a)
                v2 = L.conjD2(v)
                for w in a:
                    m1: W(w) <= up(w) = v2
                    m2: up(w) <= Y(w) = u1
                    m3: W(w) <= Y(w) = linarith(m1, m2)
                su: s <= q = L.expect_pos_ge(yp, L.conjD1(v), m3)
    for W in funs:
        for s in real:
            if simple_var(D, m, W, s) & all(W(w) <= down(w) for w in a):
                v: simple_var(D, m, W, s) & all(W(w) <= down(w) for w in a)
                v2 = L.conjD2(v)
                for w in a:
                    m1: W(w) <= down(w) = v2
                    m2: down(w) <= Y(w) = u2
                    m3: W(w) <= Y(w) = linarith(m1, m2)
                sd: s <= q = L.expect_pos_ge(yp, L.conjD1(v), m3)
    p1, h1 = choose(lint_pos_exists(zs, za, su))
    p2, h2 = choose(lint_pos_exists(zs, zb, sd))
    e1 = L.conjD1(h1)
    e2 = L.conjD1(h2)
    f = lebesgue_integral_difference(g, b1, b2, la, lb, e1, e2, b3, X=Z)
    return by(f, witness=p1 - p2)

@theorem(theory='measures')
def lebesgue_integral_dominated_convergence(D: Set[Set[a]], m: "'a set ⇒ real", X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], q: real, Z: Fn[a, real]):
    "Lebesgue's dominated convergence theorem."
    h, y, d, l = given(all(has_lebesgue_integral(D, m, X(n), p(n)) for n in nat), has_lebesgue_integral(D, m, Y, q),
                       all(all(abs(X(n, w)) <= Y(w) for w in a) for n in nat), all(seq_lim(lambda n: X(n, w), Z(w)) for w in a))
    show(any(has_lebesgue_integral(D, m, Z, z) and seq_lim(p, z) for z in real))
    g = lint_measure(y)
    sg = sigma_algebra_measurable_sets(g)
    M = measurable_sets(D)
    for n in nat:
        xn: has_lebesgue_integral(D, m, X(n), p(n)) = h
        rn: random_var(M, X(n)) = random_var_measurable_sets(xn)
    zr: random_var(M, Z) = L.rv_limit(sg, rn, l)
    for w in a:
        lw: seq_lim(lambda n: X(n, w), Z(w)) = l
        for n in nat:
            dn: abs(X(n, w)) <= Y(w) = d
            d1: X(n, w) <= Y(w) = by(arith, dn)
            d2: -Y(w) <= X(n, w) = by(arith, dn)
        z1: Z(w) <= Y(w) = L.seq_lim_le(lw, L.seq_lim_const(c=Y(w)), d1)
        z2: -Y(w) <= Z(w) = L.seq_lim_le(L.seq_lim_const(c=-Y(w)), lw, d2)
        zb = L.conjI(z1, z2)
    for w in a:
        zw: Z(w) <= Y(w) and -Y(w) <= Z(w) = zb
        zu: Z(w) <= Y(w) = L.conjD1(zw)
        zl: -Y(w) <= Z(w) = L.conjD2(zw)
    z, ez = choose(lebesgue_integral_dominated(y, zr, zl, zu))

    def gap(k: nat, w: a):
        return abs(X(k, w) - Z(w))

    for n in nat:
        for w in a:
            for k in nat:
                dn: abs(X(k, w)) <= Y(w) = d
                zw: Z(w) <= Y(w) and -Y(w) <= Z(w) = zb
                g1: gap(k, w) <= 2 * Y(w) = by(arith, dn, zw)
            s0: any(all(implies(n <= k, gap(k, w) <= s) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), s <= c) for c in real) for s in real) = L.tail_sup(v=lambda k: gap(k, w))
        s1: any(all(all(implies(n <= k, gap(k, w) <= V(w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), V(w) <= c) for c in real) for w in a) for V in funs) = by(L.skolem_thm, s0)
    s2: any(all(all(all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) for w in a) for n in nat) for W in processes) = by(L.skolem_thm, s1)
    W, hw = choose(s2)
    for n in nat:
        for w in a:
            b0: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = hw
            b1 = L.conjD1(b0)
    for n in nat:
        for w in a:
            b0: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) and all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = hw
            b2 = L.conjD2(b0)
    for n in nat:
        for w in a:
            for k in nat:
                if n <= k:
                    o: n <= k
                    dn: abs(X(k, w)) <= Y(w) = d
                    zw: Z(w) <= Y(w) and -Y(w) <= Z(w) = zb
                    g1: gap(k, w) <= 2 * Y(w) = by(arith, dn, zw)
            b3: all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = b2(n, w)
            wu: W(n, w) <= 2 * Y(w) = by(b3, g1)
    for n in nat:
        for w in a:
            o: n <= n = linarith
            b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
            b5: gap(n, w) <= W(n, w) = b4
            b6: 0 <= gap(n, w) = L.real_abs_pos
            w0: 0 <= W(n, w) = linarith(b5, b6)
    for n in nat:
        for w in a:
            for k in nat:
                if Suc(n) <= k:
                    o: Suc(n) <= k
                    o1: n <= k = linarith(o)
                    b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
                    b5: gap(k, w) <= W(n, w) = b4
            b3: all(implies(all(implies(Suc(n) <= k, gap(k, w) <= c) for k in nat), W(Suc(n), w) <= c) for c in real) = b2(Suc(n), w)
            wd: W(Suc(n), w) <= W(n, w) = by(b3, b5)
    for n in nat:
        for e in real:
            for k in nat:
                rk: random_var(M, X(k)) = rn
                gr: random_var(M, lambda w: gap(k, w)) = L.rv_abs(sg, L.rv_sub(sg, rk, zr))
                e0: {w for w in a if gap(k, w) <= e} in M = L.rv_le(gr)
                c0: {w for w in a if ~(n <= k)} in M = L.event_const(sg)
                e1: {w for w in a if ~(n <= k) or gap(k, w) <= e} in M = L.event_or(sg, c0, e0)
            e2: {w for w in a if all(~(n <= k) or gap(k, w) <= e for k in nat)} in M = L.event_all(sg, e1)
            for w in a:
                if all(~(n <= k) or gap(k, w) <= e for k in nat):
                    al: all(~(n <= k) or gap(k, w) <= e for k in nat)
                    for k in nat:
                        if n <= k:
                            o: n <= k
                            a1: ~(n <= k) or gap(k, w) <= e = al
                            a2: gap(k, w) <= e = by(auto, a1, o)
                    b3: all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = b2(n, w)
                    one: W(n, w) <= e = by(b3, a2)
                if W(n, w) <= e:
                    le: W(n, w) <= e
                    for k in nat:
                        if n <= k:
                            o: n <= k
                            b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
                            b5: gap(k, w) <= W(n, w) = b4
                            b6: gap(k, w) <= e = linarith(b5, le)
                        b7: ~(n <= k) or gap(k, w) <= e = auto
                    two: all(~(n <= k) or gap(k, w) <= e for k in nat) = b7
                j: all(~(n <= k) or gap(k, w) <= e for k in nat) == (W(n, w) <= e) = L.iffI
            f: {w for w in a if W(n, w) <= e} in M = L.event_same(e2, j)
        wr: random_var(M, W(n)) = L.random_var_def
    y2: has_lebesgue_integral(D, m, lambda w: 2 * Y(w), 2 * q) = lebesgue_integral_scale(y)
    for n in nat:
        for w in a:
            c1: 0 <= W(n, w) = w0
            c2: W(n, w) <= 2 * Y(w) = wu
            c3: -(2 * Y(w)) <= W(n, w) = linarith(c1, c2)
        we: any(has_lebesgue_integral(D, m, W(n), r) for r in real) = lebesgue_integral_dominated(y2, wr(n), c3, wu(n))
    rs: any(all(has_lebesgue_integral(D, m, W(n), r(n)) for n in nat) for r in coeffs) = by(L.skolem_thm, we)
    r, hr = choose(rs)
    for n in nat:
        r1: has_lebesgue_integral(D, m, W(n), r(n)) = hr
        r2: has_lebesgue_integral(D, m, lambda w: -real(1) * W(n, w), -real(1) * r(n)) = lebesgue_integral_scale(r1)
        for w in a:
            c2: W(Suc(n), w) <= W(n, w) = wd
            up: -real(1) * W(n, w) <= -real(1) * W(Suc(n), w) = linarith(c2)
    for n in nat:
        q1: has_lebesgue_integral(D, m, lambda w: -real(1) * W(n, w), -real(1) * r(n)) = r2
        q2: has_lebesgue_integral(D, m, lambda w: -real(1) * W(Suc(n), w), -real(1) * r(Suc(n))) = r2
        ri: -real(1) * r(n) <= -real(1) * r(Suc(n)) = lebesgue_integral_mono(q1, q2, up(n))
    for n in nat:
        q1: has_lebesgue_integral(D, m, W(n), r(n)) = hr
        q2: 0 <= r(n) = measure_pos_nonneg(g, lint_nonneg_pos(q1, w0(n)), w0(n))
        rb: -real(1) * r(n) <= 0 = linarith(q2)
    mm, hm = choose(L.seq_lim_increasing(ri, rb, u=lambda n: -real(1) * r(n)))
    hm1: seq_lim(lambda n: -real(1) * r(n), mm) = L.conjD1(hm)
    for w in a:
        lw: seq_lim(lambda n: X(n, w), Z(w)) = l
        for e in real:
            if 0 < e:
                pos: 0 < e
                half: 0 < e / 2 = linarith(pos)
                N, near = choose(L.seq_lim_near(lw, half))
                for n in nat:
                    if N <= n:
                        o: N <= n
                        for k in nat:
                            if n <= k:
                                o1: n <= k
                                o2: N <= k = linarith(o, o1)
                                t1: abs(X(k, w) - Z(w)) < e / 2 = near
                                t2: gap(k, w) <= e / 2 = linarith(t1)
                        b3: all(implies(all(implies(n <= k, gap(k, w) <= c) for k in nat), W(n, w) <= c) for c in real) = b2(n, w)
                        t3: W(n, w) <= e / 2 = by(b3, t2)
                        t4: 0 <= W(n, w) = w0
                        t5: abs(-real(1) * W(n, w) - 0) < e = by(arith, t3, t4, pos)
                _: any(all(implies(N <= n, abs(-real(1) * W(n, w) - 0) < e) for n in nat) for N in nat) = by(t5, witness=N)
        wl: seq_lim(lambda n: -real(1) * W(n, w), 0) = L.seq_lim_def
    lim0: has_lebesgue_integral(D, m, lambda w: real(0), mm) = lebesgue_integral_monotone(r2, up, wl, hm1, X=lambda n: lambda w: -real(1) * W(n, w), p=lambda n: -real(1) * r(n))
    e0: 0 <= real(0) = linarith
    ind = lebesgue_integral_indicator(g, L.conjD1(measure_empty(g)), e0)
    for w in a:
        ne: ~(w in Set[a]()) = L.member_empty
        iz: (real(0) if w in Set[a]() else 0) == real(0) = L.if_not_P1(ne)
    mz: real(0) * m(Set[a]()) == 0 = ring
    zero: has_lebesgue_integral(D, m, lambda w: real(0), 0) = lint_same(ind, iz, mz)
    m0: mm == 0 = lebesgue_integral_unique(lim0, zero)
    hm2: seq_lim(lambda n: -real(1) * r(n), 0) = L.seq_lim_value(hm1, m0)
    for n in nat:
        x1: has_lebesgue_integral(D, m, X(n), p(n)) = h
        x2: has_lebesgue_integral(D, m, W(n), r(n)) = hr
        x3: has_lebesgue_integral(D, m, lambda w: Z(w) + W(n, w), z + r(n)) = lebesgue_integral_add(ez, x2)
        x4: has_lebesgue_integral(D, m, lambda w: Z(w) - W(n, w), z - r(n)) = lebesgue_integral_sub(ez, x2)
        for w in a:
            o: n <= n = linarith
            b4: all(implies(n <= k, gap(k, w) <= W(n, w)) for k in nat) = b1(n, w)
            b5: abs(X(n, w) - Z(w)) <= W(n, w) = b4
            i1: X(n, w) <= Z(w) + W(n, w) = by(arith, b5)
            i2: Z(w) - W(n, w) <= X(n, w) = by(arith, b5)
            i3 = L.conjI(i1, i2)
        for w in a:
            i4: X(n, w) <= Z(w) + W(n, w) and Z(w) - W(n, w) <= X(n, w) = i3
            i5: X(n, w) <= Z(w) + W(n, w) = L.conjD1(i4)
        for w in a:
            i4: X(n, w) <= Z(w) + W(n, w) and Z(w) - W(n, w) <= X(n, w) = i3
            i6: Z(w) - W(n, w) <= X(n, w) = L.conjD2(i4)
        u1: p(n) <= z + r(n) = lebesgue_integral_mono(x1, x3, i5)
        u2: z - r(n) <= p(n) = lebesgue_integral_mono(x4, x1, i6)
        u3: abs(p(n) - z) <= r(n) = by(arith, u1, u2)
    for e in real:
        if 0 < e:
            pos: 0 < e
            N, near = choose(L.seq_lim_near(hm2, pos))
            for n in nat:
                if N <= n:
                    v1: abs(-real(1) * r(n) - 0) < e = near
                    v2: abs(p(n) - z) <= r(n) = u3
                    v3: abs(p(n) - z) < e = by(arith, v1, v2)
            _: any(all(implies(N <= n, abs(p(n) - z) < e) for n in nat) for N in nat) = by(v3, witness=N)
    pl: seq_lim(p, z) = L.seq_lim_def
    both = L.conjI(ez, pl)
    return by(both, witness=z)




# The statements of the theorems above, each stored after the one before it.
NEW = [
    ('real_measurable_sets', {'name': 'measure_empty',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ ∅ ∈ D ∧ m ∅ = 0'}),
    ('measure_empty', {'name': 'measure_nonneg',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_measure D m ⟶ A ∈ D ⟶ 0 ≤ m A'}),
    ('measure_nonneg', {'name': 'measure_diff',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'B': "'a set"},
      'prop': 'is_measure D m ⟶ A ∈ D ⟶ B ∈ D ⟶ diff A B ∈ D'}),
    ('measure_diff', {'name': 'measure_count',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'b': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. S n ∈ D) ',
               '   ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ',
               '      ⟶ (∀k. psum (λn. m (S n)) k ≤ b) ',
               '         ⟶ {w. ∃n. w ∈ S n} ∈ D ∧ seq_lim (psum (λn. m (S n))) (m ({w. ∃n. w ∈ S n}))']}),
    ('measure_count', {'name': 'measure_inter',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'B': "'a set"},
      'prop': 'is_measure D m ⟶ A ∈ D ⟶ B ∈ D ⟶ A ∩ B ∈ D'}),
    ('measure_inter', {'name': 'measure_eq',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'B': "'a set"},
      'prop': 'A ∈ D ⟶ (∀w. w ∈ A ⟷ w ∈ B) ⟶ B ∈ D ∧ m A = m B'}),
    ('measure_eq', {'name': 'measure_nat_two', 'ty': 'thm', 'vars': {'n': 'nat'}, 'prop': '(n = 0 ∨ n = 1) ∨ 2 ≤ n'}),
    ('measure_nat_two', {'name': 'measure_seq_exists',
      'ty': 'thm',
      'vars': {'A': "'a set", 'B': "'a set"},
      'prop': '∃S. (S (0::nat) = A ∧ S 1 = B) ∧ (∀n. 2 ≤ n ⟶ S n = ∅)'}),
    ('measure_seq_exists', {'name': 'measure_two_seq',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'A': "'a set",
               'B': "'a set",
               'S': "nat ⇒ 'a set",
               'n': 'nat'},
      'prop': ['is_measure D m ',
               '⟶ A ∈ D ',
               '   ⟶ B ∈ D ',
               '      ⟶ S 0 = A ',
               '         ⟶ S 1 = B ',
               '            ⟶ (∀n1. 2 ≤ n1 ⟶ S n1 = ∅) ⟶ (S n ∈ D ∧ 0 ≤ m (S n)) ∧ (2 ≤ n ⟶ m (S n) = '
               '0)']}),
    ('measure_two_seq', {'name': 'measure_two_seq_apart',
      'ty': 'thm',
      'vars': {'A': "'a set", 'B': "'a set", 'S': "nat ⇒ 'a set", 'i': 'nat', 'j': 'nat', 'w': "'a"},
      'prop': ['S 0 = A ',
               '⟶ S 1 = B ',
               '   ⟶ (∀n. 2 ≤ n ⟶ S n = ∅) ⟶ (∀w1. ¬(w1 ∈ A ∧ w1 ∈ B)) ⟶ w ∈ S i ⟶ w ∈ S j ⟶ i = j']}),
    ('measure_two_seq_apart', {'name': 'measure_two',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': ['is_measure D m ',
               '⟶ A ∈ D ',
               '   ⟶ B ∈ D ',
               '      ⟶ (∀w. ¬(w ∈ A ∧ w ∈ B)) ⟶ (∀w. w ∈ C ⟷ w ∈ A ∨ w ∈ B) ⟶ C ∈ D ∧ m C = m A + m B']}),
    ('measure_two', {'name': 'measure_union',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': ['is_measure D m ',
               '⟶ A ∈ D ⟶ B ∈ D ⟶ (∀w. w ∈ C ⟷ w ∈ A ∨ w ∈ B) ⟶ C ∈ D ∧ m C = m A + m (diff B A)']}),
    ('measure_union', {'name': 'measure_mono',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'B': "'a set"},
      'prop': 'is_measure D m ⟶ A ∈ D ⟶ B ∈ D ⟶ (∀w. w ∈ A ⟶ w ∈ B) ⟶ m A ≤ m B'}),
    ('measure_mono', {'name': 'measure_ex_below_step',
      'ty': 'thm',
      'vars': {'Q': 'nat ⇒ bool', 'n': 'nat'},
      'prop': '(∃k. k < Suc n ∧ Q k) ⟷ (∃k. k < n ∧ Q k) ∨ Q n'}),
    ('measure_ex_below_step', {'name': 'measure_before',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': ['is_measure D m ',
               '⟶ (∀n1. S n1 ∈ D) ',
               '   ⟶ {w. ∃k. k < n ∧ w ∈ S k} ∈ D ∧ ',
               '      psum (λn1. m (diff (S n1) ({w. ∃k. k < n1 ∧ w ∈ S k}))) n = ',
               '      m ({w. ∃k. k < n ∧ w ∈ S k})']}),
    ('measure_before', {'name': 'measure_new_apart',
      'ty': 'thm',
      'vars': {'S': "nat ⇒ 'a set", 'i': 'nat', 'j': 'nat', 'w': "'a"},
      'prop': ['w ∈ diff (S i) ({w1. ∃k. k < i ∧ w1 ∈ S k}) ',
               '⟶ w ∈ diff (S j) ({w1. ∃k. k < j ∧ w1 ∈ S k}) ⟶ ¬(i < j)']}),
    ('measure_new_apart', {'name': 'measure_bounded_union',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'E': "'a set"},
      'prop': ['is_measure D m ',
               '⟶ (∀n. S n ∈ D) ⟶ E ∈ D ⟶ (∀n. ∀w. w ∈ S n ⟶ w ∈ E) ⟶ {w. ∃n. w ∈ S n} ∈ D']}),
    ('measure_bounded_union', {'name': 'measure_cut_in',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'E': "'a set", 'A': "'a set"},
      'prop': 'A ∈ cut_sets D E ⟷ A ∩ E ∈ D'}),
    ('measure_cut_in', {'name': 'measure_cut_sigma',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'E': "'a set"},
      'prop': 'is_measure D m ⟶ E ∈ D ⟶ sigma_algebra (cut_sets D E)'}),
    ('measure_cut_sigma', {'name': 'measure_count_in',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'E': "'a set"},
      'prop': ['is_measure D m ',
               '⟶ (∀n. S n ∈ D) ',
               '   ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ',
               '      ⟶ E ∈ D ',
               '         ⟶ (∀n. ∀w. w ∈ S n ⟶ w ∈ E) ⟶ seq_lim (psum (λn. m (S n))) (m ({w. ∃n. w ∈ S '
               'n}))']}),
    ('measure_count_in', {'name': 'measure_apart_of_empty',
      'ty': 'thm',
      'vars': {'S': "nat ⇒ 'a set", 'i': 'nat', 'j': 'nat', 'w': "'a"},
      'prop': '(∀m. ∀n. ¬(m = n) ⟶ S m ∩ S n = ∅) ⟶ w ∈ S i ⟶ w ∈ S j ⟶ i = j'}),
    ('measure_apart_of_empty', {'name': 'measure_quot_form',
      'ty': 'thm',
      'vars': {'x': 'real', 'y': 'real'},
      'prop': 'x / y = 1 / y * x'}),
    ('measure_quot_form', {'name': 'measure_cut_space',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'E': "'a set"},
      'prop': 'is_measure D m ⟶ E ∈ D ⟶ 0 < m E ⟶ prob_space (cut_sets D E) (cut_prob m E)'}),
    ('measure_cut_space', {'name': 'is_measure_prob_space',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'P': "'a set ⇒ real"},
      'prop': 'prob_space M P ⟶ (is_measure M P ∧ univ ∈ M) ∧ P univ = 1'}),
    ('is_measure_prob_space', {'name': 'prob_space_of_is_measure',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'P': "'a set ⇒ real"},
      'prop': 'is_measure M P ⟶ univ ∈ M ⟶ P univ = 1 ⟶ prob_space M P'}),
    ('prob_space_of_is_measure', {'name': 'lint_pos_intro',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'p': 'real'},
      'prop': ['(∀Z. ∀s. simple_var D m Z s ∧ (∀w. Z w ≤ X w) ⟶ s ≤ p) ',
               '⟶ (∀b. (∀Z. ∀s. simple_var D m Z s ∧ (∀w. Z w ≤ X w) ⟶ s ≤ b) ⟶ p ≤ b) ',
               '   ⟶ expect_pos D m X p']}),
    ('lint_pos_intro', {'name': 'lint_pos_exists',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'b': 'real',
               'Z0': "'a ⇒ real",
               's0': 'real'},
      'prop': ['simple_var D m Z0 s0 ',
               '⟶ (∀w. Z0 w ≤ X w) ',
               '   ⟶ (∀Z. ∀s. simple_var D m Z s ∧ (∀w. Z w ≤ X w) ⟶ s ≤ b) ',
               '      ⟶ (∃p. expect_pos D m X p ∧ p ≤ b)']}),
    ('lint_pos_exists', {'name': 'measure_zero_simple',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ simple_var D m (λw. 0) 0'}),
    ('measure_zero_simple', {'name': 'measure_pos_nonneg',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'p': 'real'},
      'prop': 'is_measure D m ⟶ expect_pos D m X p ⟶ (∀w. 0 ≤ X w) ⟶ 0 ≤ p'}),
    ('measure_pos_nonneg', {'name': 'measure_simple_to_cut',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Z': "'a ⇒ real", 's': 'real'},
      'prop': ['is_measure D m ',
               '⟶ simple_var D m Z s ',
               '   ⟶ (∃E. E ∈ D ∧ ',
               '         (m E = 0 ⟶ s = 0) ∧ ',
               '         (0 < m E ⟶ simple_var (cut_sets D E) (cut_prob m E) Z (1 / m E * s)))']}),
    ('measure_simple_to_cut', {'name': 'measure_cut_to_simple',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'E': "'a set", 'Z': "'a ⇒ real", 't': 'real'},
      'prop': ['is_measure D m ',
               '⟶ E ∈ D ',
               '   ⟶ 0 < m E ',
               '      ⟶ simple_var (cut_sets D E) (cut_prob m E) Z t ',
               '         ⟶ simple_var D m (λw. if w ∈ E then Z w else 0) (m E * t)']}),
    ('measure_cut_to_simple', {'name': 'measure_simple_to_cut2',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Z': "'a ⇒ real", 's': 'real'},
      'prop': ['is_measure D m ',
               '⟶ simple_var D m Z s ',
               '   ⟶ (∃E. E ∈ D ∧ ',
               '         (∀G. G ∈ D ',
               '            ⟶ (∀w. w ∈ E ⟶ w ∈ G) ',
               '               ⟶ (m G = 0 ⟶ s = 0) ∧ ',
               '                  (0 < m G ⟶ simple_var (cut_sets D G) (cut_prob m G) Z (1 / m G * '
               's))))']}),
    ('measure_simple_to_cut2', {'name': 'measure_simple_below',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               's': 'real',
               't': 'real'},
      'prop': ['is_measure D m ', '⟶ simple_var D m X s ⟶ simple_var D m Y t ⟶ (∀w. X w ≤ Y w) ⟶ s ≤ t']}),
    ('measure_simple_below', {'name': 'measure_cut_lift',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'E': "'a set", 'Q': "'a ⇒ bool"},
      'prop': '{w. Q w} ∈ cut_sets D E ⟶ (∀w. Q w ⟶ w ∈ E) ⟶ {w. Q w} ∈ D'}),
    ('measure_cut_lift', {'name': 'measure_cut_rv',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'E': "'a set", 'X': "'a ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ E ∈ D ',
               '   ⟶ (∀w. 0 ≤ X w) ⟶ (∀c. 0 < c ⟶ {w. c ≤ X w} ∈ D) ⟶ random_var (cut_sets D E) X']}),
    ('measure_cut_rv', {'name': 'lint_lev_diff',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'U': "'a ⇒ real", 'V': "'a ⇒ real", 'c': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ U w) ',
               '   ⟶ (∀w. 0 ≤ V w) ',
               '      ⟶ (∀c1. 0 < c1 ⟶ {w. c1 ≤ U w} ∈ D) ',
               '         ⟶ (∀c1. 0 < c1 ⟶ {w. c1 ≤ V w} ∈ D) ⟶ 0 < c ⟶ {w. c ≤ U w - V w} ∈ D']}),
    ('lint_lev_diff', {'name': 'lint_lev_add',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'U': "'a ⇒ real", 'V': "'a ⇒ real", 'c': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ U w) ',
               '   ⟶ (∀w. 0 ≤ V w) ',
               '      ⟶ (∀c1. 0 < c1 ⟶ {w. c1 ≤ U w} ∈ D) ',
               '         ⟶ (∀c1. 0 < c1 ⟶ {w. c1 ≤ V w} ∈ D) ⟶ 0 < c ⟶ {w. c ≤ U w + V w} ∈ D']}),
    ('lint_lev_add', {'name': 'lint_pos_cut',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'E': "'a set", 'X': "'a ⇒ real", 'p': 'real'},
      'prop': ['is_measure D m ',
               '⟶ E ∈ D ',
               '   ⟶ 0 < m E ',
               '      ⟶ (∀w. 0 ≤ X w) ',
               '         ⟶ expect_pos D m X p ',
               '            ⟶ (∃q. expect_pos (cut_sets D E) (cut_prob m E) X q ∧ m E * q ≤ p)']}),
    ('lint_pos_cut', {'name': 'lint_pos_add',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'p': 'real',
               'q': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ X w) ',
               '   ⟶ (∀w. 0 ≤ Y w) ',
               '      ⟶ (∀c. 0 < c ⟶ {w. c ≤ X w} ∈ D) ',
               '         ⟶ (∀c. 0 < c ⟶ {w. c ≤ Y w} ∈ D) ',
               '            ⟶ expect_pos D m X p ⟶ expect_pos D m Y q ⟶ expect_pos D m (λw. X w + Y w) '
               '(p + q)']}),
    ('lint_pos_add', {'name': 'lint_pos_below',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'Y': "'a ⇒ real", 'q': 'real'},
      'prop': ['is_measure D m ',
               '⟶ expect_pos D m Y q ',
               '   ⟶ (∀w. 0 ≤ X w) ⟶ (∀w. X w ≤ Y w) ⟶ (∃p. expect_pos D m X p ∧ p ≤ q)']}),
    ('lint_pos_below', {'name': 'lebesgue_integral_difference',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'U': "'a ⇒ real",
               'V': "'a ⇒ real",
               'p': 'real',
               'q': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ U w) ',
               '   ⟶ (∀w. 0 ≤ V w) ',
               '      ⟶ (∀c. 0 < c ⟶ {w. c ≤ U w} ∈ D) ',
               '         ⟶ (∀c. 0 < c ⟶ {w. c ≤ V w} ∈ D) ',
               '            ⟶ expect_pos D m U p ',
               '               ⟶ expect_pos D m V q ⟶ (∀w. X w = U w - V w) ⟶ has_lebesgue_integral D m '
               'X (p - q)']}),
    ('lebesgue_integral_difference', {'name': 'measure_level_parts',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'c': 'real'},
      'prop': ['level_sets D X ',
               '⟶ 0 < c ',
               '   ⟶ {w. c ≤ (if 0 ≤ X w then X w else 0)} ∈ D ∧ ',
               '      {w. c ≤ (if 0 ≤ X w then 0 else -(X w))} ∈ D']}),
    ('measure_level_parts', {'name': 'lint_parts',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ (∃U. ∃V. ∃p. ∃q. ((∀w. 0 ≤ U w) ∧ (∀w. 0 ≤ V w)) ∧ ',
               '            ((∀c. 0 < c ⟶ {w. c ≤ U w} ∈ D) ∧ (∀c. 0 < c ⟶ {w. c ≤ V w} ∈ D)) ∧ ',
               '            (expect_pos D m U p ∧ expect_pos D m V q) ∧ ',
               '            r = p - q ∧ (∀w. X w = U w - V w ∧ abs (X w) = U w + V w))']}),
    ('lint_parts', {'name': 'lint_measure',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ is_measure D m'}),
    ('lint_measure', {'name': 'lebesgue_integral_unique',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real', 's': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ has_lebesgue_integral D m X s ⟶ r = s'}),
    ('lebesgue_integral_unique', {'name': 'lebesgue_integral_eq',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ lebesgue_integral D m X = r'}),
    ('lebesgue_integral_eq', {'name': 'lint_same',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ (∀w. X w = Y w) ⟶ r = s ⟶ has_lebesgue_integral D m Y s']}),
    ('lint_same', {'name': 'lint_pos',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'p': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀w. 0 ≤ X w) ',
               '   ⟶ (∀c. 0 < c ⟶ {w. c ≤ X w} ∈ D) ',
               '      ⟶ expect_pos D m X p ⟶ has_lebesgue_integral D m X p']}),
    ('lint_pos', {'name': 'lebesgue_integral_add',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ has_lebesgue_integral D m Y s ',
               '   ⟶ has_lebesgue_integral D m (λw. X w + Y w) (r + s)']}),
    ('lebesgue_integral_add', {'name': 'lebesgue_integral_abs',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ (∃s. has_lebesgue_integral D m (λw. abs (X w)) s ∧ abs r ≤ s)']}),
    ('lebesgue_integral_abs', {'name': 'lebesgue_integral_neg',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ has_lebesgue_integral D m (λw. -(X w)) (-r)'}),
    ('lebesgue_integral_neg', {'name': 'has_expect_lebesgue',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_expect M P X r ⟷ has_lebesgue_integral M P X r ∧ univ ∈ M ∧ P univ = 1'}),
    ('has_expect_lebesgue', {'name': 'lint_pos_scale',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'p': 'real', 'c': 'real'},
      'prop': 'expect_pos D m X p ⟶ 0 < c ⟶ expect_pos D m (λw. c * X w) (c * p)'}),
    ('lint_pos_scale', {'name': 'lint_lev_scale',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'X': "'a ⇒ real", 'c': 'real', 'k': 'real'},
      'prop': '(∀k1. 0 < k1 ⟶ {w. k1 ≤ X w} ∈ D) ⟶ 0 < c ⟶ 0 < k ⟶ {w. k ≤ c * X w} ∈ D'}),
    ('lint_lev_scale', {'name': 'lint_scale_pos',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real', 'c': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ 0 < c ⟶ has_lebesgue_integral D m (λw. c * X w) (c * r)']}),
    ('lint_scale_pos', {'name': 'lebesgue_integral_scale',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real', 'c': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ has_lebesgue_integral D m (λw. c * X w) (c * r)'}),
    ('lebesgue_integral_scale', {'name': 'measure_real_in',
      'ty': 'thm',
      'vars': {'A': 'real set'},
      'prop': 'A ∈ real_measurable_sets ⟷ real_measurable A'}),
    ('measure_real_in', {'name': 'measure_real_value',
      'ty': 'thm',
      'vars': {'A': 'real set'},
      'prop': 'real_measurable A ⟶ has_real_measure A (real_measure A)'}),
    ('measure_real_value', {'name': 'measure_real_parts',
      'ty': 'thm',
      'vars': {'S': 'nat ⇒ real set', 'n': 'nat'},
      'prop': ['(∀k. real_measurable (S k)) ',
               '⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ',
               '   ⟶ has_real_measure ({w. ∃k. k < n ∧ w ∈ S k}) (psum (λk. real_measure (S k)) n)']}),
    ('measure_real_parts', {'name': 'measure_nested_union',
      'ty': 'thm',
      'vars': {'T': 'nat ⇒ real set'},
      'prop': '⋃({y. ∃n. y = T n}) = {w. ∃n. w ∈ T n}'}),
    ('measure_nested_union', {'name': 'measure_nested_measure',
      'ty': 'thm',
      'vars': {'T': 'nat ⇒ real set', 'B': 'real'},
      'prop': ['(∀n. real_measurable (T n)) ',
               '⟶ (∀n. real_measure (T n) ≤ B) ',
               '   ⟶ (∀n. ∀w. w ∈ T n ⟶ w ∈ T (Suc n)) ',
               '      ⟶ real_measurable ({w. ∃n. w ∈ T n}) ∧ ',
               '         seq_lim (λn. real_measure (T n)) (real_measure ({w. ∃n. w ∈ T n}))']}),
    ('measure_nested_measure', {'name': 'is_measure_real_measure',
      'ty': 'thm',
      'vars': {},
      'prop': 'is_measure real_measurable_sets real_measure'}),
    ('is_measure_real_measure', {'name': 'measure_indicator_gauge',
      'ty': 'thm',
      'vars': {'A': 'real set', 'd': 'real'},
      'prop': ['real_measurable A ',
               '⟶ has_real_integral (λx. if x ∈ A then d else 0) (d * real_measure A) univ']}),
    ('measure_indicator_gauge', {'name': 'measure_simple_gauge',
      'ty': 'thm',
      'vars': {'Z': 'real ⇒ real', 's': 'real'},
      'prop': 'simple_var real_measurable_sets real_measure Z s ⟶ has_real_integral Z s univ'}),
    ('measure_simple_gauge', {'name': 'measure_gauge_layers',
      'ty': 'thm',
      'vars': {'E': 'real set', 'V': 'real ⇒ real', 'K': 'real', 'p': 'real', 'e': 'real'},
      'prop': ['E ∈ real_measurable_sets ',
               '⟶ 0 < real_measure E ',
               '   ⟶ (∀x. 0 ≤ V x) ',
               '      ⟶ (∀x. V x ≤ K) ',
               '         ⟶ (∀x. ¬(x ∈ E) ⟶ V x = 0) ',
               '            ⟶ (∀c. 0 < c ⟶ {w. c ≤ V w} ∈ real_measurable_sets) ',
               '               ⟶ expect_pos real_measurable_sets real_measure V p ',
               '                  ⟶ 0 < e ',
               '                     ⟶ (∃G. ∃H. ∃i. ∃j. has_real_integral G i univ ∧ ',
               '                                 has_real_integral H j univ ∧ ',
               '                                 abs (i - j) < e ∧ (∀x. x ∈ univ ⟶ G x ≤ V x ∧ V x ≤ H '
               'x) ∧ i ≤ p)']}),
    ('measure_gauge_layers', {'name': 'measure_gauge_bounded',
      'ty': 'thm',
      'vars': {'E': 'real set', 'V': 'real ⇒ real', 'K': 'real', 'p': 'real'},
      'prop': ['E ∈ real_measurable_sets ',
               '⟶ (∀x. 0 ≤ V x) ',
               '   ⟶ (∀x. V x ≤ K) ',
               '      ⟶ (∀x. ¬(x ∈ E) ⟶ V x = 0) ',
               '         ⟶ (∀c. 0 < c ⟶ {w. c ≤ V w} ∈ real_measurable_sets) ',
               '            ⟶ expect_pos real_measurable_sets real_measure V p ',
               '               ⟶ real_integrable_on V univ ∧ real_integral univ V ≤ p']}),
    ('measure_gauge_bounded', {'name': 'measure_trunc_near',
      'ty': 'thm',
      'vars': {'u': 'real'},
      'prop': ['0 ≤ u ',
               '⟶ (∃N. ∀n. N ≤ n ⟶ (if 1 / (of_nat n + 1) ≤ u then min u (of_nat n) else 0) = u)']}),
    ('measure_trunc_near', {'name': 'measure_trunc_step',
      'ty': 'thm',
      'vars': {'u': 'real', 'n': 'nat'},
      'prop': ['0 ≤ u ',
               '⟶ (if 1 / (of_nat n + 1) ≤ u then min u (of_nat n) else 0) ≤ ',
               '   (if 1 / (of_nat (Suc n) + 1) ≤ u then min u (of_nat (Suc n)) else 0) ∧ ',
               '   0 ≤ (if 1 / (of_nat n + 1) ≤ u then min u (of_nat n) else 0) ∧ ',
               '   (if 1 / (of_nat n + 1) ≤ u then min u (of_nat n) else 0) ≤ u ∧ ',
               '   (if 1 / (of_nat n + 1) ≤ u then min u (of_nat n) else 0) ≤ of_nat n']}),
    ('measure_trunc_step', {'name': 'measure_trunc_level',
      'ty': 'thm',
      'vars': {'U': 'real ⇒ real', 'n': 'nat', 'c': 'real'},
      'prop': ['(∀x. 0 ≤ U x) ',
               '⟶ (∀c1. 0 < c1 ⟶ {w. c1 ≤ U w} ∈ real_measurable_sets) ',
               '   ⟶ 0 < c ',
               '      ⟶ {w. c ≤ (if 1 / (of_nat n + 1) ≤ U w then min (U w) (of_nat n) else 0)} ∈ ',
               '         real_measurable_sets']}),
    ('measure_trunc_level', {'name': 'lint_gauge_pos',
      'ty': 'thm',
      'vars': {'U': 'real ⇒ real', 'p': 'real'},
      'prop': ['(∀x. 0 ≤ U x) ',
               '⟶ (∀c. 0 < c ⟶ {w. c ≤ U w} ∈ real_measurable_sets) ',
               '   ⟶ expect_pos real_measurable_sets real_measure U p ⟶ has_real_integral U p univ']}),
    ('lint_gauge_pos', {'name': 'measure_ramp_facts',
      'ty': 'thm',
      'vars': {'f': 'real ⇒ real', 'c': 'real', 'k': 'nat', 'x': 'real'},
      'prop': ['(0 ≤ min 1 (of_nat k * max (c - f x) 0) ∧ min 1 (of_nat k * max (c - f x) 0) ≤ 1) ∧ ',
               'min 1 (of_nat k * max (c - f x) 0) ≤ min 1 (of_nat (Suc k) * max (c - f x) 0)']}),
    ('measure_ramp_facts', {'name': 'measure_ramp_limit',
      'ty': 'thm',
      'vars': {'f': 'real ⇒ real', 'c': 'real', 'x': 'real'},
      'prop': ['seq_lim (λk. min 1 (of_nat k * max (c - f x) 0)) ',
               '  (if x ∈ {w. f w < c} then 1 else 0)']}),
    ('measure_ramp_limit', {'name': 'measure_below_measurable',
      'ty': 'thm',
      'vars': {'f': 'real ⇒ real', 'c': 'real', 'n': 'nat'},
      'prop': ['real_integrable_on f univ ',
               '⟶ (∀x. 0 ≤ f x) ',
               '   ⟶ real_measurable ({w. f w < c} ∩ real_closed_interval (-(of_nat n)) (of_nat n))']}),
    ('measure_below_measurable', {'name': 'measure_gauge_level',
      'ty': 'thm',
      'vars': {'f': 'real ⇒ real', 'J': 'real', 'c': 'real'},
      'prop': ['has_real_integral f J univ ',
               '⟶ (∀x. 0 ≤ f x) ⟶ 0 < c ⟶ {w. c ≤ f w} ∈ real_measurable_sets']}),
    ('measure_gauge_level', {'name': 'measure_gauge_lint_pos',
      'ty': 'thm',
      'vars': {'f': 'real ⇒ real', 'J': 'real'},
      'prop': ['has_real_integral f J univ ',
               '⟶ (∀x. 0 ≤ f x) ',
               '   ⟶ expect_pos real_measurable_sets real_measure f J ∧ ',
               '      (∀c. 0 < c ⟶ {w. c ≤ f w} ∈ real_measurable_sets)']}),
    ('measure_gauge_lint_pos', {'name': 'lebesgue_gauge',
      'ty': 'thm',
      'vars': {'f': 'real ⇒ real', 'r': 'real'},
      'prop': ['has_lebesgue_integral real_measurable_sets real_measure f r ⟷ ',
               'absolutely_real_integrable_on f univ ∧ has_real_integral f r univ']}),
    ('lebesgue_gauge', {'name': 'lebesgue_integral_indicator',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set", 'c': 'real'},
      'prop': ['is_measure D m ',
               '⟶ A ∈ D ⟶ 0 ≤ c ⟶ has_lebesgue_integral D m (λw. if w ∈ A then c else 0) (c * m A)']}),
    ('lebesgue_integral_indicator', {'name': 'measure_l1_mem',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real"},
      'prop': 'X ∈ nset (l1_space D m) ⟷ (∃r. has_lebesgue_integral D m X r)'}),
    ('measure_l1_mem', {'name': 'measure_l1_norm',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_lebesgue_integral D m (λw. abs (X w)) r ⟶ nnorm (l1_space D m) X = r'}),
    ('measure_l1_norm', {'name': 'lebesgue_integral_mono',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ has_lebesgue_integral D m Y s ⟶ (∀w. X w ≤ Y w) ⟶ r ≤ s']}),
    ('lebesgue_integral_mono', {'name': 'is_nspace_l1_space',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ is_nspace (l1_space D m)'}),
    ('is_nspace_l1_space', {'name': 'measure_measurable_in',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'A': "'a set"},
      'prop': 'A ∈ measurable_sets D ⟷ (∀B. B ∈ D ⟶ A ∩ B ∈ D)'}),
    ('measure_measurable_in', {'name': 'measure_measurable_cut',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'A': "'a set"},
      'prop': 'A ∈ measurable_sets D ⟷ (∀B. B ∈ D ⟶ A ∈ cut_sets D B)'}),
    ('measure_measurable_cut', {'name': 'sigma_algebra_measurable_sets',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ sigma_algebra (measurable_sets D)'}),
    ('sigma_algebra_measurable_sets', {'name': 'measure_measurable_finite',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_measure D m ⟶ A ∈ D ⟶ A ∈ measurable_sets D'}),
    ('measure_measurable_finite', {'name': 'measure_rect_part',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'E': "'b set set",
               'k': "'b set ⇒ real",
               'A0': "'a set",
               'B0': "'b set",
               'A': "'a set",
               'B': "'b set"},
      'prop': ['is_measure D m ',
               '⟶ is_measure E k ',
               '   ⟶ A0 ∈ D ',
               '      ⟶ B0 ∈ E ',
               '         ⟶ A ∈ D ',
               '            ⟶ B ∈ E ',
               '               ⟶ has_lebesgue_integral D m ',
               '                    (λx. if x ∈ A then k ({y. x ∈ A0 ∧ y ∈ B0} ∩ B) else 0) ',
               '                    (k (B0 ∩ B) * m (A0 ∩ A))']}),
    ('measure_rect_part', {'name': 'measure_product_rectangle',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'E': "'b set set",
               'k': "'b set ⇒ real",
               'A0': "'a set",
               'B0': "'b set"},
      'prop': ['is_measure D m ',
               '⟶ is_measure E k ',
               '   ⟶ A0 ∈ D ⟶ B0 ∈ E ⟶ has_product D m E k (λx. λy. x ∈ A0 ∧ y ∈ B0) (k B0 * m A0)']}),
    ('measure_product_rectangle', {'name': 'measure_on_parts',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['measure_on M D m ',
               '⟶ is_measure D m ∧ ',
               '   sigma_algebra M ∧ (∀A. A ∈ D ⟶ A ∈ M) ∧ (∀A. ∀B. A ∈ M ⟶ B ∈ D ⟶ A ∩ B ∈ D)']}),
    ('measure_on_parts', {'name': 'measure_on_intro',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['is_measure D m ',
               '⟶ sigma_algebra M ',
               '   ⟶ (∀A. A ∈ D ⟶ A ∈ M) ⟶ (∀A. ∀B. A ∈ M ⟶ B ∈ D ⟶ A ∩ B ∈ D) ⟶ measure_on M D m']}),
    ('measure_on_intro', {'name': 'measure_on_measurable_sets',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': 'is_measure D m ⟶ measure_on (measurable_sets D) D m'}),
    ('measure_on_measurable_sets', {'name': 'measure_on_largest',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'D': "'a set set", 'm': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'measure_on M D m ⟶ A ∈ M ⟶ A ∈ measurable_sets D'}),
    ('measure_on_largest', {'name': 'random_var_measurable_sets',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ random_var (measurable_sets D) X'}),
    ('random_var_measurable_sets', {'name': 'has_integral_on_parts',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'r': 'real'},
      'prop': ['has_integral_on M D m X r ',
               '⟶ measure_on M D m ∧ random_var M X ∧ has_lebesgue_integral D m X r']}),
    ('has_integral_on_parts', {'name': 'has_integral_on_intro',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'r': 'real'},
      'prop': ['measure_on M D m ',
               '⟶ random_var M X ⟶ has_lebesgue_integral D m X r ⟶ has_integral_on M D m X r']}),
    ('has_integral_on_intro', {'name': 'has_integral_on_measurable_sets',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_integral_on (measurable_sets D) D m X r ⟷ has_lebesgue_integral D m X r'}),
    ('has_integral_on_measurable_sets', {'name': 'has_integral_on_value',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'N': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': 'has_integral_on M D m X r ⟶ has_integral_on N D m X s ⟶ r = s'}),
    ('has_integral_on_value', {'name': 'has_integral_on_add',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': ['has_integral_on M D m X r ',
               '⟶ has_integral_on M D m Y s ⟶ has_integral_on M D m (λw. X w + Y w) (r + s)']}),
    ('has_integral_on_add', {'name': 'has_integral_on_scale',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'r': 'real',
               'c': 'real'},
      'prop': 'has_integral_on M D m X r ⟶ has_integral_on M D m (λw. c * X w) (c * r)'}),
    ('has_integral_on_scale', {'name': 'has_integral_on_mono',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': 'has_integral_on M D m X r ⟶ has_integral_on M D m Y s ⟶ (∀w. X w ≤ Y w) ⟶ r ≤ s'}),
    ('has_integral_on_mono', {'name': 'measure_on_prob',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'P': "'a set ⇒ real"},
      'prop': 'prob_space M P ⟷ measure_on M M P ∧ P univ = 1'}),
    ('measure_on_prob', {'name': 'has_expect_integral_on',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'P': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_expect M P X r ⟷ has_integral_on M M P X r ∧ P univ = 1'}),
    ('has_expect_integral_on', {'name': 'measure_sigma_inter',
      'ty': 'thm',
      'vars': {'F': "'a set set", 'A': "'a set", 'B': "'a set"},
      'prop': 'sigma_algebra F ⟶ A ∈ F ⟶ B ∈ F ⟶ A ∩ B ∈ F'}),
    ('measure_sigma_inter', {'name': 'measure_sigma_diff',
      'ty': 'thm',
      'vars': {'F': "'a set set", 'A': "'a set", 'B': "'a set"},
      'prop': 'sigma_algebra F ⟶ A ∈ F ⟶ B ∈ F ⟶ diff A B ∈ F'}),
    ('measure_sigma_diff', {'name': 'measure_on_sub',
      'ty': 'thm',
      'vars': {'M': "'a set set", 'F': "'a set set", 'D': "'a set set", 'm': "'a set ⇒ real"},
      'prop': ['measure_on M D m ', '⟶ sigma_algebra F ⟶ (∀A. A ∈ F ⟶ A ∈ M) ⟶ measure_on F (F ∩ D) m']}),
    ('measure_on_sub', {'name': 'measure_simple_sub',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'E': "'a set set",
               'm': "'a set ⇒ real",
               'Z': "'a ⇒ real",
               's': 'real'},
      'prop': 'simple_var E m Z s ⟶ (∀A. A ∈ E ⟶ A ∈ D) ⟶ simple_var D m Z s'}),
    ('measure_simple_sub', {'name': 'measure_simple_support',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Z': "'a ⇒ real", 's': 'real'},
      'prop': 'is_measure D m ⟶ simple_var D m Z s ⟶ (∃E. E ∈ D ∧ (∀w. ¬(w ∈ E) ⟶ Z w = 0))'}),
    ('measure_simple_support', {'name': 'measure_simple_restrict',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Z': "'a ⇒ real", 's': 'real', 'G': "'a set"},
      'prop': ['is_measure D m ',
               '⟶ simple_var D m Z s ',
               '   ⟶ G ∈ D ⟶ (∃t. simple_var D m (λw. if w ∈ G then Z w else 0) t)']}),
    ('measure_simple_restrict', {'name': 'measure_le_all',
      'ty': 'thm',
      'vars': {'x': 'real', 'y': 'real', 'c': 'real'},
      'prop': '0 ≤ c ⟶ (∀d. 0 < d ⟶ x ≤ y + d * c) ⟶ x ≤ y'}),
    ('measure_le_all', {'name': 'measure_simple_le_sub',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'E': "'a set set",
               'm': "'a set ⇒ real",
               'Z': "'a ⇒ real",
               'U': "'a ⇒ real",
               's': 'real',
               'q': 'real'},
      'prop': ['is_measure D m ',
               '⟶ is_measure E m ',
               '   ⟶ (∀A. A ∈ E ⟶ A ∈ D) ',
               '      ⟶ simple_var D m Z s ',
               '         ⟶ (∀w. Z w ≤ U w) ',
               '            ⟶ (∀w. 0 ≤ U w) ⟶ (∀c. 0 < c ⟶ {w. c ≤ U w} ∈ E) ⟶ expect_pos E m U q ⟶ s ≤ '
               'q']}),
    ('measure_simple_le_sub', {'name': 'measure_expect_pos_sub',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'E': "'a set set",
               'm': "'a set ⇒ real",
               'U': "'a ⇒ real",
               'p': 'real'},
      'prop': ['is_measure D m ',
               '⟶ is_measure E m ',
               '   ⟶ (∀A. A ∈ E ⟶ A ∈ D) ',
               '      ⟶ (∀w. 0 ≤ U w) ',
               '         ⟶ (∀c. 0 < c ⟶ {w. c ≤ U w} ∈ E) ⟶ expect_pos D m U p ⟷ expect_pos E m U p']}),
    ('measure_expect_pos_sub', {'name': 'has_integral_on_sub',
      'ty': 'thm',
      'vars': {'M': "'a set set",
               'F': "'a set set",
               'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'r': 'real'},
      'prop': ['measure_on M D m ',
               '⟶ sigma_algebra F ',
               '   ⟶ (∀A. A ∈ F ⟶ A ∈ M) ',
               '      ⟶ random_var F X ⟶ has_integral_on M D m X r ⟷ has_integral_on F (F ∩ D) m X r']}),
    ('has_integral_on_sub', {'name': 'measure_coarse_example',
      'ty': 'thm',
      'vars': {'c': 'real'},
      'prop': ['is_measure ({A::real set. A = ∅}) (λA. 0) ∧ ',
               'measurable_sets ({A::real set. A = ∅}) = univ ∧ ',
               'measure_on borel_reals ({A. A = ∅}) (λA. 0)']}),
    ('measure_coarse_example', {'name': 'lint_nonneg_pos',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'X': "'a ⇒ real", 'r': 'real'},
      'prop': 'has_lebesgue_integral D m X r ⟶ (∀w. 0 ≤ X w) ⟶ expect_pos D m X r'}),
    ('lint_nonneg_pos', {'name': 'measure_increasing_union',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'T': "nat ⇒ 'a set", 'b': 'real'},
      'prop': ['is_measure D m ',
               '⟶ (∀n. T n ∈ D) ',
               '   ⟶ (∀n. ∀w. w ∈ T n ⟶ w ∈ T (Suc n)) ⟶ (∀n. m (T n) ≤ b) ⟶ {w. ∃n. w ∈ T n} ∈ D']}),
    ('measure_increasing_union', {'name': 'lebesgue_integral_monotone_pos',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "nat ⇒ 'a ⇒ real",
               'Y': "'a ⇒ real",
               'p': 'nat ⇒ real',
               'r': 'real'},
      'prop': ['(∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '⟶ (∀n. ∀w. 0 ≤ X n w) ',
               '   ⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ',
               '      ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ seq_lim p r ⟶ has_lebesgue_integral D m Y r']}),
    ('lebesgue_integral_monotone_pos', {'name': 'lebesgue_integral_monotone',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "nat ⇒ 'a ⇒ real",
               'Y': "'a ⇒ real",
               'p': 'nat ⇒ real',
               'r': 'real'},
      'prop': ['(∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '⟶ (∀n. ∀w. X n w ≤ X (Suc n) w) ',
               '   ⟶ (∀w. seq_lim (λn. X n w) (Y w)) ⟶ seq_lim p r ⟶ has_lebesgue_integral D m Y r']}),
    ('lebesgue_integral_monotone', {'name': 'lebesgue_integral_sub',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "'a ⇒ real",
               'Y': "'a ⇒ real",
               'r': 'real',
               's': 'real'},
      'prop': ['has_lebesgue_integral D m X r ',
               '⟶ has_lebesgue_integral D m Y s ',
               '   ⟶ has_lebesgue_integral D m (λw. X w - Y w) (r - s)']}),
    ('lebesgue_integral_sub', {'name': 'measure_measurable_subset',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'A': "'a set", 'B': "'a set"},
      'prop': 'A ∈ measurable_sets D ⟶ B ∈ D ⟶ (∀w. w ∈ A ⟶ w ∈ B) ⟶ A ∈ D'}),
    ('measure_measurable_subset', {'name': 'lebesgue_integral_dominated',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'Y': "'a ⇒ real", 'Z': "'a ⇒ real", 'q': 'real'},
      'prop': ['has_lebesgue_integral D m Y q ',
               '⟶ random_var (measurable_sets D) Z ',
               '   ⟶ (∀w. -(Y w) ≤ Z w) ⟶ (∀w. Z w ≤ Y w) ⟶ (∃p. has_lebesgue_integral D m Z p)']}),
    ('lebesgue_integral_dominated', {'name': 'lebesgue_integral_dominated_convergence',
      'ty': 'thm',
      'vars': {'D': "'a set set",
               'm': "'a set ⇒ real",
               'X': "nat ⇒ 'a ⇒ real",
               'p': 'nat ⇒ real',
               'Y': "'a ⇒ real",
               'q': 'real',
               'Z': "'a ⇒ real"},
      'prop': ['(∀n. has_lebesgue_integral D m (X n) (p n)) ',
               '⟶ has_lebesgue_integral D m Y q ',
               '   ⟶ (∀n. ∀w. abs (X n w) ≤ Y w) ',
               '      ⟶ (∀w. seq_lim (λn. X n w) (Z w)) ',
               '         ⟶ (∃z. has_lebesgue_integral D m Z z ∧ seq_lim p z)']}),
]
