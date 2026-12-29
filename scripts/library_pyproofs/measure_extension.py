"""Proofs of the ``measure_extension`` theorems. Outer measures, the extension theorem, Lebesgue-Stieltjes measures."""
# ruff: noqa

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, BoolType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
SET = TConst('set', TVar('a'))
register_domain('sets')(lambda _c, _e: Domain(SET))
register_domain('setseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('setsqs')(lambda _c, _e: Domain(TFun(NatType, TFun(NatType, SET))))
register_domain('realsets')(lambda _c, _e: Domain(TConst('set', RealType)))
register_domain('realsetseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', RealType))))
register_domain('realfuns')(lambda _c, _e: Domain(TFun(RealType, RealType)))
register_domain('realseqs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('natpreds')(lambda _c, _e: Domain(TFun(NatType, BoolType)))
register_domain('realsetfams')(lambda _c, _e: Domain(TConst('set', TConst('set', RealType))))
register_domain('setfams')(lambda _c, _e: Domain(TConst('set', SET)))


@theorem(theory='measure_extension')
def extend_outer_empty(H: Set[Set[a]], u: "'a set ⇒ real"):
    h = given(is_outer_measure(H, u))
    show((Set[a]() in H) & (u(Set[a]()) == 0))
    d = L.is_outer_measure_def(h)
    return L.conjI(L.conjD1(d), L.conjD1(L.conjD2(d)))


@theorem(theory='measure_extension')
def extend_outer_nonneg(H: Set[Set[a]], u: "'a set ⇒ real", A: Set[a]):
    h, hA = given(is_outer_measure(H, u), A in H)
    show(0 <= u(A))
    d = L.is_outer_measure_def(h)
    d3 = L.conjD1(L.conjD2(L.conjD2(d)))
    return by(d3, hA)


@theorem(theory='measure_extension')
def extend_outer_sub(H: Set[Set[a]], u: "'a set ⇒ real", A: Set[a], B: Set[a]):
    h, s, hB = given(is_outer_measure(H, u), all(implies(w in A, w in B) for w in a), B in H)
    show((A in H) & (u(A) <= u(B)))
    d = L.is_outer_measure_def(h)
    d4 = L.conjD1(L.conjD2(L.conjD2(L.conjD2(d))))
    sub: A <= B = L.subsetI(s)
    k = d4(A, B)
    return by(k, sub, hB)


@theorem(theory='measure_extension')
def extend_outer_count(H: Set[Set[a]], u: "'a set ⇒ real", S: Fn[nat, Set[a]], C: Set[a], b: real):
    h, hS, bd, c = given(is_outer_measure(H, u), all(S(n) in H for n in nat), all(psum(lambda n: u(S(n)), k) <= b for k in nat), all((w in C) == any(w in S(n) for n in nat) for w in a))
    show((C in H) & (u(C) <= b))
    d = L.is_outer_measure_def(h)
    d5 = L.conjD2(L.conjD2(L.conjD2(L.conjD2(d))))
    k = d5(S, b, hS, bd)
    for w in a:
        c1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
        c2: (w in C) == any(w in S(n) for n in nat) = c
        e: (w in {w for w in a if any(w in S(n) for n in nat)}) == (w in C) = by(auto, c1, c2)
    q: {w for w in a if any(w in S(n) for n in nat)} == C = L.member_ext(e)
    return by(q, k)


@theorem(theory='measure_extension')
def extend_outer_two(H: Set[Set[a]], u: "'a set ⇒ real", A: Set[a], B: Set[a], C: Set[a]):
    h, hA, hB, c = given(is_outer_measure(H, u), A in H, B in H, all((w in C) == ((w in A) | (w in B)) for w in a))
    show((C in H) & (u(C) <= u(A) + u(B)))
    S, hS = choose(L.measure_seq_exists(A, B))
    s0 = L.conjD1(L.conjD1(hS))
    s1 = L.conjD2(L.conjD1(hS))
    s2 = L.conjD2(hS)
    e0 = L.conjD1(extend_outer_empty(h))
    e1 = L.conjD2(extend_outer_empty(h))
    pa: 0 <= u(A) = extend_outer_nonneg(h, hA)
    pb: 0 <= u(B) = extend_outer_nonneg(h, hB)
    for n in nat:
        cn: (n == 0) | (n == 1) | (2 <= n) = L.measure_nat_two
        if n == 0:
            z0: n == 0
            i0: S(n) in H = by(z0, s0, hA)
        elif n == 1:
            z1: n == 1
            i0: S(n) in H = by(z1, s1, hB)
        else:
            g: 2 <= n = auto
            sn: S(n) == Set[a]() = by(s2, g)
            i0: S(n) in H = by(sn, e0)
        i1: 0 <= u(S(n)) = extend_outer_nonneg(h, i0)
        if 2 <= n:
            g: 2 <= n
            sn: S(n) == Set[a]() = by(s2, g)
            i2: u(S(n)) == 0 = by(sn, e1)
        q3: psum(lambda n: u(S(n)), Suc(n)) == psum(lambda n: u(S(n)), n) + u(S(n)) = L.psum_def_2
        q4: psum(lambda n: u(S(n)), n) <= psum(lambda n: u(S(n)), Suc(n)) = linarith(i1, q3)
    m0: u(S(0)) == u(A) == u(A) = by(s0, L.eq_refl)
    m1: u(S(1)) == u(B) == u(B) = by(s1, L.eq_refl)
    for n in nat:
        if 2 <= n:
            g: 2 <= n
            t0: psum(lambda n: u(S(n)), n) == u(S(0)) + u(S(1)) = L.psum_two(i2, g)
            t: psum(lambda n: u(S(n)), n) == u(A) + u(B) = linarith(t0, m0, m1)
    for n in nat:
        g: 2 <= n + 2 = linarith
        t1: psum(lambda n: u(S(n)), n + 2) == u(A) + u(B) = by(t, g)
        t2: psum(lambda n: u(S(n)), n) <= psum(lambda n: u(S(n)), n + 2) = L.increasing_steps(q4)
        bd: psum(lambda n: u(S(n)), n) <= u(A) + u(B) = linarith(t1, t2)
    for w in a:
        em: ~(w in Set[a]()) = L.member_empty
        if any(w in S(n) for n in nat):
            ex: any(w in S(n) for n in nat)
            n, hn = choose(ex)
            cn: (n == 0) | (n == 1) | (2 <= n) = L.measure_nat_two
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
                y: (w in A) | (w in B) = by(auto, x0, em)
        if w in A:
            y0: w in A
            y1: w in S(0) = by(s0, y0)
            za: any(w in S(n) for n in nat) = by(y1, witness=0)
        if w in B:
            y0: w in B
            y1: w in S(1) = by(s1, y0)
            zb: any(w in S(n) for n in nat) = by(y1, witness=1)
        c2: (w in C) == ((w in A) | (w in B)) = c
        e: (w in C) == any(w in S(n) for n in nat) = by(auto, c2, y, za, zb)
    return extend_outer_count(h, i0, bd, e)


@theorem(theory='measure_extension')
def extend_car_member(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a]):
    show((E in caratheodory_sets(H, u)) == all(implies(A in H, u(A) == u(A & E) + u(diff(A, E))) for A in sets))
    d: caratheodory_sets(H, u) == {E for E in sets if all(implies(A in H, u(A) == u(A & E) + u(diff(A, E))) for A in sets)} = L.caratheodory_sets_def
    m: (E in {E for E in sets if all(implies(A in H, u(A) == u(A & E) + u(diff(A, E))) for A in sets)}) == all(implies(A in H, u(A) == u(A & E) + u(diff(A, E))) for A in sets) = L.member_collect
    return by(d, m)


@theorem(theory='measure_extension')
def extend_car_cut(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a], A: Set[a]):
    hE, hA = given(E in caratheodory_sets(H, u), A in H)
    show(u(A) == u(A & E) + u(diff(A, E)))
    m = extend_car_member(H=H, u=u, E=E)
    k: all(implies(A in H, u(A) == u(A & E) + u(diff(A, E))) for A in sets) = by(auto, m, hE)
    return by(k, hA)


@theorem(theory='measure_extension')
def extend_car_pieces(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a], A: Set[a]):
    h, hA = given(is_outer_measure(H, u), A in H)
    show(((A & E) in H) & (diff(A, E) in H) & (u(A) <= u(A & E) + u(diff(A, E))))
    for w in a:
        e1: (w in A & E) == ((w in A) & (w in E)) = L.member_inter_iff
        e2: (w in diff(A, E)) == ((w in A) & ~(w in E)) = L.member_diff
        s1: implies(w in A & E, w in A) = by(auto, e1)
        s2: implies(w in diff(A, E), w in A) = by(auto, e2)
        c: (w in A) == ((w in A & E) | (w in diff(A, E))) = by(auto, e1, e2)
    k1 = extend_outer_sub(h, s1, hA)
    k2 = extend_outer_sub(h, s2, hA)
    k3 = extend_outer_two(h, L.conjD1(k1), L.conjD1(k2), c)
    return L.conjI(L.conjI(L.conjD1(k1), L.conjD1(k2)), L.conjD2(k3))


@theorem(theory='measure_extension')
def extend_car_intro(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a]):
    h, le = given(is_outer_measure(H, u), all(implies(A in H, u(A & E) + u(diff(A, E)) <= u(A)) for A in sets))
    show(E in caratheodory_sets(H, u))
    for A in sets:
        if A in H:
            hA: A in H
            k = extend_car_pieces(h, hA, E=E)
            l1: u(A & E) + u(diff(A, E)) <= u(A) = by(le, hA)
            e: u(A) == u(A & E) + u(diff(A, E)) = linarith(l1, L.conjD2(k))
    m = extend_car_member(H=H, u=u, E=E)
    return by(auto, m, e)


@theorem(theory='measure_extension')
def extend_car_compl(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a], F: Set[a]):
    h, hE, c = given(is_outer_measure(H, u), E in caratheodory_sets(H, u), all((w in F) == (~(w in E)) for w in a))
    show(F in caratheodory_sets(H, u))
    for A in sets:
        if A in H:
            hA: A in H
            k = extend_car_cut(hE, hA)
            for w in a:
                c1: (w in F) == (~(w in E)) = c
                e1: (w in A & F) == ((w in A) & (w in F)) = L.member_inter_iff
                e2: (w in diff(A, F)) == ((w in A) & ~(w in F)) = L.member_diff
                e3: (w in A & E) == ((w in A) & (w in E)) = L.member_inter_iff
                e4: (w in diff(A, E)) == ((w in A) & ~(w in E)) = L.member_diff
                x: (w in A & F) == (w in diff(A, E)) = by(auto, c1, e1, e4)
                y: (w in diff(A, F)) == (w in A & E) = by(auto, c1, e2, e3)
            q1: A & F == diff(A, E) = L.member_ext(x)
            q2: diff(A, F) == A & E = L.member_ext(y)
            r1: u(A & F) == u(diff(A, E)) == u(diff(A, E)) = by(q1, L.eq_refl)
            r2: u(diff(A, F)) == u(A & E) == u(A & E) = by(q2, L.eq_refl)
            le: u(A & F) + u(diff(A, F)) <= u(A) = linarith(k, r1, r2)
    return extend_car_intro(h, le)


@theorem(theory='measure_extension')
def extend_car_union(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a], F: Set[a], G: Set[a]):
    h, hE, hF, c = given(is_outer_measure(H, u), E in caratheodory_sets(H, u), F in caratheodory_sets(H, u), all((w in G) == ((w in E) | (w in F)) for w in a))
    show(G in caratheodory_sets(H, u))
    for A in sets:
        if A in H:
            hA: A in H
            p = extend_car_pieces(h, hA, E=E)
            h1: A & E in H = L.conjD1(L.conjD1(p))
            h2: diff(A, E) in H = L.conjD2(L.conjD1(p))
            k1 = extend_car_cut(hE, hA)
            k2 = extend_car_cut(hF, h2)
            p2 = extend_car_pieces(h, h2, E=F)
            h3: diff(A, E) & F in H = L.conjD1(L.conjD1(p2))
            for w in a:
                c1: (w in G) == ((w in E) | (w in F)) = c
                e1: (w in A & G) == ((w in A) & (w in G)) = L.member_inter_iff
                e2: (w in diff(A, G)) == ((w in A) & ~(w in G)) = L.member_diff
                e3: (w in A & E) == ((w in A) & (w in E)) = L.member_inter_iff
                e4: (w in diff(A, E)) == ((w in A) & ~(w in E)) = L.member_diff
                e5: (w in diff(A, E) & F) == ((w in diff(A, E)) & (w in F)) = L.member_inter_iff
                e6: (w in diff(diff(A, E), F)) == ((w in diff(A, E)) & ~(w in F)) = L.member_diff
                x: (w in A & G) == ((w in A & E) | (w in diff(A, E) & F)) = by(auto, c1, e1, e3, e4, e5)
                y: (w in diff(A, G)) == (w in diff(diff(A, E), F)) = by(auto, c1, e2, e4, e6)
            q: diff(A, G) == diff(diff(A, E), F) = L.member_ext(y)
            r1: u(diff(A, G)) == u(diff(diff(A, E), F)) == u(diff(diff(A, E), F)) = by(q, L.eq_refl)
            t = extend_outer_two(h, h1, h3, x)
            le: u(A & G) + u(diff(A, G)) <= u(A) = linarith(L.conjD2(t), r1, k1, k2)
    return extend_car_intro(h, le)


@theorem(theory='measure_extension')
def extend_car_univ(H: Set[Set[a]], u: "'a set ⇒ real"):
    h = given(is_outer_measure(H, u))
    show(Set[a].univ in caratheodory_sets(H, u))
    for A in sets:
        if A in H:
            hA: A in H
            for w in a:
                uv: w in Set[a].univ = L.member_univ
                e1: (w in A & Set[a].univ) == ((w in A) & (w in Set[a].univ)) = L.member_inter_iff
                e2: (w in diff(A, Set[a].univ)) == ((w in A) & ~(w in Set[a].univ)) = L.member_diff
                em: ~(w in Set[a]()) = L.member_empty
                x: (w in A & Set[a].univ) == (w in A) = by(auto, e1, uv)
                y: (w in diff(A, Set[a].univ)) == (w in Set[a]()) = by(auto, e2, uv, em)
            q1: A & Set[a].univ == A = L.member_ext(x)
            q2: diff(A, Set[a].univ) == Set[a]() = L.member_ext(y)
            r1: u(A & Set[a].univ) == u(A) == u(A) = by(q1, L.eq_refl)
            r2: u(diff(A, Set[a].univ)) == u(Set[a]()) == u(Set[a]()) = by(q2, L.eq_refl)
            le: u(A & Set[a].univ) + u(diff(A, Set[a].univ)) <= u(A) = linarith(r1, r2, L.conjD2(extend_outer_empty(h)))
    return extend_car_intro(h, le)


@theorem(theory='measure_extension')
def extend_car_empty(H: Set[Set[a]], u: "'a set ⇒ real"):
    h = given(is_outer_measure(H, u))
    show(Set[a]() in caratheodory_sets(H, u))
    for w in a:
        uv: w in Set[a].univ = L.member_univ
        em: ~(w in Set[a]()) = L.member_empty
        c: (w in Set[a]()) == (~(w in Set[a].univ)) = by(auto, uv, em)
    return extend_car_compl(h, extend_car_univ(h), c)


@theorem(theory='measure_extension')
def extend_car_inter(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a], F: Set[a], G: Set[a]):
    h, hE, hF, c = given(is_outer_measure(H, u), E in caratheodory_sets(H, u), F in caratheodory_sets(H, u), all((w in G) == ((w in E) & (w in F)) for w in a))
    show(G in caratheodory_sets(H, u))
    for w in a:
        x1: (w in {w for w in a if ~(w in E)}) == (~(w in E)) = L.member_collect
        x2: (w in {w for w in a if ~(w in F)}) == (~(w in F)) = L.member_collect
        x3: (w in {w for w in a if ~(w in E) | ~(w in F)}) == (~(w in E) | ~(w in F)) = L.member_collect
        c3: (w in {w for w in a if ~(w in E) | ~(w in F)}) == ((w in {w for w in a if ~(w in E)}) | (w in {w for w in a if ~(w in F)})) = by(auto, x1, x2, x3)
        c4: (w in G) == ((w in E) & (w in F)) = c
        c5: (w in G) == (~(w in {w for w in a if ~(w in E) | ~(w in F)})) = by(auto, x3, c4)
    n1 = extend_car_compl(h, hE, x1)
    n2 = extend_car_compl(h, hF, x2)
    n3 = extend_car_union(h, n1, n2, c3)
    return extend_car_compl(h, n3, c5)


@theorem(theory='measure_extension')
def extend_car_diff(H: Set[Set[a]], u: "'a set ⇒ real", E: Set[a], F: Set[a], G: Set[a]):
    h, hE, hF, c = given(is_outer_measure(H, u), E in caratheodory_sets(H, u), F in caratheodory_sets(H, u), all((w in G) == ((w in E) & ~(w in F)) for w in a))
    show(G in caratheodory_sets(H, u))
    for w in a:
        x1: (w in {w for w in a if ~(w in F)}) == (~(w in F)) = L.member_collect
        c1: (w in G) == ((w in E) & ~(w in F)) = c
        c2: (w in G) == ((w in E) & (w in {w for w in a if ~(w in F)})) = by(auto, c1, x1)
    n = extend_car_compl(h, hF, x1)
    return extend_car_inter(h, hE, n, c2)


@theorem(theory='measure_extension')
def extend_car_finite(H: Set[Set[a]], u: "'a set ⇒ real", S: Fn[nat, Set[a]], n: nat):
    h, hS, dj = given(is_outer_measure(H, u), all(S(k) in caratheodory_sets(H, u) for k in nat), all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a))
    show(({w for w in a if any((k < n) & (w in S(k)) for k in nat)} in caratheodory_sets(H, u)) & all(implies(A in H, u(A & {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == psum(lambda k: u(A & S(k)), n)) for A in sets))
    match n:
        case 0:
            for w in a:
                e1: (w in {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == any((k < 0) & (w in S(k)) for k in nat) = L.member_collect
                if any((k < 0) & (w in S(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (w in S(k)) for k in nat))
                    b: False = linarith(L.conjD1(hk))
                e2: ~(w in Set[a]()) = L.member_empty
                e: (w in {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == (w in Set[a]()) = by(auto, e1, e2, b)
            q: {w for w in a if any((k < 0) & (w in S(k)) for k in nat)} == Set[a]() = L.member_ext(e)
            c0 = extend_car_empty(h)
            c1: {w for w in a if any((k < 0) & (w in S(k)) for k in nat)} in caratheodory_sets(H, u) = by(q, c0)
            for A in sets:
                if A in H:
                    for w in a:
                        f1: (w in A & Set[a]()) == ((w in A) & (w in Set[a]())) = L.member_inter_iff
                        f2: ~(w in Set[a]()) = L.member_empty
                        f3: (w in A & Set[a]()) == (w in Set[a]()) = by(auto, f1, f2)
                    qa: A & Set[a]() == Set[a]() = L.member_ext(f3)
                    q3: A & {w for w in a if any((k < 0) & (w in S(k)) for k in nat)} == Set[a]() = by(q, qa)
                    r1: u(A & {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == u(Set[a]()) == u(Set[a]()) = by(q3, L.eq_refl)
                    p: psum(lambda k: u(A & S(k)), 0) == 0 = L.psum_def_1
                    v: u(A & {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == psum(lambda k: u(A & S(k)), 0) = linarith(r1, p, L.conjD2(extend_outer_empty(h)))
            return L.conjI(c1, v)
        case Suc(j):
            ih = extend_car_finite(H, u, S, j)
            i1 = L.conjD1(ih)
            i2 = L.conjD2(ih)
            sj: S(j) in caratheodory_sets(H, u) = hS
            for w in a:
                e1: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == any((k < Suc(j)) & (w in S(k)) for k in nat) = L.member_collect
                e2: (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
                e3: any((k < Suc(j)) & (w in S(k)) for k in nat) == (any((k < j) & (w in S(k)) for k in nat) | (w in S(j))) = L.measure_ex_below_step(Q=lambda k: w in S(k))
                e: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) | (w in S(j))) = by(auto, e1, e2, e3)
            c1 = extend_car_union(h, i1, sj, e)
            for A in sets:
                if A in H:
                    hA: A in H
                    p = extend_car_pieces(h, hA, E={w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)})
                    h1: A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)} in H = L.conjD1(L.conjD1(p))
                    cut = extend_car_cut(sj, h1)
                    for w in a:
                        g1: (w in A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in A) & (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)})) = L.member_inter_iff
                        g2: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) | (w in S(j))) = e
                        g3: (w in A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)} & S(j)) == ((w in A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) & (w in S(j))) = L.member_inter_iff
                        g4: (w in diff(A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}, S(j))) == ((w in A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) & ~(w in S(j))) = L.member_diff
                        g5: (w in A & S(j)) == ((w in A) & (w in S(j))) = L.member_inter_iff
                        g6: (w in A & {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == ((w in A) & (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)})) = L.member_inter_iff
                        g7: (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
                        if (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) & (w in S(j)):
                            bo: (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) & (w in S(j))
                            z: any((k < j) & (w in S(k)) for k in nat) = by(auto, bo, g7)
                            k, hk = choose(z)
                            lt: k < j = L.conjD1(hk)
                            sk: w in S(k) = L.conjD2(hk)
                            sj2: w in S(j) = L.conjD2(bo)
                            ap = dj(k, j, w)
                            eq: k == j = by(ap, sk, sj2)
                            bad: False = linarith(lt, eq)
                        x: (w in A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)} & S(j)) == (w in A & S(j)) = by(auto, g1, g2, g3, g5)
                        y: (w in diff(A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}, S(j))) == (w in A & {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) = by(auto, g1, g2, g4, g6, bad)
                    q1: A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)} & S(j) == A & S(j) = L.member_ext(x)
                    q2: diff(A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}, S(j)) == A & {w for w in a if any((k < j) & (w in S(k)) for k in nat)} = L.member_ext(y)
                    r1: u(A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)} & S(j)) == u(A & S(j)) == u(A & S(j)) = by(q1, L.eq_refl)
                    r2: u(diff(A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}, S(j))) == u(A & {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == u(A & {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) = by(q2, L.eq_refl)
                    ie: u(A & {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == psum(lambda k: u(A & S(k)), j) = by(i2, hA)
                    pp: psum(lambda k: u(A & S(k)), Suc(j)) == psum(lambda k: u(A & S(k)), j) + u(A & S(j)) = L.psum_def_2
                    v: u(A & {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == psum(lambda k: u(A & S(k)), Suc(j)) = linarith(cut, r1, r2, ie, pp)
            f = L.conjI(c1, v)
            sk: Suc(j) == j + 1 = linarith
            return by(sk, f)


@theorem(theory='measure_extension')
def extend_car_below(H: Set[Set[a]], u: "'a set ⇒ real", S: Fn[nat, Set[a]], n: nat):
    h, hS = given(is_outer_measure(H, u), all(S(k) in caratheodory_sets(H, u) for k in nat))
    show({w for w in a if any((k < n) & (w in S(k)) for k in nat)} in caratheodory_sets(H, u))
    match n:
        case 0:
            for w in a:
                e1: (w in {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == any((k < 0) & (w in S(k)) for k in nat) = L.member_collect
                if any((k < 0) & (w in S(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (w in S(k)) for k in nat))
                    b: False = linarith(L.conjD1(hk))
                e2: ~(w in Set[a]()) = L.member_empty
                e: (w in {w for w in a if any((k < 0) & (w in S(k)) for k in nat)}) == (w in Set[a]()) = by(auto, e1, e2, b)
            q: {w for w in a if any((k < 0) & (w in S(k)) for k in nat)} == Set[a]() = L.member_ext(e)
            c0 = extend_car_empty(h)
            return by(q, c0)
        case Suc(j):
            ih = extend_car_below(H, u, S, j)
            sj: S(j) in caratheodory_sets(H, u) = hS
            for w in a:
                e1: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == any((k < Suc(j)) & (w in S(k)) for k in nat) = L.member_collect
                e2: (w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
                e3: any((k < Suc(j)) & (w in S(k)) for k in nat) == (any((k < j) & (w in S(k)) for k in nat) | (w in S(j))) = L.measure_ex_below_step(Q=lambda k: w in S(k))
                e: (w in {w for w in a if any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in {w for w in a if any((k < j) & (w in S(k)) for k in nat)}) | (w in S(j))) = by(auto, e1, e2, e3)
            f = extend_car_union(h, ih, sj, e)
            sk: Suc(j) == j + 1 = linarith
            return by(sk, f)


@theorem(theory='measure_extension')
def extend_car_disjoint(H: Set[Set[a]], u: "'a set ⇒ real", S: Fn[nat, Set[a]], C: Set[a]):
    h, hS, dj, c = given(is_outer_measure(H, u), all(S(k) in caratheodory_sets(H, u) for k in nat), all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), all((w in C) == any(w in S(n) for n in nat) for w in a))
    show(C in caratheodory_sets(H, u))
    for A in sets:
        if A in H:
            hA: A in H
            p = extend_car_pieces(h, hA, E=C)
            h1: A & C in H = L.conjD1(L.conjD1(p))
            h2: diff(A, C) in H = L.conjD2(L.conjD1(p))
            for n in nat:
                q = extend_car_finite(h, hS, dj, n=n)
                q1: {w for w in a if any((k < n) & (w in S(k)) for k in nat)} in caratheodory_sets(H, u) = L.conjD1(q)
                q2 = L.conjD2(q)
                qa: u(A & {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == psum(lambda k: u(A & S(k)), n) = by(q2, hA)
                cut = extend_car_cut(q1, hA)
                for w in a:
                    c1: (w in C) == any(w in S(n) for n in nat) = c
                    e1: (w in diff(A, C)) == ((w in A) & ~(w in C)) = L.member_diff
                    e2: (w in diff(A, {w for w in a if any((k < n) & (w in S(k)) for k in nat)})) == ((w in A) & ~(w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)})) = L.member_diff
                    e3: (w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
                    if any((k < n) & (w in S(k)) for k in nat):
                        k, hk = choose(any((k < n) & (w in S(k)) for k in nat))
                        ek: any(w in S(n) for n in nat) = by(L.conjD2(hk), witness=k)
                    sub: implies(w in diff(A, C), w in diff(A, {w for w in a if any((k < n) & (w in S(k)) for k in nat)})) = by(auto, c1, e1, e2, e3, ek)
                p3 = extend_car_pieces(h, hA, E={w for w in a if any((k < n) & (w in S(k)) for k in nat)})
                mono = extend_outer_sub(h, sub, L.conjD2(L.conjD1(p3)))
                le: psum(lambda k: u(A & S(k)), n) <= u(A) - u(diff(A, C)) = linarith(cut, qa, L.conjD2(mono))
                mem: A & S(n) in H = L.conjD1(L.conjD1(extend_car_pieces(h, hA, E=S(n))))
            for w in a:
                c1: (w in C) == any(w in S(n) for n in nat) = c
                i0: (w in A & C) == ((w in A) & (w in C)) = L.member_inter_iff
                for n in nat:
                    i1: (w in A & S(n)) == ((w in A) & (w in S(n))) = L.member_inter_iff
                i2: any(w in A & S(n) for n in nat) == ((w in A) & any(w in S(n) for n in nat)) = by(blast, i1)
                cov: (w in A & C) == any(w in A & S(n) for n in nat) = by(auto, c1, i0, i2)
            sum = extend_outer_count(h, mem, le, cov, S=lambda n: A & S(n))
            tot: u(A & C) + u(diff(A, C)) <= u(A) = linarith(L.conjD2(sum))
    return extend_car_intro(h, tot)


@theorem(theory='measure_extension')
def extend_car_countable(H: Set[Set[a]], u: "'a set ⇒ real", S: Fn[nat, Set[a]], C: Set[a]):
    h, hS, c = given(is_outer_measure(H, u), all(S(k) in caratheodory_sets(H, u) for k in nat), all((w in C) == any(w in S(n) for n in nat) for w in a))
    show(C in caratheodory_sets(H, u))

    def U(n: nat):
        return {w for w in a if any((k < n) & (w in S(k)) for k in nat)}

    for n in nat:
        sn: S(n) in caratheodory_sets(H, u) = hS
        un: U(n) in caratheodory_sets(H, u) = extend_car_below(h, hS, n=n)
        for w in a:
            d1: (w in diff(S(n), U(n))) == ((w in S(n)) & ~(w in U(n))) = L.member_diff
        dn: diff(S(n), U(n)) in caratheodory_sets(H, u) = extend_car_diff(h, sn, un, d1)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in diff(S(i), U(i))) & (w in diff(S(j), U(j))):
                    x: (w in diff(S(i), U(i))) & (w in diff(S(j), U(j)))
                    y1: ~(i < j) = L.measure_new_apart(L.conjD1(x), L.conjD2(x))
                    y2: ~(j < i) = L.measure_new_apart(L.conjD2(x), L.conjD1(x))
                    ap: i == j = linarith(y1, y2)
    for w in a:
        c1: (w in C) == any(w in S(n) for n in nat) = c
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
        e: (w in C) == any(w in diff(S(n), U(n)) for n in nat) = by(auto, c1, p1, p2)
    return extend_car_disjoint(h, dn, ap, e, S=lambda n: diff(S(n), U(n)))


@theorem(theory='measure_extension')
def extend_car_complete(H: Set[Set[a]], u: "'a set ⇒ real", A: Set[a]):
    h, hA, z = given(is_outer_measure(H, u), A in H, u(A) == 0)
    show(A in caratheodory_sets(H, u))
    for B in sets:
        if B in H:
            hB: B in H
            p = extend_car_pieces(h, hB, E=A)
            for w in a:
                e1: (w in B & A) == ((w in B) & (w in A)) = L.member_inter_iff
                e2: (w in diff(B, A)) == ((w in B) & ~(w in A)) = L.member_diff
                s1: implies(w in B & A, w in A) = by(auto, e1)
                s2: implies(w in diff(B, A), w in B) = by(auto, e2)
            k1 = extend_outer_sub(h, s1, hA)
            k2 = extend_outer_sub(h, s2, hB)
            le: u(B & A) + u(diff(B, A)) <= u(B) = linarith(L.conjD2(k1), L.conjD2(k2), z)
    return extend_car_intro(h, le)


@theorem(theory='measure_extension')
def extend_car_sigma(H: Set[Set[a]], u: "'a set ⇒ real"):
    h = given(is_outer_measure(H, u))
    show(sigma_algebra(caratheodory_sets(H, u)))
    for w in a:
        t1: (w in {w for w in a if True}) == True = L.member_collect
        uv: w in Set[a].univ = L.member_univ
        t2: (w in Set[a].univ) == (w in {w for w in a if True}) = by(auto, t1, uv)
    q: Set[a].univ == {w for w in a if True} = L.member_ext(t2)
    v0 = extend_car_univ(h)
    v: {w for w in a if True} in caratheodory_sets(H, u) = by(q, v0)
    for A in sets:
        if A in caratheodory_sets(H, u):
            x: A in caratheodory_sets(H, u)
            for w in a:
                d1: (w in {w for w in a if ~(w in A)}) == (~(w in A)) = L.member_collect
            c: {w for w in a if ~(w in A)} in caratheodory_sets(H, u) = extend_car_compl(h, x, d1)
    for S in setseqs:
        if all(S(n) in caratheodory_sets(H, u) for n in nat):
            y: all(S(n) in caratheodory_sets(H, u) for n in nat)
            for w in a:
                z1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
            d: {w for w in a if any(w in S(n) for n in nat)} in caratheodory_sets(H, u) = extend_car_countable(h, y, z1)
    return L.sigma_algebraI(v, c, d)


@theorem(theory='measure_extension')
def extend_lim_increasing(v: Fn[nat, real], b: real):
    "An increasing sequence that stays below b and reaches every other upper bound has limit b."
    inc, ub, least = given(all(v(n) <= v(Suc(n)) for n in nat), all(v(n) <= b for n in nat), all(implies(all(v(n) <= c for n in nat), b <= c) for c in real))
    show(seq_lim(v, b))
    ex = L.seq_lim_increasing(inc, ub)
    l, hl = choose(ex)
    lim: seq_lim(v, l) = L.conjD1(hl)
    for n0 in nat:
        if ~(v(n0) <= l):
            no: ~(v(n0) <= l)
            pos: 0 < v(n0) - l = linarith(no)
            near: any(all(implies(N <= n, abs(v(n) - l) < v(n0) - l) for n in nat) for N in nat) = L.seq_lim_near(lim, pos)
            N, hN = choose(near)
            mono: v(n0) <= v(n0 + N) = L.increasing_steps(inc)
            ge: N <= n0 + N = linarith
            d: abs(v(n0 + N) - l) < v(n0) - l = by(hN, ge)
            bad: False = linarith(mono, d)
        all_le: v(n0) <= l = auto
    le: b <= l = by(least, all_le)
    eq: l == b = linarith(le, L.conjD2(hl))
    return by(eq, lim)


@theorem(theory='measure_extension')
def caratheodory_measure(H: Set[Set[a]], u: "'a set ⇒ real"):
    "Caratheodory: the measurable sets of an outer measure form a sigma algebra, the outer measure is a measure on those of finite outer measure, and sets of outer measure zero are measurable. Tao, Theorem 1.7.3."
    h = given(is_outer_measure(H, u))
    show(sigma_algebra(caratheodory_sets(H, u)) & measure_on(caratheodory_sets(H, u), H & caratheodory_sets(H, u), u) & all(implies((A in H) & (u(A) == 0), A in caratheodory_sets(H, u)) for A in sets))
    sg = extend_car_sigma(h)
    e0 = L.conjD1(extend_outer_empty(h))
    z0 = L.conjD2(extend_outer_empty(h))
    c0 = extend_car_empty(h)
    for A in sets:
        e1: (A in H & caratheodory_sets(H, u)) == ((A in H) & (A in caratheodory_sets(H, u))) = L.member_inter_iff
        if A in H & caratheodory_sets(H, u):
            x: A in H & caratheodory_sets(H, u)
            x1: A in H = by(auto, x, e1)
            nn: 0 <= u(A) = extend_outer_nonneg(h, x1)
    mt: Set[a]() in H & caratheodory_sets(H, u) = by(auto, L.member_inter_iff, e0, c0)
    for A in sets:
        for B in sets:
            e1: (A in H & caratheodory_sets(H, u)) == ((A in H) & (A in caratheodory_sets(H, u))) = L.member_inter_iff
            e2: (B in H & caratheodory_sets(H, u)) == ((B in H) & (B in caratheodory_sets(H, u))) = L.member_inter_iff
            e3: (diff(A, B) in H & caratheodory_sets(H, u)) == ((diff(A, B) in H) & (diff(A, B) in caratheodory_sets(H, u))) = L.member_inter_iff
            if (A in H & caratheodory_sets(H, u)) & (B in H & caratheodory_sets(H, u)):
                x: (A in H & caratheodory_sets(H, u)) & (B in H & caratheodory_sets(H, u))
                a1: (A in H) & (A in caratheodory_sets(H, u)) = by(auto, L.conjD1(x), e1)
                b1: (B in H) & (B in caratheodory_sets(H, u)) = by(auto, L.conjD2(x), e2)
                for w in a:
                    d1: (w in diff(A, B)) == ((w in A) & ~(w in B)) = L.member_diff
                    d2: implies(w in diff(A, B), w in A) = by(auto, d1)
                k = extend_outer_sub(h, d2, L.conjD1(a1))
                k2 = extend_car_diff(h, L.conjD2(a1), L.conjD2(b1), d1)
                df: diff(A, B) in H & caratheodory_sets(H, u) = by(auto, e3, L.conjD1(k), k2)
    for S in setseqs:
        if all(S(n) in H & caratheodory_sets(H, u) for n in nat):
            y: all(S(n) in H & caratheodory_sets(H, u) for n in nat)
            for n in nat:
                e1: (S(n) in H & caratheodory_sets(H, u)) == ((S(n) in H) & (S(n) in caratheodory_sets(H, u))) = L.member_inter_iff
                y1: (S(n) in H) & (S(n) in caratheodory_sets(H, u)) = by(auto, y, e1)
                yH: S(n) in H = L.conjD1(y1)
                yC: S(n) in caratheodory_sets(H, u) = L.conjD2(y1)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a):
                dj: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a)
                if any(all(psum(lambda n: u(S(n)), k) <= b for k in nat) for b in real):
                    bex: any(all(psum(lambda n: u(S(n)), k) <= b for k in nat) for b in real)
                    b, hb = choose(bex)

                    for w in a:
                        m1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                    cov = extend_outer_count(h, yH, hb, m1)
                    inH: {w for w in a if any(w in S(n) for n in nat)} in H = L.conjD1(cov)
                    inC: {w for w in a if any(w in S(n) for n in nat)} in caratheodory_sets(H, u) = extend_car_countable(h, yC, m1)
                    e1: ({w for w in a if any(w in S(n) for n in nat)} in H & caratheodory_sets(H, u)) == (({w for w in a if any(w in S(n) for n in nat)} in H) & ({w for w in a if any(w in S(n) for n in nat)} in caratheodory_sets(H, u))) = L.member_inter_iff
                    mem: {w for w in a if any(w in S(n) for n in nat)} in H & caratheodory_sets(H, u) = by(auto, e1, inH, inC)
                    for n in nat:
                        fin = extend_car_finite(h, yC, dj, n=n)
                        f2 = L.conjD2(fin)
                        pieces: u({w for w in a if any(w in S(n) for n in nat)} & {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == psum(lambda k: u({w for w in a if any(w in S(n) for n in nat)} & S(k)), n) = by(f2, inH)
                        for w in a:
                            g1: (w in {w for w in a if any(w in S(n) for n in nat)} & {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == ((w in {w for w in a if any(w in S(n) for n in nat)}) & (w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)})) = L.member_inter_iff
                            g2: (w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
                            g3: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = m1
                            if any((k < n) & (w in S(k)) for k in nat):
                                k, hk = choose(any((k < n) & (w in S(k)) for k in nat))
                                ex: any(w in S(n) for n in nat) = by(L.conjD2(hk), witness=k)
                            x: (w in {w for w in a if any(w in S(n) for n in nat)} & {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == (w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) = by(auto, g1, g2, g3, ex)
                            g4: implies(w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)}, w in {w for w in a if any(w in S(n) for n in nat)}) = by(auto, g2, g3, ex)
                        q: {w for w in a if any(w in S(n) for n in nat)} & {w for w in a if any((k < n) & (w in S(k)) for k in nat)} == {w for w in a if any((k < n) & (w in S(k)) for k in nat)} = L.member_ext(x)
                        for k in nat:
                            for w in a:
                                h1: (w in {w for w in a if any(w in S(n) for n in nat)} & S(k)) == ((w in {w for w in a if any(w in S(n) for n in nat)}) & (w in S(k))) = L.member_inter_iff
                                h2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = m1
                                if w in S(k):
                                    s: w in S(k)
                                    ex2: any(w in S(n) for n in nat) = by(s, witness=k)
                                h3: (w in {w for w in a if any(w in S(n) for n in nat)} & S(k)) == (w in S(k)) = by(auto, h1, h2, ex2)
                            h4: {w for w in a if any(w in S(n) for n in nat)} & S(k) == S(k) = L.member_ext(h3)
                            h5: u({w for w in a if any(w in S(n) for n in nat)} & S(k)) == u(S(k)) == u(S(k)) = by(h4, L.eq_refl)
                        cg: psum(lambda k: u({w for w in a if any(w in S(n) for n in nat)} & S(k)), n) == psum(lambda k: u(S(k)), n) = L.psum_cong(h5)
                        r1: u({w for w in a if any(w in S(n) for n in nat)} & {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == u({w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == u({w for w in a if any((k < n) & (w in S(k)) for k in nat)}) = by(q, L.eq_refl)
                        mono = extend_outer_sub(h, g4, inH)
                        le: psum(lambda k: u(S(k)), n) <= u({w for w in a if any(w in S(n) for n in nat)}) = linarith(pieces, cg, r1, L.conjD2(mono))
                        sn: S(n) in H = yH
                        nn: 0 <= u(S(n)) = extend_outer_nonneg(h, sn)
                        pp: psum(lambda k: u(S(k)), Suc(n)) == psum(lambda k: u(S(k)), n) + u(S(n)) = L.psum_def_2
                        inc: psum(lambda k: u(S(k)), n) <= psum(lambda k: u(S(k)), Suc(n)) = linarith(pp, nn)
                    for c in real:
                        if all(psum(lambda k: u(S(k)), n) <= c for n in nat):
                            bc: all(psum(lambda k: u(S(k)), n) <= c for n in nat)
                            cv = extend_outer_count(h, yH, bc, m1)
                            top: u({w for w in a if any(w in S(n) for n in nat)}) <= c = L.conjD2(cv)
                    lim: seq_lim(lambda n: psum(lambda k: u(S(k)), n), u({w for w in a if any(w in S(n) for n in nat)})) = extend_lim_increasing(inc, le, top, v=lambda n: psum(lambda k: u(S(k)), n))
                    lim2: seq_lim(psum(lambda k: u(S(k))), u({w for w in a if any(w in S(n) for n in nat)})) = lim
                    fin1: ({w for w in a if any(w in S(n) for n in nat)} in H & caratheodory_sets(H, u)) & seq_lim(psum(lambda n: u(S(n))), u({w for w in a if any(w in S(n) for n in nat)})) = L.conjI(mem, lim2)
    ism: is_measure(H & caratheodory_sets(H, u), u) = by(auto, L.is_measure_def, mt, z0, nn, df, fin1)
    for A in sets:
        e1: (A in H & caratheodory_sets(H, u)) == ((A in H) & (A in caratheodory_sets(H, u))) = L.member_inter_iff
        sub: implies(A in H & caratheodory_sets(H, u), A in caratheodory_sets(H, u)) = by(auto, e1)
    for A in sets:
        for B in sets:
            if (A in caratheodory_sets(H, u)) & (B in H & caratheodory_sets(H, u)):
                x: (A in caratheodory_sets(H, u)) & (B in H & caratheodory_sets(H, u))
                e2: (B in H & caratheodory_sets(H, u)) == ((B in H) & (B in caratheodory_sets(H, u))) = L.member_inter_iff
                b1: (B in H) & (B in caratheodory_sets(H, u)) = by(auto, L.conjD2(x), e2)
                for w in a:
                    d1: (w in A & B) == ((w in A) & (w in B)) = L.member_inter_iff
                    d2: implies(w in A & B, w in B) = by(auto, d1)
                k = extend_outer_sub(h, d2, L.conjD1(b1))
                k2 = extend_car_inter(h, L.conjD1(x), L.conjD2(b1), d1)
                e3: (A & B in H & caratheodory_sets(H, u)) == ((A & B in H) & (A & B in caratheodory_sets(H, u))) = L.member_inter_iff
                it: A & B in H & caratheodory_sets(H, u) = by(auto, e3, L.conjD1(k), k2)
    mo: measure_on(caratheodory_sets(H, u), H & caratheodory_sets(H, u), u) = L.measure_on_intro(ism, sg, sub, it)
    for A in sets:
        if (A in H) & (u(A) == 0):
            x: (A in H) & (u(A) == 0)
            cm: A in caratheodory_sets(H, u) = extend_car_complete(h, L.conjD1(x), L.conjD2(x))
    return L.conjI(L.conjI(sg, mo), cm)


@theorem(theory='measure_extension')
def extend_walk_step(n: nat):
    "One step of the walk through the pairs of naturals, diagonal by diagonal."
    show(((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n))) & (pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1)) | ((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) + 1) & (pair_snd(extend_walk(Suc(n))) == 0)))
    d: extend_walk(Suc(n)) == (Pair(Suc(pair_snd(extend_walk(n))), 0) if pair_fst(extend_walk(n)) == 0 else Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) = L.extend_walk_def_2
    if pair_fst(extend_walk(n)) == 0:
        z: pair_fst(extend_walk(n)) == 0
        e: extend_walk(Suc(n)) == Pair(Suc(pair_snd(extend_walk(n))), 0) = by(d, L.if_P1(z))
        e1: pair_fst(extend_walk(Suc(n))) == pair_fst(Pair(Suc(pair_snd(extend_walk(n))), 0)) == Suc(pair_snd(extend_walk(n))) = by(e, L.pair_fst_def_1)
        e2: pair_snd(extend_walk(Suc(n))) == pair_snd(Pair(Suc(pair_snd(extend_walk(n))), 0)) == 0 = by(e, L.pair_snd_def_1)
        s1: pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) + 1 = linarith(z, e1, e2)
        r2 = L.conjI(s1, e2)
        res: ((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n))) & (pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1)) | ((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) + 1) & (pair_snd(extend_walk(Suc(n))) == 0)) = by(auto, r2)
    else:
        z: ~(pair_fst(extend_walk(n)) == 0)
        e: extend_walk(Suc(n)) == Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n)))) = by(d, L.if_not_P1(z))
        e1: pair_fst(extend_walk(Suc(n))) == pair_fst(Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) == pair_fst(extend_walk(n)) - 1 = by(e, L.pair_fst_def_1)
        e2: pair_snd(extend_walk(Suc(n))) == pair_snd(Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) == Suc(pair_snd(extend_walk(n))) = by(e, L.pair_snd_def_1)
        pos: 0 < pair_fst(extend_walk(n)) = linarith(z)
        s2: pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1 = linarith(e2)
        s1: pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) = linarith(e1, s2, pos)
        r1 = L.conjI(s1, s2)
        res: ((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n))) & (pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1)) | ((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) + 1) & (pair_snd(extend_walk(Suc(n))) == 0)) = by(auto, r1)
    return res


@theorem(theory='measure_extension')
def extend_walk_less(n: nat, k: nat):
    "The walk goes through later and later pairs, ordered by diagonal and then by the second entry."
    show((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + k))) + pair_snd(extend_walk(Suc(n + k)))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n + k))) + pair_snd(extend_walk(Suc(n + k)))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n + k))))))
    match k:
        case 0:
            st = extend_walk_step(n=n)
            if (pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n))) & (pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1):
                x: (pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n))) & (pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1)
                x1: pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n))) = linarith(L.conjD2(x))
                x2: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) = linarith(L.conjD1(x))
                r1 = L.conjI(x2, x1)
                res: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n)))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n)))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n))))) = by(auto, r1)
            else:
                nx: ~((pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n))) & (pair_snd(extend_walk(Suc(n))) == pair_snd(extend_walk(n)) + 1))
                y: (pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) == pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) + 1) & (pair_snd(extend_walk(Suc(n))) == 0) = by(auto, st, nx)
                r2: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n))) = linarith(L.conjD1(y))
                res: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n)))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n))) + pair_snd(extend_walk(Suc(n)))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n))))) = by(auto, r2)
            zz: Suc(n + 0) == Suc(n) = linarith
            return by(zz, res)
        case Suc(j):
            ih = extend_walk_less(n, j)
            st = extend_walk_step(n=Suc(n + j))
            e: Suc(n + Suc(j)) == Suc(Suc(n + j)) = linarith
            if (pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))) & (pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_snd(extend_walk(Suc(n + j))) + 1):
                x: (pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))) & (pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_snd(extend_walk(Suc(n + j))) + 1)
                x1 = L.conjD1(x)
                x2 = L.conjD2(x)
                if pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j))):
                    p: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))
                    r1: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) = linarith(p, x1)
                    res: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(Suc(n + j)))))) = by(auto, r1)
                else:
                    np: ~(pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j))))
                    q: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n + j)))) = by(auto, ih, np)
                    q1: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) = linarith(L.conjD1(q), x1)
                    q2: pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(Suc(n + j)))) = linarith(L.conjD2(q), x2)
                    r2 = L.conjI(q1, q2)
                    res: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(Suc(n + j)))))) = by(auto, r2)
            else:
                nx: ~((pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))) & (pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_snd(extend_walk(Suc(n + j))) + 1))
                y: (pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) == pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j))) + 1) & (pair_snd(extend_walk(Suc(Suc(n + j)))) == 0) = by(auto, st, nx)
                y1 = L.conjD1(y)
                if pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j))):
                    p: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))
                    r3: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) = linarith(p, y1)
                    res: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(Suc(n + j)))))) = by(auto, r3)
                else:
                    np: ~(pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j))))
                    q: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n + j))) + pair_snd(extend_walk(Suc(n + j)))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n + j)))) = by(auto, ih, np)
                    r4: pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j)))) = linarith(L.conjD1(q), y1)
                    res: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(Suc(n + j)))) + pair_snd(extend_walk(Suc(Suc(n + j))))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(Suc(n + j)))))) = by(auto, r4)
            f: (pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) < pair_fst(extend_walk(Suc(n + Suc(j)))) + pair_snd(extend_walk(Suc(n + Suc(j))))) | ((pair_fst(extend_walk(n)) + pair_snd(extend_walk(n)) == pair_fst(extend_walk(Suc(n + Suc(j)))) + pair_snd(extend_walk(Suc(n + Suc(j))))) & (pair_snd(extend_walk(n)) < pair_snd(extend_walk(Suc(n + Suc(j)))))) = by(e, res)
            kk: Suc(n + Suc(j)) == n + (j + 1) + 1 = linarith
            return by(kk, f)


@theorem(theory='measure_extension')
def extend_walk_apart(i: nat, j: nat):
    l, e1, e2 = given(i < j, pair_fst(extend_walk(i)) == pair_fst(extend_walk(j)), pair_snd(extend_walk(i)) == pair_snd(extend_walk(j)))
    show(False)
    ej: Suc(i + (j - i - 1)) == j = linarith(l)
    le = extend_walk_less(n=i, k=j - i - 1)
    lt: (pair_fst(extend_walk(i)) + pair_snd(extend_walk(i)) < pair_fst(extend_walk(j)) + pair_snd(extend_walk(j))) | ((pair_fst(extend_walk(i)) + pair_snd(extend_walk(i)) == pair_fst(extend_walk(j)) + pair_snd(extend_walk(j))) & (pair_snd(extend_walk(i)) < pair_snd(extend_walk(j)))) = by(ej, le)
    s: pair_fst(extend_walk(i)) + pair_snd(extend_walk(i)) == pair_fst(extend_walk(j)) + pair_snd(extend_walk(j)) = linarith(e1, e2)
    t: ~(pair_snd(extend_walk(i)) < pair_snd(extend_walk(j))) = linarith(e2)
    u: ~(pair_fst(extend_walk(i)) + pair_snd(extend_walk(i)) < pair_fst(extend_walk(j)) + pair_snd(extend_walk(j))) = linarith(s)
    return by(auto, lt, t, u)


@theorem(theory='measure_extension')
def extend_walk_inj(m: nat, n: nat):
    e1, e2 = given(pair_fst(extend_walk(m)) == pair_fst(extend_walk(n)), pair_snd(extend_walk(m)) == pair_snd(extend_walk(n)))
    show(m == n)
    if m < n:
        l: m < n
        b1: False = extend_walk_apart(l, e1, e2)
    if n < m:
        l: n < m
        f1: pair_fst(extend_walk(n)) == pair_fst(extend_walk(m)) = by(auto, e1)
        f2: pair_snd(extend_walk(n)) == pair_snd(extend_walk(m)) = by(auto, e2)
        b2: False = extend_walk_apart(l, f1, f2)
    a1: ~(m < n) = by(auto, b1)
    a2: ~(n < m) = by(auto, b2)
    return linarith(a1, a2)


@theorem(theory='measure_extension')
def extend_walk_row(s: nat, j: nat):
    "From the start of a diagonal the walk reaches every pair on it."
    st0, le = given(any((pair_fst(extend_walk(n)) == s) & (pair_snd(extend_walk(n)) == 0) for n in nat), j <= s)
    show(any((pair_fst(extend_walk(n)) == s - j) & (pair_snd(extend_walk(n)) == j) for n in nat))
    match j:
        case 0:
            n, hn = choose(st0)
            z: pair_fst(extend_walk(n)) == s - 0 = linarith(L.conjD1(hn))
            w: (pair_fst(extend_walk(n)) == s - 0) & (pair_snd(extend_walk(n)) == 0) = L.conjI(z, L.conjD2(hn))
            return by(w, witness=n)
        case Suc(k):
            kl: k <= s = linarith(le)
            prev = extend_walk_row(s, k)
            n, hn = choose(prev)
            h1 = L.conjD1(hn)
            h2 = L.conjD2(hn)
            nz: ~(pair_fst(extend_walk(n)) == 0) = linarith(h1, le)
            d: extend_walk(Suc(n)) == (Pair(Suc(pair_snd(extend_walk(n))), 0) if pair_fst(extend_walk(n)) == 0 else Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) = L.extend_walk_def_2
            e: extend_walk(Suc(n)) == Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n)))) = by(d, L.if_not_P1(nz))
            e1: pair_fst(extend_walk(Suc(n))) == pair_fst(Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) == pair_fst(extend_walk(n)) - 1 = by(e, L.pair_fst_def_1)
            e2: pair_snd(extend_walk(Suc(n))) == pair_snd(Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) == Suc(pair_snd(extend_walk(n))) = by(e, L.pair_snd_def_1)
            g1: pair_fst(extend_walk(Suc(n))) == s - (k + 1) = linarith(e1, h1, le)
            g2: pair_snd(extend_walk(Suc(n))) == k + 1 = linarith(e2, h2)
            w: (pair_fst(extend_walk(Suc(n))) == s - (k + 1)) & (pair_snd(extend_walk(Suc(n))) == k + 1) = L.conjI(g1, g2)
            res: any((pair_fst(extend_walk(n)) == s - (k + 1)) & (pair_snd(extend_walk(n)) == k + 1) for n in nat) = by(w, witness=Suc(n))
            sk: Suc(k) == k + 1 = linarith
            return by(sk, res)


@theorem(theory='measure_extension')
def extend_walk_start(s: nat):
    show(any((pair_fst(extend_walk(n)) == s) & (pair_snd(extend_walk(n)) == 0) for n in nat))
    match s:
        case 0:
            d0: extend_walk(0) == Pair(nat(0), nat(0)) = L.extend_walk_def_1
            f0: pair_fst(extend_walk(0)) == pair_fst(Pair(nat(0), nat(0))) == 0 = by(d0, L.pair_fst_def_1)
            s0: pair_snd(extend_walk(0)) == pair_snd(Pair(nat(0), nat(0))) == 0 = by(d0, L.pair_snd_def_1)
            w: (pair_fst(extend_walk(0)) == 0) & (pair_snd(extend_walk(0)) == 0) = L.conjI(f0, s0)
            return by(w, witness=0)
        case Suc(t):
            ih = extend_walk_start(t)
            tt: t <= t = linarith
            prev = extend_walk_row(ih, tt)
            n, hn = choose(prev)
            h1: pair_fst(extend_walk(n)) == 0 = linarith(L.conjD1(hn))
            h2 = L.conjD2(hn)
            d: extend_walk(Suc(n)) == (Pair(Suc(pair_snd(extend_walk(n))), 0) if pair_fst(extend_walk(n)) == 0 else Pair(pair_fst(extend_walk(n)) - 1, Suc(pair_snd(extend_walk(n))))) = L.extend_walk_def_2
            e: extend_walk(Suc(n)) == Pair(Suc(pair_snd(extend_walk(n))), 0) = by(d, L.if_P1(h1))
            e1: pair_fst(extend_walk(Suc(n))) == pair_fst(Pair(Suc(pair_snd(extend_walk(n))), 0)) == Suc(pair_snd(extend_walk(n))) = by(e, L.pair_fst_def_1)
            e2: pair_snd(extend_walk(Suc(n))) == pair_snd(Pair(Suc(pair_snd(extend_walk(n))), 0)) == 0 = by(e, L.pair_snd_def_1)
            g1: pair_fst(extend_walk(Suc(n))) == Suc(t) = linarith(e1, h2)
            w: (pair_fst(extend_walk(Suc(n))) == Suc(t)) & (pair_snd(extend_walk(Suc(n))) == 0) = L.conjI(g1, e2)
            return by(w, witness=Suc(n))


@theorem(theory='measure_extension')
def extend_walk_surj(s: nat, j: nat):
    "Every pair occurs in the walk."
    le = given(j <= s)
    show(any((pair_fst(extend_walk(n)) == s - j) & (pair_snd(extend_walk(n)) == j) for n in nat))
    st = extend_walk_start(s=s)
    return extend_walk_row(st, le)


@theorem(theory='measure_extension')
def extend_psum_point(c: real, q: nat, n: nat):
    show(psum(lambda j: c if j == q else real(0), n) == (c if q < n else real(0)))
    match n:
        case 0:
            p: psum(lambda j: c if j == q else real(0), 0) == 0 = L.psum_def_1
            nl: ~(q < 0) = linarith
            v: (c if q < 0 else real(0)) == 0 = L.if_not_P1(nl)
            return linarith(p, v)
        case Suc(k):
            ih = extend_psum_point(c, q, k)
            p: psum(lambda j: c if j == q else real(0), Suc(k)) == psum(lambda j: c if j == q else real(0), k) + (c if k == q else real(0)) = L.psum_def_2
            sk: Suc(k) == k + 1 = linarith
            if k == q:
                e: k == q
                v1: (c if k == q else real(0)) == c = L.if_P1(e)
                nl: ~(q < k) = linarith(e)
                v2: (c if q < k else real(0)) == 0 = L.if_not_P1(nl)
                l: q < Suc(k) = linarith(e)
                v3: (c if q < Suc(k) else real(0)) == c = L.if_P1(l)
                r1: psum(lambda j: c if j == q else real(0), Suc(k)) == (c if q < Suc(k) else real(0)) = linarith(p, ih, v1, v2, v3)
            else:
                e: ~(k == q)
                v1: (c if k == q else real(0)) == 0 = L.if_not_P1(e)
                if q < k:
                    l: q < k
                    v2: (c if q < k else real(0)) == c = L.if_P1(l)
                    l2: q < Suc(k) = linarith(l)
                    v3: (c if q < Suc(k) else real(0)) == c = L.if_P1(l2)
                    r2: psum(lambda j: c if j == q else real(0), Suc(k)) == (c if q < Suc(k) else real(0)) = linarith(p, ih, v1, v2, v3)
                else:
                    l: ~(q < k)
                    v2: (c if q < k else real(0)) == 0 = L.if_not_P1(l)
                    l2: ~(q < Suc(k)) = linarith(l, e)
                    v3: (c if q < Suc(k) else real(0)) == 0 = L.if_not_P1(l2)
                    r2: psum(lambda j: c if j == q else real(0), Suc(k)) == (c if q < Suc(k) else real(0)) = linarith(p, ih, v1, v2, v3)
                r1: psum(lambda j: c if j == q else real(0), Suc(k)) == (c if q < Suc(k) else real(0)) = r2
            f: psum(lambda j: c if j == q else real(0), Suc(k)) == (c if q < Suc(k) else real(0)) = r1
            return by(sk, f)


@theorem(theory='measure_extension')
def extend_index_bound(f: Fn[nat, nat], g: Fn[nat, nat], n: nat):
    show(any(all(implies(k < n, (f(k) < M) & (g(k) < M)) for k in nat) for M in nat))
    match n:
        case 0:
            for k in nat:
                if k < 0:
                    l: k < 0
                    b: False = linarith(l)
                    r0: (f(k) < 0) & (g(k) < 0) = auto
            return by(r0, witness=0)
        case Suc(j):
            ih = extend_index_bound(f, g, j)
            M, hM = choose(ih)

            for k in nat:
                if k < Suc(j):
                    l: k < Suc(j)
                    if k < j:
                        l2: k < j
                        p: (f(k) < M) & (g(k) < M) = by(hM, l2)
                        p1: f(k) < M + f(j) + g(j) + 1 = linarith(L.conjD1(p))
                        p2: g(k) < M + f(j) + g(j) + 1 = linarith(L.conjD2(p))
                        both1: (f(k) < M + f(j) + g(j) + 1) & (g(k) < M + f(j) + g(j) + 1) = L.conjI(p1, p2)
                    else:
                        l2: ~(k < j)
                        e: k == j = linarith(l, l2)
                        e1: f(k) == f(j) == f(j) = by(e, L.eq_refl)
                        e2: g(k) == g(j) == g(j) = by(e, L.eq_refl)
                        p1: f(k) < M + f(j) + g(j) + 1 = linarith(e1)
                        p2: g(k) < M + f(j) + g(j) + 1 = linarith(e2)
                        both1: (f(k) < M + f(j) + g(j) + 1) & (g(k) < M + f(j) + g(j) + 1) = L.conjI(p1, p2)
                    both: (f(k) < M + f(j) + g(j) + 1) & (g(k) < M + f(j) + g(j) + 1) = both1
            sk: Suc(j) == j + 1 = linarith
            r: any(all(implies(k < Suc(j), (f(k) < M) & (g(k) < M)) for k in nat) for M in nat) = by(both, witness=M + f(j) + g(j) + 1)
            return by(sk, r)


@theorem(theory='measure_extension')
def extend_double_step(f: Fn[nat, nat], g: Fn[nat, nat], v: Fn[nat, Fn[nat, real]], N: nat, M: nat):
    "The first N terms of a double sequence along an injective walk add up to the sum over a square of the terms visited."
    inj = given(all(implies((f(m) == f(n)) & (g(m) == g(n)), m == n) for m in nat for n in nat))
    show(implies(all(implies(k < N, (f(k) < M) & (g(k) < M)) for k in nat), psum(lambda n: v(f(n))(g(n)), N) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M)))
    match N:
        case 0:
            if all(implies(k < 0, (f(k) < M) & (g(k) < M)) for k in nat):
                bnd: all(implies(k < 0, (f(k) < M) & (g(k) < M)) for k in nat)
                p: psum(lambda n: v(f(n))(g(n)), 0) == 0 = L.psum_def_1
                for i in nat:
                    for j in nat:
                        if any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat):
                            n, hn = choose(any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat))
                            b: False = linarith(L.conjD1(hn))
                        no: ~any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat) = by(auto, b)
                        z: (v(i)(j) if any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == 0 = L.if_not_P1(no)
                    in0: psum(lambda j: v(i)(j) if any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) == 0 = L.psum_zero(z)
                o: psum(lambda i: psum(lambda j: v(i)(j) if any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) == 0 = L.psum_zero(in0)
                res0: psum(lambda n: v(f(n))(g(n)), 0) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < 0) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) = linarith(p, o)
            return auto
        case Suc(t):
            if all(implies(k < Suc(t), (f(k) < M) & (g(k) < M)) for k in nat):
                bnd: all(implies(k < Suc(t), (f(k) < M) & (g(k) < M)) for k in nat)
                for k in nat:
                    if k < t:
                        l: k < t
                        l2: k < Suc(t) = linarith(l)
                        bb: (f(k) < M) & (g(k) < M) = by(bnd, l2)
                ih0 = extend_double_step(f, g, v, t, M)
                bt: all(implies(k < t, (f(k) < M) & (g(k) < M)) for k in nat) = by(auto, bb)
                ih: psum(lambda n: v(f(n))(g(n)), t) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) = by(ih0, bt)
                tt: t < Suc(t) = linarith
                last: (f(t) < M) & (g(t) < M) = by(bnd, tt)
                lf = L.conjD1(last)
                lg = L.conjD2(last)
                p: psum(lambda n: v(f(n))(g(n)), Suc(t)) == psum(lambda n: v(f(n))(g(n)), t) + v(f(t))(g(t)) = L.psum_def_2
                for i in nat:
                    for j in nat:
                        ex: any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) == (any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) | ((f(t) == i) & (g(t) == j))) = by(auto, L.measure_ex_below_step(Q=lambda n: (f(n) == i) & (g(n) == j), n=t))
                        if (i == f(t)) & (j == g(t)):
                            q: (i == f(t)) & (j == g(t))
                            qi: i == f(t) = L.conjD1(q)
                            qj: j == g(t) = L.conjD2(q)
                            y1: (f(t) == i) & (g(t) == j) = by(auto, qi, qj)
                            yes: any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) = by(auto, ex, y1)
                            if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat):
                                n, hn = choose(any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat))
                                a1: n < t = L.conjD1(hn)
                                a2: f(n) == f(t) = by(auto, L.conjD1(L.conjD2(hn)), qi)
                                a3: g(n) == g(t) = by(auto, L.conjD2(L.conjD2(hn)), qj)
                                eq: n == t = by(inj, a2, a3)
                                bad: False = linarith(a1, eq)
                            no: ~any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) = by(auto, bad)
                            w1: (v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == v(i)(j) = L.if_P1(yes)
                            w2: (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == 0 = L.if_not_P1(no)
                            w3: ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) == (v(f(t))(g(t)) if j == g(t) else real(0)) = L.if_P1(qi)
                            w4: (v(f(t))(g(t)) if j == g(t) else real(0)) == v(f(t))(g(t)) = L.if_P1(qj)
                            w5: v(i)(j) == v(f(t))(g(t)) = by(qi, qj)
                            sp: (v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) + ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) = linarith(w1, w2, w3, w4, w5)
                        else:
                            q: ~((i == f(t)) & (j == g(t)))
                            ny: ~((f(t) == i) & (g(t) == j)) = by(auto, q)
                            same: any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) == any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) = by(auto, ex, ny)
                            if i == f(t):
                                qi: i == f(t)
                                nj: ~(j == g(t)) = by(auto, q, qi)
                                z1: (v(f(t))(g(t)) if j == g(t) else real(0)) == 0 = L.if_not_P1(nj)
                                z2: ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) == (v(f(t))(g(t)) if j == g(t) else real(0)) = L.if_P1(qi)
                                zz: ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) == 0 = linarith(z1, z2)
                            else:
                                qi: ~(i == f(t))
                                zz: ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) == 0 = L.if_not_P1(qi)
                            s1: (v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) = by(same, L.eq_refl)
                            sp: (v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) + ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) = linarith(s1, zz)
                for i in nat:
                    c1: psum(lambda j: v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) == psum(lambda j: (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) + ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)), M) = L.psum_cong(sp)
                    c2: psum(lambda j: (v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) + ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)), M) == psum(lambda j: v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) + psum(lambda j: (v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0), M) = L.psum_add
                    pt: psum(lambda j: v(f(t))(g(t)) if j == g(t) else real(0), M) == (v(f(t))(g(t)) if g(t) < M else real(0)) = extend_psum_point
                    pt2: (v(f(t))(g(t)) if g(t) < M else real(0)) == v(f(t))(g(t)) = L.if_P1(lg)
                    if i == f(t):
                        e: i == f(t)
                        for j in nat:
                            u1: ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) == (v(f(t))(g(t)) if j == g(t) else real(0)) = L.if_P1(e)
                        u2: psum(lambda j: (v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0), M) == psum(lambda j: v(f(t))(g(t)) if j == g(t) else real(0), M) = L.psum_cong(u1)
                        u3: (v(f(t))(g(t)) if i == f(t) else real(0)) == v(f(t))(g(t)) = L.if_P1(e)
                        r1: psum(lambda j: (v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0), M) == (v(f(t))(g(t)) if i == f(t) else real(0)) = linarith(u2, u3, pt, pt2)
                    else:
                        e: ~(i == f(t))
                        for j in nat:
                            u1: ((v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0)) == 0 = L.if_not_P1(e)
                        u2: psum(lambda j: (v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0), M) == 0 = L.psum_zero(u1)
                        u3: (v(f(t))(g(t)) if i == f(t) else real(0)) == 0 = L.if_not_P1(e)
                        r1: psum(lambda j: (v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0), M) == (v(f(t))(g(t)) if i == f(t) else real(0)) = linarith(u2, u3)
                    r2: psum(lambda j: (v(f(t))(g(t)) if j == g(t) else real(0)) if i == f(t) else real(0), M) == (v(f(t))(g(t)) if i == f(t) else real(0)) = r1
                    row: psum(lambda j: v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) == psum(lambda j: v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) + (v(f(t))(g(t)) if i == f(t) else real(0)) = linarith(c1, c2, r2)
                d1: psum(lambda i: psum(lambda j: v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) + (v(f(t))(g(t)) if i == f(t) else real(0)), M) = L.psum_cong(row)
                d2: psum(lambda i: psum(lambda j: v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) + (v(f(t))(g(t)) if i == f(t) else real(0)), M) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < t) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) + psum(lambda i: v(f(t))(g(t)) if i == f(t) else real(0), M) = L.psum_add
                d3: psum(lambda i: v(f(t))(g(t)) if i == f(t) else real(0), M) == (v(f(t))(g(t)) if f(t) < M else real(0)) = extend_psum_point
                d4: (v(f(t))(g(t)) if f(t) < M else real(0)) == v(f(t))(g(t)) = L.if_P1(lf)
                res: psum(lambda n: v(f(n))(g(n)), Suc(t)) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) = linarith(p, ih, d1, d2, d3, d4)
            f0: implies(all(implies(k < Suc(t), (f(k) < M) & (g(k) < M)) for k in nat), psum(lambda n: v(f(n))(g(n)), Suc(t)) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < Suc(t)) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M)) = auto
            sk: Suc(t) == t + 1 = linarith
            return by(sk, f0)


@theorem(theory='measure_extension')
def extend_double_le(v: Fn[nat, Fn[nat, real]], r: Fn[nat, real], B: real, N: nat):
    "A sum along the walk through the pairs is at most a bound on the sums of the row bounds."
    pos, rows, tot = given(all(0 <= v(i)(j) for i in nat for j in nat), all(psum(lambda j: v(i)(j), k) <= r(i) for i in nat for k in nat), all(psum(lambda i: r(i), k) <= B for k in nat))
    show(psum(lambda n: v(pair_fst(extend_walk(n)))(pair_snd(extend_walk(n))), N) <= B)

    def f(n: nat):
        return pair_fst(extend_walk(n))

    def g(n: nat):
        return pair_snd(extend_walk(n))

    for m in nat:
        for n in nat:
            if (f(m) == f(n)) & (g(m) == g(n)):
                x: (f(m) == f(n)) & (g(m) == g(n))
                e: m == n = extend_walk_inj(L.conjD1(x), L.conjD2(x))
    bd = extend_index_bound(n=N, f=lambda n: f(n), g=lambda n: g(n))
    M, hM = choose(bd)
    st0 = extend_double_step(e, v=v, f=lambda n: f(n), g=lambda n: g(n), N=N, M=M)
    st: psum(lambda n: v(f(n))(g(n)), N) == psum(lambda i: psum(lambda j: v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) = by(st0, hM)
    for i in nat:
        for j in nat:
            if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat):
                y: any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat)
                w1: (v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == v(i)(j) = L.if_P1(y)
                le1: (v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) <= v(i)(j) = linarith(w1)
            else:
                y: ~any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat)
                w0: (v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) == 0 = L.if_not_P1(y)
                p0: 0 <= v(i)(j) = pos
                le1: (v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) <= v(i)(j) = linarith(w0, p0)
            term: (v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0)) <= v(i)(j) = le1
        m1: psum(lambda j: v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) <= psum(lambda j: v(i)(j), M) = L.psum_mono(term)
        m2: psum(lambda j: v(i)(j), M) <= r(i) = rows
        m3: psum(lambda j: v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M) <= r(i) = linarith(m1, m2)
    o1: psum(lambda i: psum(lambda j: v(i)(j) if any((n < N) & ((f(n) == i) & (g(n) == j)) for n in nat) else real(0), M), M) <= psum(lambda i: r(i), M) = L.psum_mono(m3)
    o2: psum(lambda i: r(i), M) <= B = tot
    return linarith(st, o1, o2)


@theorem(theory='measure_extension')
def extend_semi_parts(R: Set[Set[a]]):
    h = given(is_semiring(R))
    show((Set[a]() in R) & all(implies((A in R) & (B in R), A & B in R) for A in sets for B in sets))
    d = L.is_semiring_def(h)
    e: Set[a]() in R = L.conjD1(d)
    k = L.conjD1(L.conjD2(d))
    for A in sets:
        for B in sets:
            if (A in R) & (B in R):
                x: (A in R) & (B in R)
                x1: A in R = L.conjD1(x)
                x2: B in R = L.conjD2(x)
                k2 = k(A, B)
                r: A & B in R = by(k2, x1, x2)
    return L.conjI(e, r)


@theorem(theory='measure_extension')
def extend_fdu_intro(R: Set[Set[a]], A: Set[a], T: Fn[nat, Set[a]], n: nat):
    "A finite disjoint union of sets of R, given by its pieces."
    hT, dj, tail, c = given(all(T(i) in R for i in nat), all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a), all(implies(n <= i, T(i) == Set[a]()) for i in nat), all((w in A) == any(w in T(i) for i in nat) for w in a))
    show(extend_fdu(R, A))
    both = L.conjI(hT, L.conjI(dj, L.conjI(tail, c)))
    e1: any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (all(implies(n <= i, T(i) == Set[a]()) for i in nat) & all((w in A) == any(w in T(i) for i in nat) for w in a))) for n in nat) = by(both, witness=n)
    e: any(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (all(implies(n <= i, T(i) == Set[a]()) for i in nat) & all((w in A) == any(w in T(i) for i in nat) for w in a))) for n in nat) for T in setseqs) = by(e1, witness=lambda i: T(i))
    d: extend_fdu(R, A) == any(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (all(implies(n <= i, T(i) == Set[a]()) for i in nat) & all((w in A) == any(w in T(i) for i in nat) for w in a))) for n in nat) for T in setseqs) = L.extend_fdu_def
    return by(d, e)


@theorem(theory='measure_extension')
def extend_fdu_elim(R: Set[Set[a]], A: Set[a]):
    h = given(extend_fdu(R, A))
    show(any(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (all(implies(n <= i, T(i) == Set[a]()) for i in nat) & all((w in A) == any(w in T(i) for i in nat) for w in a))) for n in nat) for T in setseqs))
    d: extend_fdu(R, A) == any(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (all(implies(n <= i, T(i) == Set[a]()) for i in nat) & all((w in A) == any(w in T(i) for i in nat) for w in a))) for n in nat) for T in setseqs) = L.extend_fdu_def
    return by(d, h)


@theorem(theory='measure_extension')
def extend_fdu_empty(R: Set[Set[a]]):
    h = given(is_semiring(R))
    show(extend_fdu(R, Set[a]()))
    e = L.conjD1(extend_semi_parts(h))

    def T(i: nat):
        return Set[a]()

    for i in nat:
        t: T(i) in R = e
        tl: implies(0 <= i, T(i) == Set[a]()) = auto
    for i in nat:
        for j in nat:
            for w in a:
                if (w in T(i)) & (w in T(j)):
                    x: (w in T(i)) & (w in T(j))
                    em: ~(w in Set[a]()) = L.member_empty
                    bad: False = by(auto, L.conjD1(x), em)
                dj: implies((w in T(i)) & (w in T(j)), i == j) = by(auto, bad)
    for w in a:
        em: ~(w in Set[a]()) = L.member_empty
        if any(w in T(i) for i in nat):
            i, hi = choose(any(w in T(i) for i in nat))
            y: w in Set[a]() = hi
            bad: False = by(auto, y, em)
        c: (w in Set[a]()) == any(w in T(i) for i in nat) = by(auto, em, bad)
    return extend_fdu_intro(t, dj, tl, c, T=lambda i: T(i))


@theorem(theory='measure_extension')
def extend_fdu_single(R: Set[Set[a]], A: Set[a]):
    h, hA = given(is_semiring(R), A in R)
    show(extend_fdu(R, A))
    e = L.conjD1(extend_semi_parts(h))

    def T(i: nat):
        return A if i == 0 else Set[a]()

    for i in nat:
        if i == 0:
            z: i == 0
            v: T(i) == A = L.if_P1(z)
            t1: T(i) in R = by(v, hA)
            nb: ~(1 <= i) = linarith(z)
            tl1: implies(1 <= i, T(i) == Set[a]()) = by(auto, nb)
        else:
            z: ~(i == 0)
            v: T(i) == Set[a]() = L.if_not_P1(z)
            t1: T(i) in R = by(v, e)
            tl1: implies(1 <= i, T(i) == Set[a]()) = by(auto, v)
        t: T(i) in R = t1
        tl: implies(1 <= i, T(i) == Set[a]()) = tl1
    for i in nat:
        for j in nat:
            for w in a:
                if (w in T(i)) & (w in T(j)):
                    x: (w in T(i)) & (w in T(j))
                    em: ~(w in Set[a]()) = L.member_empty
                    if ~(i == 0):
                        z: ~(i == 0)
                        v: T(i) == Set[a]() = L.if_not_P1(z)
                        x1: w in T(i) = L.conjD1(x)
                        y: w in Set[a]() = by(v, x1)
                        b1: False = by(auto, y, em)
                    if ~(j == 0):
                        z: ~(j == 0)
                        v: T(j) == Set[a]() = L.if_not_P1(z)
                        x2: w in T(j) = L.conjD2(x)
                        y: w in Set[a]() = by(v, x2)
                        b2: False = by(auto, y, em)
                    i0: i == 0 = by(auto, b1)
                    j0: j == 0 = by(auto, b2)
                    ij: i == j = linarith(i0, j0)
                dj: implies((w in T(i)) & (w in T(j)), i == j) = by(auto, ij)
    for w in a:
        em: ~(w in Set[a]()) = L.member_empty
        if w in A:
            y: w in A
            v0: T(0) == A = L.if_P1
            y0: w in T(0) = by(v0, y)
            ex: any(w in T(i) for i in nat) = by(y0, witness=0)
        if any(w in T(i) for i in nat):
            i, hi = choose(any(w in T(i) for i in nat))
            if ~(i == 0):
                z: ~(i == 0)
                v: T(i) == Set[a]() = L.if_not_P1(z)
                y: w in Set[a]() = by(v, hi)
                bad: False = by(auto, y, em)
            i0: i == 0 = by(auto, bad)
            v: T(i) == A = L.if_P1(i0)
            y: w in A = by(v, hi)
        c: (w in A) == any(w in T(i) for i in nat) = by(auto, ex, y)
    return extend_fdu_intro(t, dj, tl, c, T=lambda i: T(i))


@theorem(theory='measure_extension')
def extend_fdu_union(R: Set[Set[a]], A: Set[a], B: Set[a], C: Set[a]):
    fa, fb, apart, c = given(extend_fdu(R, A), extend_fdu(R, B), all(~((w in A) & (w in B)) for w in a), all((w in C) == ((w in A) | (w in B)) for w in a))
    show(extend_fdu(R, C))
    T1, h1 = choose(extend_fdu_elim(fa))
    n, k1 = choose(h1)
    T2, h2 = choose(extend_fdu_elim(fb))
    m, k2 = choose(h2)
    t1 = L.conjD1(k1)
    d1 = L.conjD1(L.conjD2(k1))
    l1 = L.conjD1(L.conjD2(L.conjD2(k1)))
    c1 = L.conjD2(L.conjD2(L.conjD2(k1)))
    t2 = L.conjD1(k2)
    d2 = L.conjD1(L.conjD2(k2))
    l2 = L.conjD1(L.conjD2(L.conjD2(k2)))
    c2 = L.conjD2(L.conjD2(L.conjD2(k2)))

    def T(i: nat):
        return T1(i) if i < n else T2(i - n)

    for i in nat:
        if i < n:
            z: i < n
            v: T(i) == T1(i) = L.if_P1(z)
            a1: T1(i) in R = t1
            r1: T(i) in R = by(v, a1)
        else:
            z: ~(i < n)
            v: T(i) == T2(i - n) = L.if_not_P1(z)
            a2: T2(i - n) in R = t2
            r1: T(i) in R = by(v, a2)
        t: T(i) in R = r1
        if n + m <= i:
            le: n + m <= i
            z: ~(i < n) = linarith(le)
            v: T(i) == T2(i - n) = L.if_not_P1(z)
            ge: m <= i - n = linarith(le)
            e: T2(i - n) == Set[a]() = by(l2, ge)
            r: T(i) == Set[a]() = by(v, e)
        tl: implies(n + m <= i, T(i) == Set[a]()) = auto
    for i in nat:
        for w in a:
            if w in T(i):
                y: w in T(i)
                if i < n:
                    z: i < n
                    v: T(i) == T1(i) = L.if_P1(z)
                    y1: w in T1(i) = by(v, y)
                    ex: any(w in T1(i) for i in nat) = by(y1, witness=i)
                    ina: w in A = by(c1, ex)
                    side1: (i < n) & (w in A) & (w in T1(i)) = L.conjI(L.conjI(z, ina), y1)
                    s1: ((i < n) & (w in A) & (w in T1(i))) | (~(i < n) & (w in B) & (w in T2(i - n))) = by(auto, side1)
                else:
                    z: ~(i < n)
                    v: T(i) == T2(i - n) = L.if_not_P1(z)
                    y2: w in T2(i - n) = by(v, y)
                    ex: any(w in T2(j) for j in nat) = by(y2, witness=i - n)
                    inb: w in B = by(c2, ex)
                    side2: ~(i < n) & (w in B) & (w in T2(i - n)) = L.conjI(L.conjI(z, inb), y2)
                    s1: ((i < n) & (w in A) & (w in T1(i))) | (~(i < n) & (w in B) & (w in T2(i - n))) = by(auto, side2)
                side: ((i < n) & (w in A) & (w in T1(i))) | (~(i < n) & (w in B) & (w in T2(i - n))) = s1
            sd: implies(w in T(i), ((i < n) & (w in A) & (w in T1(i))) | (~(i < n) & (w in B) & (w in T2(i - n)))) = auto
    for i in nat:
        for j in nat:
            for w in a:
                if (w in T(i)) & (w in T(j)):
                    x: (w in T(i)) & (w in T(j))
                    x1: w in T(i) = L.conjD1(x)
                    x2: w in T(j) = L.conjD2(x)
                    k1x = sd(i, w)
                    k2x = sd(j, w)
                    s1: ((i < n) & (w in A) & (w in T1(i))) | (~(i < n) & (w in B) & (w in T2(i - n))) = by(k1x, x1)
                    s2: ((j < n) & (w in A) & (w in T1(j))) | (~(j < n) & (w in B) & (w in T2(j - n))) = by(k2x, x2)
                    nb: ~((w in A) & (w in B)) = apart
                    if (i < n) & (w in A) & (w in T1(i)):
                        p: (i < n) & (w in A) & (w in T1(i))
                        if (j < n) & (w in A) & (w in T1(j)):
                            q: (j < n) & (w in A) & (w in T1(j))
                            both1: (w in T1(i)) & (w in T1(j)) = L.conjI(L.conjD2(p), L.conjD2(q))
                            d1x = d1(i, j, w)
                            e: i == j = by(d1x, both1)
                        else:
                            nq: ~((j < n) & (w in A) & (w in T1(j)))
                            q: ~(j < n) & (w in B) & (w in T2(j - n)) = by(auto, s2, nq)
                            bad: False = by(auto, nb, L.conjD2(L.conjD1(p)), L.conjD2(L.conjD1(q)))
                            e: i == j = by(auto, bad)
                        r: i == j = e
                    else:
                        np: ~((i < n) & (w in A) & (w in T1(i)))
                        p: ~(i < n) & (w in B) & (w in T2(i - n)) = by(auto, s1, np)
                        if (j < n) & (w in A) & (w in T1(j)):
                            q: (j < n) & (w in A) & (w in T1(j))
                            bad: False = by(auto, nb, L.conjD2(L.conjD1(q)), L.conjD2(L.conjD1(p)))
                            e: i == j = by(auto, bad)
                        else:
                            nq: ~((j < n) & (w in A) & (w in T1(j)))
                            q: ~(j < n) & (w in B) & (w in T2(j - n)) = by(auto, s2, nq)
                            both2: (w in T2(i - n)) & (w in T2(j - n)) = L.conjI(L.conjD2(p), L.conjD2(q))
                            d2x = d2(i - n, j - n, w)
                            e2: i - n == j - n = by(d2x, both2)
                            e: i == j = linarith(e2, L.conjD1(L.conjD1(p)), L.conjD1(L.conjD1(q)))
                        r: i == j = e
                    f: i == j = r
                dj: implies((w in T(i)) & (w in T(j)), i == j) = by(auto, f)
    for w in a:
        cc: (w in C) == ((w in A) | (w in B)) = c
        if w in A:
            y: w in A
            ex: any(w in T1(i) for i in nat) = by(c1, y)
            i, hi = choose(ex)
            if ~(i < n):
                z: ~(i < n)
                ge: n <= i = linarith(z)
                e: T1(i) == Set[a]() = by(l1, ge)
                y2: w in Set[a]() = by(e, hi)
                em: ~(w in Set[a]()) = L.member_empty
                bad: False = by(auto, y2, em)
            lt: i < n = by(auto, bad)
            v: T(i) == T1(i) = L.if_P1(lt)
            y3: w in T(i) = by(v, hi)
            ex1: any(w in T(k) for k in nat) = by(y3, witness=i)
        if w in B:
            y: w in B
            ex: any(w in T2(i) for i in nat) = by(c2, y)
            j, hj = choose(ex)
            z: ~(j + n < n) = linarith
            v: T(j + n) == T2(j + n - n) = L.if_not_P1(z)
            e: j + n - n == j = linarith
            v2: T(j + n) == T2(j) = by(v, e)
            y3: w in T(j + n) = by(v2, hj)
            ex2: any(w in T(k) for k in nat) = by(y3, witness=j + n)
        if any(w in T(k) for k in nat):
            k, hk = choose(any(w in T(k) for k in nat))
            k3x = sd(k, w)
            s: ((k < n) & (w in A) & (w in T1(k))) | (~(k < n) & (w in B) & (w in T2(k - n))) = by(k3x, hk)
            if (k < n) & (w in A) & (w in T1(k)):
                p: (k < n) & (w in A) & (w in T1(k))
                u1: (w in A) | (w in B) = by(auto, L.conjD2(L.conjD1(p)))
            else:
                np: ~((k < n) & (w in A) & (w in T1(k)))
                p: ~(k < n) & (w in B) & (w in T2(k - n)) = by(auto, s, np)
                u1: (w in A) | (w in B) = by(auto, L.conjD2(L.conjD1(p)))
            u: (w in A) | (w in B) = u1
        cv: (w in C) == any(w in T(k) for k in nat) = by(auto, cc, ex1, ex2, u)
    return extend_fdu_intro(t, dj, tl, cv, T=lambda i: T(i))


@theorem(theory='measure_extension')
def extend_fdu_unionn(R: Set[Set[a]], E: Fn[nat, Set[a]], n: nat):
    h, hE, dj = given(is_semiring(R), all(extend_fdu(R, E(k)) for k in nat), all(implies((w in E(i)) & (w in E(j)), i == j) for i in nat for j in nat for w in a))
    show(extend_fdu(R, {w for w in a if any((k < n) & (w in E(k)) for k in nat)}))
    match n:
        case 0:
            for w in a:
                e1: (w in {w for w in a if any((k < 0) & (w in E(k)) for k in nat)}) == any((k < 0) & (w in E(k)) for k in nat) = L.member_collect
                if any((k < 0) & (w in E(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (w in E(k)) for k in nat))
                    b: False = linarith(L.conjD1(hk))
                e2: ~(w in Set[a]()) = L.member_empty
                e: (w in {w for w in a if any((k < 0) & (w in E(k)) for k in nat)}) == (w in Set[a]()) = by(auto, e1, e2, b)
            q: {w for w in a if any((k < 0) & (w in E(k)) for k in nat)} == Set[a]() = L.member_ext(e)
            c0 = extend_fdu_empty(h)
            return by(q, c0)
        case Suc(j):
            ih = extend_fdu_unionn(R, E, j)
            fj: extend_fdu(R, E(j)) = hE
            for w in a:
                e1: (w in {w for w in a if any((k < Suc(j)) & (w in E(k)) for k in nat)}) == any((k < Suc(j)) & (w in E(k)) for k in nat) = L.member_collect
                e2: (w in {w for w in a if any((k < j) & (w in E(k)) for k in nat)}) == any((k < j) & (w in E(k)) for k in nat) = L.member_collect
                e3: any((k < Suc(j)) & (w in E(k)) for k in nat) == (any((k < j) & (w in E(k)) for k in nat) | (w in E(j))) = L.measure_ex_below_step(Q=lambda k: w in E(k))
                c: (w in {w for w in a if any((k < Suc(j)) & (w in E(k)) for k in nat)}) == ((w in {w for w in a if any((k < j) & (w in E(k)) for k in nat)}) | (w in E(j))) = by(auto, e1, e2, e3)
                if (w in {w for w in a if any((k < j) & (w in E(k)) for k in nat)}) & (w in E(j)):
                    x: (w in {w for w in a if any((k < j) & (w in E(k)) for k in nat)}) & (w in E(j))
                    x1 = L.conjD1(x)
                    x2: w in E(j) = L.conjD2(x)
                    z: any((k < j) & (w in E(k)) for k in nat) = by(auto, x1, e2)
                    k, hk = choose(z)
                    lt: k < j = L.conjD1(hk)
                    ek: w in E(k) = L.conjD2(hk)
                    both: (w in E(k)) & (w in E(j)) = L.conjI(ek, x2)
                    d = dj(k, j, w)
                    eq: k == j = by(d, both)
                    bad: False = linarith(lt, eq)
                ap: ~((w in {w for w in a if any((k < j) & (w in E(k)) for k in nat)}) & (w in E(j))) = by(auto, bad)
            sk: Suc(j) == j + 1 = linarith
            f = extend_fdu_union(ih, fj, ap, c)
            return by(sk, f)


@theorem(theory='measure_extension')
def extend_fdu_inter_set(R: Set[Set[a]], A: Set[a], B: Set[a], C: Set[a]):
    h, fa, hB, c = given(is_semiring(R), extend_fdu(R, A), B in R, all((w in C) == ((w in A) & (w in B)) for w in a))
    show(extend_fdu(R, C))
    T1, h1 = choose(extend_fdu_elim(fa))
    n, k1 = choose(h1)
    t1 = L.conjD1(k1)
    d1 = L.conjD1(L.conjD2(k1))
    l1 = L.conjD1(L.conjD2(L.conjD2(k1)))
    c1 = L.conjD2(L.conjD2(L.conjD2(k1)))
    cl = L.conjD2(extend_semi_parts(h))

    def T(i: nat):
        return T1(i) & B

    for i in nat:
        for w in a:
            m: (w in T(i)) == ((w in T1(i)) & (w in B)) = L.member_inter_iff
        a1: T1(i) in R = t1
        both: (T1(i) in R) & (B in R) = L.conjI(a1, hB)
        k = cl(T1(i), B)
        t: T(i) in R = by(k, both)
        if n <= i:
            le: n <= i
            e: T1(i) == Set[a]() = by(l1, le)
            for w in a:
                m: (w in T(i)) == ((w in T1(i)) & (w in B)) = L.member_inter_iff
                em: ~(w in Set[a]()) = L.member_empty
                z: (w in T(i)) == (w in Set[a]()) = by(auto, m, e, em)
            r: T(i) == Set[a]() = L.member_ext(z)
        tl: implies(n <= i, T(i) == Set[a]()) = auto
    for i in nat:
        for j in nat:
            for w in a:
                if (w in T(i)) & (w in T(j)):
                    x: (w in T(i)) & (w in T(j))
                    mi: (w in T(i)) == ((w in T1(i)) & (w in B)) = L.member_inter_iff
                    mj: (w in T(j)) == ((w in T1(j)) & (w in B)) = L.member_inter_iff
                    x1: w in T(i) = L.conjD1(x)
                    x2: w in T(j) = L.conjD2(x)
                    y1: w in T1(i) = by(auto, mi, x1)
                    y2: w in T1(j) = by(auto, mj, x2)
                    both: (w in T1(i)) & (w in T1(j)) = L.conjI(y1, y2)
                    d = d1(i, j, w)
                    e: i == j = by(d, both)
                dj: implies((w in T(i)) & (w in T(j)), i == j) = by(auto, e)
    for w in a:
        cc: (w in C) == ((w in A) & (w in B)) = c
        ca: (w in A) == any(w in T1(i) for i in nat) = c1
        for i in nat:
            m: (w in T(i)) == ((w in T1(i)) & (w in B)) = L.member_inter_iff
        e: any(w in T(i) for i in nat) == (any(w in T1(i) for i in nat) & (w in B)) = by(blast, m)
        cv: (w in C) == any(w in T(i) for i in nat) = by(auto, cc, ca, e)
    return extend_fdu_intro(t, dj, tl, cv, T=lambda i: T(i))


@theorem(theory='measure_extension')
def extend_fdu_inter(R: Set[Set[a]], A: Set[a], B: Set[a], C: Set[a]):
    h, fa, fb, c = given(is_semiring(R), extend_fdu(R, A), extend_fdu(R, B), all((w in C) == ((w in A) & (w in B)) for w in a))
    show(extend_fdu(R, C))
    T2, h2 = choose(extend_fdu_elim(fb))
    m, k2 = choose(h2)
    t2 = L.conjD1(k2)
    d2 = L.conjD1(L.conjD2(k2))
    l2 = L.conjD1(L.conjD2(L.conjD2(k2)))
    c2 = L.conjD2(L.conjD2(L.conjD2(k2)))

    def E(j: nat):
        return A & T2(j)

    for j in nat:
        for w in a:
            e1: (w in E(j)) == ((w in A) & (w in T2(j))) = L.member_inter_iff
        a1: T2(j) in R = t2
        f: extend_fdu(R, E(j)) = extend_fdu_inter_set(h, fa, a1, e1)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in E(i)) & (w in E(j)):
                    x: (w in E(i)) & (w in E(j))
                    mi: (w in E(i)) == ((w in A) & (w in T2(i))) = L.member_inter_iff
                    mj: (w in E(j)) == ((w in A) & (w in T2(j))) = L.member_inter_iff
                    x1: w in E(i) = L.conjD1(x)
                    x2: w in E(j) = L.conjD2(x)
                    y1: w in T2(i) = by(auto, mi, x1)
                    y2: w in T2(j) = by(auto, mj, x2)
                    both: (w in T2(i)) & (w in T2(j)) = L.conjI(y1, y2)
                    d = d2(i, j, w)
                    e: i == j = by(d, both)
                dj: implies((w in E(i)) & (w in E(j)), i == j) = by(auto, e)
    u = extend_fdu_unionn(h, f, dj, n=m, E=lambda j: E(j))
    for w in a:
        cc: (w in C) == ((w in A) & (w in B)) = c
        cb: (w in B) == any(w in T2(i) for i in nat) = c2
        em: (w in {w for w in a if any((k < m) & (w in E(k)) for k in nat)}) == any((k < m) & (w in E(k)) for k in nat) = L.member_collect
        if any((k < m) & (w in E(k)) for k in nat):
            k, hk = choose(any((k < m) & (w in E(k)) for k in nat))
            ek: w in E(k) = L.conjD2(hk)
            me: (w in E(k)) == ((w in A) & (w in T2(k))) = L.member_inter_iff
            y1: w in A = by(auto, me, ek)
            y2: w in T2(k) = by(auto, me, ek)
            ex3: any(w in T2(i) for i in nat) = by(y2, witness=k)
            y3: w in B = by(auto, cb, ex3)
            r1: (w in A) & (w in B) = L.conjI(y1, y3)
        if (w in A) & (w in B):
            x: (w in A) & (w in B)
            xa: w in A = L.conjD1(x)
            xb: w in B = L.conjD2(x)
            ex: any(w in T2(i) for i in nat) = by(auto, cb, xb)
            k, hk = choose(ex)
            if ~(k < m):
                z: ~(k < m)
                ge: m <= k = linarith(z)
                e: T2(k) == Set[a]() = by(l2, ge)
                y: w in Set[a]() = by(e, hk)
                emp: ~(w in Set[a]()) = L.member_empty
                bad: False = by(auto, y, emp)
            lt: k < m = by(auto, bad)
            me: (w in E(k)) == ((w in A) & (w in T2(k))) = L.member_inter_iff
            ek: w in E(k) = by(auto, me, xa, hk)
            r2: any((k < m) & (w in E(k)) for k in nat) = by(L.conjI(lt, ek), witness=k)
        q: (w in C) == (w in {w for w in a if any((k < m) & (w in E(k)) for k in nat)}) = by(auto, cc, em, r1, r2)
    eq: C == {w for w in a if any((k < m) & (w in E(k)) for k in nat)} = L.member_ext(q)
    return by(eq, u)


@theorem(theory='measure_extension')
def extend_fdu_diff_pair(R: Set[Set[a]], A: Set[a], B: Set[a], C: Set[a]):
    h, hA, hB, c = given(is_semiring(R), A in R, B in R, all((w in C) == ((w in A) & ~(w in B)) for w in a))
    show(extend_fdu(R, C))
    d = L.is_semiring_def(h)
    k = L.conjD2(L.conjD2(d))
    kk = k(A, B)
    ex: any(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (diff(A, B) == {w for w in a if any((i < n) & (w in T(i)) for i in nat)})) for n in nat) for T in setseqs) = by(kk, hA, hB)
    T1, h1 = choose(ex)
    n, k1 = choose(h1)
    t1 = L.conjD1(k1)
    d1 = L.conjD1(L.conjD2(k1))
    eq = L.conjD2(L.conjD2(k1))
    e0 = L.conjD1(extend_semi_parts(h))

    def T(i: nat):
        return T1(i) if i < n else Set[a]()

    for i in nat:
        if i < n:
            z: i < n
            v: T(i) == T1(i) = L.if_P1(z)
            a1: T1(i) in R = t1
            r1: T(i) in R = by(v, a1)
        else:
            z: ~(i < n)
            v: T(i) == Set[a]() = L.if_not_P1(z)
            r1: T(i) in R = by(v, e0)
        t: T(i) in R = r1
        if n <= i:
            le: n <= i
            z: ~(i < n) = linarith(le)
            r: T(i) == Set[a]() = L.if_not_P1(z)
        tl: implies(n <= i, T(i) == Set[a]()) = auto
    for i in nat:
        for w in a:
            if w in T(i):
                y: w in T(i)
                if ~(i < n):
                    z: ~(i < n)
                    v: T(i) == Set[a]() = L.if_not_P1(z)
                    y1: w in Set[a]() = by(v, y)
                    emp: ~(w in Set[a]()) = L.member_empty
                    bad: False = by(auto, y1, emp)
                lt: i < n = by(auto, bad)
                v: T(i) == T1(i) = L.if_P1(lt)
                y2: w in T1(i) = by(v, y)
                r: (i < n) & (w in T1(i)) = L.conjI(lt, y2)
            sd: implies(w in T(i), (i < n) & (w in T1(i))) = auto
    for i in nat:
        for j in nat:
            for w in a:
                if (w in T(i)) & (w in T(j)):
                    x: (w in T(i)) & (w in T(j))
                    x1: w in T(i) = L.conjD1(x)
                    x2: w in T(j) = L.conjD2(x)
                    s1 = sd(i, w)
                    s2 = sd(j, w)
                    y1: (i < n) & (w in T1(i)) = by(s1, x1)
                    y2: (j < n) & (w in T1(j)) = by(s2, x2)
                    both: (w in T1(i)) & (w in T1(j)) = L.conjI(L.conjD2(y1), L.conjD2(y2))
                    d = d1(i, j, w)
                    e: i == j = by(d, both)
                dj: implies((w in T(i)) & (w in T(j)), i == j) = by(auto, e)
    for w in a:
        cc: (w in C) == ((w in A) & ~(w in B)) = c
        m1: (w in diff(A, B)) == ((w in A) & ~(w in B)) = L.member_diff
        m2: (w in {w for w in a if any((i < n) & (w in T1(i)) for i in nat)}) == any((i < n) & (w in T1(i)) for i in nat) = L.member_collect
        m3: (w in diff(A, B)) == any((i < n) & (w in T1(i)) for i in nat) = by(eq, m2)
        if any(w in T(i) for i in nat):
            i, hi = choose(any(w in T(i) for i in nat))
            s1 = sd(i, w)
            y1: (i < n) & (w in T1(i)) = by(s1, hi)
            r1: any((i < n) & (w in T1(i)) for i in nat) = by(y1, witness=i)
        if any((i < n) & (w in T1(i)) for i in nat):
            i, hi = choose(any((i < n) & (w in T1(i)) for i in nat))
            v: T(i) == T1(i) = L.if_P1(L.conjD1(hi))
            y1: w in T1(i) = L.conjD2(hi)
            y2: w in T(i) = by(v, y1)
            r2: any(w in T(i) for i in nat) = by(y2, witness=i)
        cv: (w in C) == any(w in T(i) for i in nat) = by(auto, cc, m1, m3, r1, r2)
    return extend_fdu_intro(t, dj, tl, cv, T=lambda i: T(i))


@theorem(theory='measure_extension')
def extend_fdu_diff_set(R: Set[Set[a]], A: Set[a], B: Set[a], C: Set[a]):
    h, fa, hB, c = given(is_semiring(R), extend_fdu(R, A), B in R, all((w in C) == ((w in A) & ~(w in B)) for w in a))
    show(extend_fdu(R, C))
    T1, h1 = choose(extend_fdu_elim(fa))
    n, k1 = choose(h1)
    t1 = L.conjD1(k1)
    d1 = L.conjD1(L.conjD2(k1))
    l1 = L.conjD1(L.conjD2(L.conjD2(k1)))
    c1 = L.conjD2(L.conjD2(L.conjD2(k1)))

    def E(i: nat):
        return diff(T1(i), B)

    for i in nat:
        for w in a:
            e1: (w in E(i)) == ((w in T1(i)) & ~(w in B)) = L.member_diff
        a1: T1(i) in R = t1
        f: extend_fdu(R, E(i)) = extend_fdu_diff_pair(h, a1, hB, e1)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in E(i)) & (w in E(j)):
                    x: (w in E(i)) & (w in E(j))
                    mi: (w in E(i)) == ((w in T1(i)) & ~(w in B)) = L.member_diff
                    mj: (w in E(j)) == ((w in T1(j)) & ~(w in B)) = L.member_diff
                    x1: w in E(i) = L.conjD1(x)
                    x2: w in E(j) = L.conjD2(x)
                    y1: w in T1(i) = by(auto, mi, x1)
                    y2: w in T1(j) = by(auto, mj, x2)
                    both: (w in T1(i)) & (w in T1(j)) = L.conjI(y1, y2)
                    d = d1(i, j, w)
                    e: i == j = by(d, both)
                dj: implies((w in E(i)) & (w in E(j)), i == j) = by(auto, e)
    u = extend_fdu_unionn(h, f, dj, n=n, E=lambda i: E(i))
    for w in a:
        cc: (w in C) == ((w in A) & ~(w in B)) = c
        ca: (w in A) == any(w in T1(i) for i in nat) = c1
        em: (w in {w for w in a if any((k < n) & (w in E(k)) for k in nat)}) == any((k < n) & (w in E(k)) for k in nat) = L.member_collect
        if any((k < n) & (w in E(k)) for k in nat):
            k, hk = choose(any((k < n) & (w in E(k)) for k in nat))
            ek: w in E(k) = L.conjD2(hk)
            me: (w in E(k)) == ((w in T1(k)) & ~(w in B)) = L.member_diff
            y1: w in T1(k) = by(auto, me, ek)
            y2: ~(w in B) = by(auto, me, ek)
            ex1: any(w in T1(i) for i in nat) = by(y1, witness=k)
            y3: w in A = by(auto, ca, ex1)
            r1: (w in A) & ~(w in B) = L.conjI(y3, y2)
        if (w in A) & ~(w in B):
            x: (w in A) & ~(w in B)
            xa: w in A = L.conjD1(x)
            xb: ~(w in B) = L.conjD2(x)
            ex: any(w in T1(i) for i in nat) = by(auto, ca, xa)
            k, hk = choose(ex)
            if ~(k < n):
                z: ~(k < n)
                ge: n <= k = linarith(z)
                e: T1(k) == Set[a]() = by(l1, ge)
                y: w in Set[a]() = by(e, hk)
                emp: ~(w in Set[a]()) = L.member_empty
                bad: False = by(auto, y, emp)
            lt: k < n = by(auto, bad)
            me: (w in E(k)) == ((w in T1(k)) & ~(w in B)) = L.member_diff
            ek: w in E(k) = by(auto, me, xb, hk)
            r2: any((k < n) & (w in E(k)) for k in nat) = by(L.conjI(lt, ek), witness=k)
        q: (w in C) == (w in {w for w in a if any((k < n) & (w in E(k)) for k in nat)}) = by(auto, cc, em, r1, r2)
    eq: C == {w for w in a if any((k < n) & (w in E(k)) for k in nat)} = L.member_ext(q)
    return by(eq, u)


@theorem(theory='measure_extension')
def extend_fdu_minus(R: Set[Set[a]], A: Set[a], S: Fn[nat, Set[a]], C: Set[a], n: nat):
    "A finite disjoint union of sets of R minus finitely many sets of R is again one."
    h, fa, hS = given(is_semiring(R), extend_fdu(R, A), all(S(k) in R for k in nat))
    show(extend_fdu(R, {w for w in a if (w in A) & ~any((k < n) & (w in S(k)) for k in nat)}))
    match n:
        case 0:
            for w in a:
                e1: (w in {w for w in a if (w in A) & ~any((k < 0) & (w in S(k)) for k in nat)}) == ((w in A) & ~any((k < 0) & (w in S(k)) for k in nat)) = L.member_collect
                if any((k < 0) & (w in S(k)) for k in nat):
                    k, hk = choose(any((k < 0) & (w in S(k)) for k in nat))
                    b: False = linarith(L.conjD1(hk))
                e: (w in {w for w in a if (w in A) & ~any((k < 0) & (w in S(k)) for k in nat)}) == (w in A) = by(auto, e1, b)
            q: {w for w in a if (w in A) & ~any((k < 0) & (w in S(k)) for k in nat)} == A = L.member_ext(e)
            return by(q, fa)
        case Suc(j):
            ih = extend_fdu_minus(R, A, S, C, j)
            sj: S(j) in R = hS
            for w in a:
                e1: (w in {w for w in a if (w in A) & ~any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in A) & ~any((k < Suc(j)) & (w in S(k)) for k in nat)) = L.member_collect
                e2: (w in {w for w in a if (w in A) & ~any((k < j) & (w in S(k)) for k in nat)}) == ((w in A) & ~any((k < j) & (w in S(k)) for k in nat)) = L.member_collect
                e3: any((k < Suc(j)) & (w in S(k)) for k in nat) == (any((k < j) & (w in S(k)) for k in nat) | (w in S(j))) = L.measure_ex_below_step(Q=lambda k: w in S(k))
                c: (w in {w for w in a if (w in A) & ~any((k < Suc(j)) & (w in S(k)) for k in nat)}) == ((w in {w for w in a if (w in A) & ~any((k < j) & (w in S(k)) for k in nat)}) & ~(w in S(j))) = by(auto, e1, e2, e3)
            f = extend_fdu_diff_set(h, ih, sj, c)
            sk: Suc(j) == j + 1 = linarith
            return by(sk, f)


@theorem(theory='measure_extension')
def extend_fdu_cover(R: Set[Set[a]], S: Fn[nat, Set[a]], n: nat):
    "A finite union of sets of R is a finite disjoint union of sets of R."
    h, hS = given(is_semiring(R), all(S(k) in R for k in nat))
    show(extend_fdu(R, {w for w in a if any((k < n) & (w in S(k)) for k in nat)}))

    def E(k: nat):
        return diff(S(k), {w for w in a if any((l < k) & (w in S(l)) for l in nat)})

    for k in nat:
        sk: S(k) in R = hS
        f1 = extend_fdu_single(h, sk)
        m = extend_fdu_minus(h, f1, hS, C=Set[a](), n=k)
        for w in a:
            e1: (w in E(k)) == ((w in S(k)) & ~(w in {w for w in a if any((l < k) & (w in S(l)) for l in nat)})) = L.member_diff
            e2: (w in {w for w in a if any((l < k) & (w in S(l)) for l in nat)}) == any((l < k) & (w in S(l)) for l in nat) = L.member_collect
            e3: (w in {w for w in a if (w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat)}) == ((w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat)) = L.member_collect
            e: (w in E(k)) == (w in {w for w in a if (w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat)}) = by(auto, e1, e2, e3)
        q: E(k) == {w for w in a if (w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat)} = L.member_ext(e)
        f: extend_fdu(R, E(k)) = by(q, m)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in E(i)) & (w in E(j)):
                    x: (w in E(i)) & (w in E(j))
                    x1: w in E(i) = L.conjD1(x)
                    x2: w in E(j) = L.conjD2(x)
                    y1: ~(i < j) = L.measure_new_apart(x1, x2)
                    y2: ~(j < i) = L.measure_new_apart(x2, x1)
                    e: i == j = linarith(y1, y2)
                dj: implies((w in E(i)) & (w in E(j)), i == j) = by(auto, e)
    u = extend_fdu_unionn(h, f, dj, n=n, E=lambda k: E(k))
    for w in a:
        em: (w in {w for w in a if any((k < n) & (w in E(k)) for k in nat)}) == any((k < n) & (w in E(k)) for k in nat) = L.member_collect
        em2: (w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == any((k < n) & (w in S(k)) for k in nat) = L.member_collect
        if any((k < n) & (w in E(k)) for k in nat):
            k, hk = choose(any((k < n) & (w in E(k)) for k in nat))
            me: (w in E(k)) == ((w in S(k)) & ~(w in {w for w in a if any((l < k) & (w in S(l)) for l in nat)})) = L.member_diff
            ek: w in E(k) = L.conjD2(hk)
            y1: w in S(k) = by(auto, me, ek)
            r1: any((k < n) & (w in S(k)) for k in nat) = by(L.conjI(L.conjD1(hk), y1), witness=k)
        if any((k < n) & (w in S(k)) for k in nat):
            k0, h0 = choose(any((k < n) & (w in S(k)) for k in nat))
            h00: w in S(k0) = L.conjD2(h0)
            fi: any((w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat) for k in nat) = L.first_index(h00, Q=lambda k: w in S(k))
            k, hk = choose(fi)
            first: w in S(k) = L.conjD1(hk)
            nob: ~any((l < k) & (w in S(l)) for l in nat) = L.conjD2(hk)
            if ~(k < n):
                z: ~(k < n)
                lt: k0 < k = linarith(z, L.conjD1(h0))
                bad0: any((l < k) & (w in S(l)) for l in nat) = by(L.conjI(lt, h00), witness=k0)
                bad: False = by(auto, bad0, nob)
            ltk: k < n = by(auto, bad)
            me: (w in E(k)) == ((w in S(k)) & ~(w in {w for w in a if any((l < k) & (w in S(l)) for l in nat)})) = L.member_diff
            mc: (w in {w for w in a if any((l < k) & (w in S(l)) for l in nat)}) == any((l < k) & (w in S(l)) for l in nat) = L.member_collect
            ek: w in E(k) = by(auto, me, mc, first, nob)
            r2: any((k < n) & (w in E(k)) for k in nat) = by(L.conjI(ltk, ek), witness=k)
        q: (w in {w for w in a if any((k < n) & (w in S(k)) for k in nat)}) == (w in {w for w in a if any((k < n) & (w in E(k)) for k in nat)}) = by(auto, em, em2, r1, r2)
    eq: {w for w in a if any((k < n) & (w in S(k)) for k in nat)} == {w for w in a if any((k < n) & (w in E(k)) for k in nat)} = L.member_ext(q)
    return by(eq, u)


@theorem(theory='measure_extension')
def extend_pre_parts(R: Set[Set[a]], p: "'a set ⇒ real"):
    h = given(is_premeasure(R, p))
    show(is_semiring(R) & ((p(Set[a]()) == 0) & all(implies(A in R, 0 <= p(A)) for A in sets)))
    d = L.is_premeasure_def(h)
    s: is_semiring(R) = L.conjD1(d)
    z: p(Set[a]()) == 0 = L.conjD1(L.conjD2(d))
    n = L.conjD1(L.conjD2(L.conjD2(d)))
    for A in sets:
        if A in R:
            x: A in R
            r: 0 <= p(A) = by(n, x)
    return L.conjI(s, L.conjI(z, r))


@theorem(theory='measure_extension')
def extend_psum_stable(v: Fn[nat, real], m: nat, k: nat):
    "Partial sums stay the same after the last nonzero term."
    z = given(all(implies(m <= i, v(i) == 0) for i in nat))
    show(psum(v, m + k) == psum(v, m))
    match k:
        case 0:
            e: m + 0 == m = linarith
            r0: psum(v, m + 0) == psum(v, m) = by(e)
            return r0
        case Suc(j):
            ih = extend_psum_stable(v, m, j)
            le: m <= m + j = linarith
            vz: v(m + j) == 0 = by(z, le)
            ps: psum(v, Suc(m + j)) == psum(v, m + j) + v(m + j) = L.psum_def_2
            r: psum(v, Suc(m + j)) == psum(v, m) = linarith(ps, vz, ih)
            sk: Suc(m + j) == m + (j + 1) = linarith
            return by(sk, r)


@theorem(theory='measure_extension')
def extend_pre_finite(R: Set[Set[a]], p: "'a set ⇒ real", S: Fn[nat, Set[a]], U: Set[a], m: nat):
    "A premeasure is finitely additive."
    h, hS, dj, tail, hU, c = given(is_premeasure(R, p), all(S(k) in R for k in nat), all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), all(implies(m <= i, S(i) == Set[a]()) for i in nat), U in R, all((w in U) == any(w in S(i) for i in nat) for w in a))
    show(p(U) == psum(lambda k: p(S(k)), m))
    d = L.is_premeasure_def(h)
    add = L.conjD2(L.conjD2(L.conjD2(d)))
    pz = L.conjD1(L.conjD2(extend_pre_parts(h)))
    for w in a:
        c1: (w in {w for w in a if any(w in S(i) for i in nat)}) == any(w in S(i) for i in nat) = L.member_collect
        c2: (w in U) == any(w in S(i) for i in nat) = c
        e: (w in {w for w in a if any(w in S(i) for i in nat)}) == (w in U) = by(auto, c1, c2)
    q: {w for w in a if any(w in S(i) for i in nat)} == U = L.member_ext(e)
    inR: {w for w in a if any(w in S(i) for i in nat)} in R = by(q, hU)
    add1 = add(S)
    lim: seq_lim(psum(lambda n: p(S(n))), p({w for w in a if any(w in S(i) for i in nat)})) = by(add1, hS, dj, inR)
    for i in nat:
        if m <= i:
            le: m <= i
            e2: S(i) == Set[a]() = by(tail, le)
            r: p(S(i)) == 0 = by(e2, pz)
        z: implies(m <= i, p(S(i)) == 0) = auto
    for n in nat:
        if m <= n:
            le: m <= n
            st = extend_psum_stable(z, k=n - m, v=lambda k: p(S(k)))
            nn: m + (n - m) == n = linarith(le)
            r: psum(lambda k: p(S(k)), n) == psum(lambda k: p(S(k)), m) = by(nn, st)
        ev: implies(m <= n, psum(lambda k: p(S(k)), n) == psum(lambda k: p(S(k)), m)) = auto
    l1: seq_lim(psum(lambda k: p(S(k))), psum(lambda k: p(S(k)), m)) = L.seq_lim_eventually(ev)
    r: p({w for w in a if any(w in S(i) for i in nat)}) == psum(lambda k: p(S(k)), m) = L.seq_lim_unique(lim, l1)
    return by(q, r)


@theorem(theory='measure_extension')
def extend_pre_sub(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], T: Fn[nat, Set[a]], n: nat, k: nat):
    "Disjoint sets of the semiring inside one of its sets have together at most its measure."
    h, hA, hT, dj, tail, sub = given(is_premeasure(R, p), A in R, all(T(i) in R for i in nat), all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a), all(implies(n <= i, T(i) == Set[a]()) for i in nat), all(implies(w in T(i), w in A) for i in nat for w in a))
    show(psum(lambda i: p(T(i)), k) <= p(A))
    s = L.conjD1(extend_pre_parts(h))
    pz = L.conjD1(L.conjD2(extend_pre_parts(h)))
    pn = L.conjD2(L.conjD2(extend_pre_parts(h)))
    fa = extend_fdu_single(s, hA)
    mn = extend_fdu_minus(s, fa, hT, C=Set[a](), n=n)
    V, h1 = choose(extend_fdu_elim(mn))
    m, k1 = choose(h1)
    v1 = L.conjD1(k1)
    v2 = L.conjD1(L.conjD2(k1))
    v3 = L.conjD1(L.conjD2(L.conjD2(k1)))
    v4 = L.conjD2(L.conjD2(L.conjD2(k1)))

    def W(i: nat):
        return T(i) if i < n else V(i - n)

    for i in nat:
        if i < n:
            z: i < n
            e: W(i) == T(i) = L.if_P1(z)
            a1: T(i) in R = hT
            r1: W(i) in R = by(e, a1)
        else:
            z: ~(i < n)
            e: W(i) == V(i - n) = L.if_not_P1(z)
            a2: V(i - n) in R = v1
            r1: W(i) in R = by(e, a2)
        wR: W(i) in R = r1
        if n + m <= i:
            le: n + m <= i
            z: ~(i < n) = linarith(le)
            e: W(i) == V(i - n) = L.if_not_P1(z)
            ge: m <= i - n = linarith(le)
            e2: V(i - n) == Set[a]() = by(v3, ge)
            r: W(i) == Set[a]() = by(e, e2)
        wt: implies(n + m <= i, W(i) == Set[a]()) = auto
    for i in nat:
        for w in a:
            if w in W(i):
                y: w in W(i)
                if i < n:
                    z: i < n
                    e: W(i) == T(i) = L.if_P1(z)
                    y1: w in T(i) = by(e, y)
                    ina: w in A = by(sub, y1)
                    s1: ((i < n) & (w in T(i))) | (~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = by(auto, L.conjI(z, y1))
                else:
                    z: ~(i < n)
                    e: W(i) == V(i - n) = L.if_not_P1(z)
                    y2: w in V(i - n) = by(e, y)
                    ex: any(w in V(j) for j in nat) = by(y2, witness=i - n)
                    inU: w in {w for w in a if (w in A) & ~any((k < n) & (w in T(k)) for k in nat)} = by(v4, ex)
                    c1: (w in {w for w in a if (w in A) & ~any((k < n) & (w in T(k)) for k in nat)}) == ((w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = L.member_collect
                    both: (w in A) & ~any((k < n) & (w in T(k)) for k in nat) = by(auto, c1, inU)
                    side: ~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat) = L.conjI(L.conjI(L.conjI(z, y2), L.conjD1(both)), L.conjD2(both))
                    s1: ((i < n) & (w in T(i))) | (~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = by(auto, side)
                sd0: ((i < n) & (w in T(i))) | (~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = s1
            sd: implies(w in W(i), ((i < n) & (w in T(i))) | (~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat))) = auto
    for i in nat:
        for j in nat:
            for w in a:
                if (w in W(i)) & (w in W(j)):
                    x: (w in W(i)) & (w in W(j))
                    x1: w in W(i) = L.conjD1(x)
                    x2: w in W(j) = L.conjD2(x)
                    f1 = sd(i, w)
                    f2 = sd(j, w)
                    s1: ((i < n) & (w in T(i))) | (~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = by(f1, x1)
                    s2: ((j < n) & (w in T(j))) | (~(j < n) & (w in V(j - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = by(f2, x2)
                    if (i < n) & (w in T(i)):
                        p1: (i < n) & (w in T(i))
                        if (j < n) & (w in T(j)):
                            p2: (j < n) & (w in T(j))
                            both: (w in T(i)) & (w in T(j)) = L.conjI(L.conjD2(p1), L.conjD2(p2))
                            d = dj(i, j, w)
                            e1: i == j = by(d, both)
                        else:
                            np: ~((j < n) & (w in T(j)))
                            q: ~(j < n) & (w in V(j - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat) = by(auto, s2, np)
                            ex: any((k < n) & (w in T(k)) for k in nat) = by(p1, witness=i)
                            bad: False = by(auto, ex, L.conjD2(q))
                            e1: i == j = by(auto, bad)
                        r1: i == j = e1
                    else:
                        np: ~((i < n) & (w in T(i)))
                        q: ~(i < n) & (w in V(i - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat) = by(auto, s1, np)
                        if (j < n) & (w in T(j)):
                            p2: (j < n) & (w in T(j))
                            ex: any((k < n) & (w in T(k)) for k in nat) = by(p2, witness=j)
                            bad: False = by(auto, ex, L.conjD2(q))
                            e2: i == j = by(auto, bad)
                        else:
                            np2: ~((j < n) & (w in T(j)))
                            q2: ~(j < n) & (w in V(j - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat) = by(auto, s2, np2)
                            vi: w in V(i - n) = L.conjD2(L.conjD1(L.conjD1(q)))
                            vj: w in V(j - n) = L.conjD2(L.conjD1(L.conjD1(q2)))
                            both: (w in V(i - n)) & (w in V(j - n)) = L.conjI(vi, vj)
                            d = v2(i - n, j - n, w)
                            eq: i - n == j - n = by(d, both)
                            ni: ~(i < n) = L.conjD1(L.conjD1(L.conjD1(q)))
                            nj: ~(j < n) = L.conjD1(L.conjD1(L.conjD1(q2)))
                            e2: i == j = linarith(eq, ni, nj)
                        r1: i == j = e2
                    f: i == j = r1
                wd: implies((w in W(i)) & (w in W(j)), i == j) = by(auto, f)
    for w in a:
        cu: (w in {w for w in a if (w in A) & ~any((k < n) & (w in T(k)) for k in nat)}) == ((w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = L.member_collect
        if w in A:
            y: w in A
            if any((k < n) & (w in T(k)) for k in nat):
                ex: any((k < n) & (w in T(k)) for k in nat)
                k0, hk = choose(ex)
                lt: k0 < n = L.conjD1(hk)
                e: W(k0) == T(k0) = L.if_P1(lt)
                t0: w in T(k0) = L.conjD2(hk)
                y1: w in W(k0) = by(e, t0)
                got: any(w in W(i) for i in nat) = by(y1, witness=k0)
            else:
                ne: ~any((k < n) & (w in T(k)) for k in nat)
                inU: w in {w for w in a if (w in A) & ~any((k < n) & (w in T(k)) for k in nat)} = by(auto, cu, y, ne)
                ex2: any(w in V(j) for j in nat) = by(v4, inU)
                j0, hj = choose(ex2)
                nl: ~(j0 + n < n) = linarith
                e: W(j0 + n) == V(j0 + n - n) = L.if_not_P1(nl)
                ee: j0 + n - n == j0 = linarith
                e3: W(j0 + n) == V(j0) = by(e, ee)
                y1: w in W(j0 + n) = by(e3, hj)
                got: any(w in W(i) for i in nat) = by(y1, witness=j0 + n)
        if any(w in W(i) for i in nat):
            i0, hi = choose(any(w in W(i) for i in nat))
            f3 = sd(i0, w)
            s: ((i0 < n) & (w in T(i0))) | (~(i0 < n) & (w in V(i0 - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat)) = by(f3, hi)
            if (i0 < n) & (w in T(i0)):
                p1: (i0 < n) & (w in T(i0))
                t0: w in T(i0) = L.conjD2(p1)
                back1: w in A = by(sub, t0)
            else:
                np: ~((i0 < n) & (w in T(i0)))
                q: ~(i0 < n) & (w in V(i0 - n)) & (w in A) & ~any((k < n) & (w in T(k)) for k in nat) = by(auto, s, np)
                back1: w in A = L.conjD2(L.conjD1(q))
            back: w in A = back1
        cov: (w in A) == any(w in W(i) for i in nat) = by(auto, got, back)
    whole = extend_pre_finite(h, wR, wd, wt, hA, cov, S=lambda i: W(i), m=n + m)
    for i in nat:
        if i < n:
            z: i < n
            e: W(i) == T(i) = L.if_P1(z)
            r0: p(W(i)) == p(T(i)) = by(e)
            v5: (p(T(i)) if i < n else p(V(i - n))) == p(T(i)) = L.if_P1(z)
            r1: p(W(i)) == (p(T(i)) if i < n else p(V(i - n))) = linarith(r0, v5)
        else:
            z: ~(i < n)
            e: W(i) == V(i - n) = L.if_not_P1(z)
            r0: p(W(i)) == p(V(i - n)) = by(e)
            v5: (p(T(i)) if i < n else p(V(i - n))) == p(V(i - n)) = L.if_not_P1(z)
            r1: p(W(i)) == (p(T(i)) if i < n else p(V(i - n))) = linarith(r0, v5)
        pt: p(W(i)) == (p(T(i)) if i < n else p(V(i - n))) = r1
    c1: psum(lambda i: p(W(i)), n + m) == psum(lambda i: p(T(i)) if i < n else p(V(i - n)), n + m) = L.psum_cong(pt)
    c2: psum(lambda i: p(T(i)) if i < n else p(V(i - n)), n + m) == psum(lambda i: p(T(i)), n) + psum(lambda i: p(V(i)), m) = L.psum_concat
    for i in nat:
        a1: V(i) in R = v1
        nv: 0 <= p(V(i)) = by(pn, a1)
        a2: T(i) in R = hT
        nt: 0 <= p(T(i)) = by(pn, a2)
    pv: 0 <= psum(lambda i: p(V(i)), m) = L.psum_nonneg(nv)
    top: psum(lambda i: p(T(i)), n) <= p(A) = linarith(whole, c1, c2, pv)
    if k <= n:
        le: k <= n
        for i in nat:
            a2: T(i) in R = hT
            nt: 0 <= p(T(i)) = by(pn, a2)
            st: psum(lambda i: p(T(i)), Suc(i)) == psum(lambda i: p(T(i)), i) + p(T(i)) = L.psum_def_2
            inc: psum(lambda i: p(T(i)), i) <= psum(lambda i: p(T(i)), Suc(i)) = linarith(st, nt)
        g: psum(lambda i: p(T(i)), k) <= psum(lambda i: p(T(i)), k + (n - k)) = L.increasing_steps(inc)
        nn: k + (n - k) == n = linarith(le)
        g2: psum(lambda i: p(T(i)), k) <= psum(lambda i: p(T(i)), n) = by(nn, g)
        r1: psum(lambda i: p(T(i)), k) <= p(A) = linarith(g2, top)
    else:
        le: ~(k <= n)
        for i in nat:
            if n <= i:
                ge: n <= i
                e: T(i) == Set[a]() = by(tail, ge)
                z0: p(T(i)) == 0 = by(e, pz)
            tz: implies(n <= i, p(T(i)) == 0) = auto
        st = extend_psum_stable(tz, k=k - n, v=lambda i: p(T(i)))
        kk: n + (k - n) == k = linarith(le)
        st2: psum(lambda i: p(T(i)), k) == psum(lambda i: p(T(i)), n) = by(kk, st)
        r1: psum(lambda i: p(T(i)), k) <= p(A) = linarith(st2, top)
    return r1


@theorem(theory='measure_extension')
def extend_pre_mono(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], B: Set[a]):
    h, hA, hB, sub = given(is_premeasure(R, p), A in R, B in R, all(implies(w in A, w in B) for w in a))
    show(p(A) <= p(B))
    s = L.conjD1(extend_pre_parts(h))
    pz = L.conjD1(L.conjD2(extend_pre_parts(h)))
    e0 = L.conjD1(extend_semi_parts(s))

    def T(i: nat):
        return A if i == 0 else Set[a]()

    for i in nat:
        if i == 0:
            z: i == 0
            v: T(i) == A = L.if_P1(z)
            t1: T(i) in R = by(v, hA)
            nb: ~(1 <= i) = linarith(z)
            tl1: implies(1 <= i, T(i) == Set[a]()) = by(auto, nb)
        else:
            z: ~(i == 0)
            v: T(i) == Set[a]() = L.if_not_P1(z)
            t1: T(i) in R = by(v, e0)
            tl1: implies(1 <= i, T(i) == Set[a]()) = by(auto, v)
        t: T(i) in R = t1
        tl: implies(1 <= i, T(i) == Set[a]()) = tl1
    for i in nat:
        for w in a:
            if w in T(i):
                y: w in T(i)
                if ~(i == 0):
                    z: ~(i == 0)
                    v: T(i) == Set[a]() = L.if_not_P1(z)
                    y1: w in Set[a]() = by(v, y)
                    em: ~(w in Set[a]()) = L.member_empty
                    bad: False = by(auto, y1, em)
                i0: i == 0 = by(auto, bad)
                v: T(i) == A = L.if_P1(i0)
                ya: w in A = by(v, y)
                yb: w in B = by(sub, ya)
            tb: implies(w in T(i), w in B) = auto
    for i in nat:
        for j in nat:
            for w in a:
                if (w in T(i)) & (w in T(j)):
                    x: (w in T(i)) & (w in T(j))
                    em: ~(w in Set[a]()) = L.member_empty
                    if ~(i == 0):
                        z: ~(i == 0)
                        v: T(i) == Set[a]() = L.if_not_P1(z)
                        x1: w in T(i) = L.conjD1(x)
                        y: w in Set[a]() = by(v, x1)
                        b1: False = by(auto, y, em)
                    if ~(j == 0):
                        z: ~(j == 0)
                        v: T(j) == Set[a]() = L.if_not_P1(z)
                        x2: w in T(j) = L.conjD2(x)
                        y: w in Set[a]() = by(v, x2)
                        b2: False = by(auto, y, em)
                    i0: i == 0 = by(auto, b1)
                    j0: j == 0 = by(auto, b2)
                    ij: i == j = linarith(i0, j0)
                dj: implies((w in T(i)) & (w in T(j)), i == j) = by(auto, ij)
    r = extend_pre_sub(h, hB, t, dj, tl, tb, k=Suc(0), T=lambda i: T(i), n=1)
    s1: psum(lambda i: p(T(i)), Suc(0)) == psum(lambda i: p(T(i)), 0) + p(T(0)) = L.psum_def_2
    s0: psum(lambda i: p(T(i)), 0) == 0 = L.psum_def_1
    v0: T(0) == A = L.if_P1
    v1: p(T(0)) == p(A) == p(A) = by(v0, L.eq_refl)
    s2: psum(lambda i: p(T(i)), Suc(0)) == p(A) = linarith(s1, s0, v1)
    return linarith(r, s2)


@theorem(theory='measure_extension')
def extend_pre_layer(R: Set[Set[a]], A: Set[a], S: Fn[nat, Set[a]], n: nat):
    "The points of A that are covered first by the n-th set, as disjoint sets of the semiring."
    h, hA, hS = given(is_semiring(R), A in R, all(S(k) in R for k in nat))
    show(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (any(all(implies(m <= i, T(i) == Set[a]()) for i in nat) for m in nat) & all(any(w in T(i) for i in nat) == ((w in A) & ((w in S(n)) & ~any((k < n) & (w in S(k)) for k in nat))) for w in a))) for T in setseqs))
    cl = L.conjD2(extend_semi_parts(h))
    sn: S(n) in R = hS
    both: (A in R) & (S(n) in R) = L.conjI(hA, sn)
    k = cl(A, S(n))
    inR: A & S(n) in R = by(k, both)
    f1 = extend_fdu_single(h, inR)
    f2 = extend_fdu_minus(h, f1, hS, C=Set[a](), n=n)
    T1, h1 = choose(extend_fdu_elim(f2))
    m, k1 = choose(h1)
    t1 = L.conjD1(k1)
    d1 = L.conjD1(L.conjD2(k1))
    l1 = L.conjD1(L.conjD2(L.conjD2(k1)))
    c1 = L.conjD2(L.conjD2(L.conjD2(k1)))
    ex: any(all(implies(m2 <= i, T1(i) == Set[a]()) for i in nat) for m2 in nat) = by(l1, witness=m)
    for w in a:
        c2: (w in {w for w in a if (w in A & S(n)) & ~any((k < n) & (w in S(k)) for k in nat)}) == ((w in A & S(n)) & ~any((k < n) & (w in S(k)) for k in nat)) = L.member_collect
        c3: (w in A & S(n)) == ((w in A) & (w in S(n))) = L.member_inter_iff
        c4: (w in {w for w in a if (w in A & S(n)) & ~any((k < n) & (w in S(k)) for k in nat)}) == any(w in T1(i) for i in nat) = c1
        c5: any(w in T1(i) for i in nat) == ((w in A) & ((w in S(n)) & ~any((k < n) & (w in S(k)) for k in nat))) = by(auto, c2, c3, c4)
    both2 = L.conjI(t1, L.conjI(d1, L.conjI(ex, c5)))
    return by(both2, witness=lambda i: T1(i))


@theorem(theory='measure_extension')
def extend_pre_subadd(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], S: Fn[nat, Set[a]], b: real):
    "A premeasure is countably subadditive."
    h, hA, hS, cov, bd = given(is_premeasure(R, p), A in R, all(S(k) in R for k in nat), all(implies(w in A, any(w in S(n) for n in nat)) for w in a), all(psum(lambda i: p(S(i)), k) <= b for k in nat))
    show(p(A) <= b)
    s = L.conjD1(extend_pre_parts(h))
    pn = L.conjD2(L.conjD2(extend_pre_parts(h)))
    d = L.is_premeasure_def(h)
    add = L.conjD2(L.conjD2(L.conjD2(d)))
    for n in nat:
        q = extend_pre_layer(s, hA, hS, n=n)
    sk: any(all(all(V(n)(i) in R for i in nat) & (all(implies((w in V(n)(i)) & (w in V(n)(j)), i == j) for i in nat for j in nat for w in a) & (any(all(implies(m <= i, V(n)(i) == Set[a]()) for i in nat) for m in nat) & all(any(w in V(n)(i) for i in nat) == ((w in A) & ((w in S(n)) & ~any((k < n) & (w in S(k)) for k in nat))) for w in a))) for n in nat) for V in setsqs) = by(L.skolem_thm, q)
    V, hV = choose(sk)
    for n in nat:
        hv = hV(n)
        vt: all(V(n)(i) in R for i in nat) = L.conjD1(hv)
        vd: all(implies((w in V(n)(i)) & (w in V(n)(j)), i == j) for i in nat for j in nat for w in a) = L.conjD1(L.conjD2(hv))
        vl: any(all(implies(m <= i, V(n)(i) == Set[a]()) for i in nat) for m in nat) = L.conjD1(L.conjD2(L.conjD2(hv)))
        vc: all(any(w in V(n)(i) for i in nat) == ((w in A) & ((w in S(n)) & ~any((k < n) & (w in S(k)) for k in nat))) for w in a) = L.conjD2(L.conjD2(L.conjD2(hv)))

    def W(k: nat):
        return V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k)))

    for k in nat:
        wR: W(k) in R = vt(pair_fst(extend_walk(k)), pair_snd(extend_walk(k)))
    for k in nat:
        for l in nat:
            for w in a:
                if (w in W(k)) & (w in W(l)):
                    x: (w in W(k)) & (w in W(l))
                    x1: w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k))) = L.conjD1(x)
                    x2: w in V(pair_fst(extend_walk(l)))(pair_snd(extend_walk(l))) = L.conjD2(x)
                    e1: any(w in V(pair_fst(extend_walk(k)))(i) for i in nat) = by(x1, witness=pair_snd(extend_walk(k)))
                    e2: any(w in V(pair_fst(extend_walk(l)))(i) for i in nat) = by(x2, witness=pair_snd(extend_walk(l)))
                    c1 = vc(pair_fst(extend_walk(k)))
                    c2 = vc(pair_fst(extend_walk(l)))
                    y1: (w in A) & ((w in S(pair_fst(extend_walk(k)))) & ~any((m < pair_fst(extend_walk(k))) & (w in S(m)) for m in nat)) = by(auto, c1, e1)
                    y2: (w in A) & ((w in S(pair_fst(extend_walk(l)))) & ~any((m < pair_fst(extend_walk(l))) & (w in S(m)) for m in nat)) = by(auto, c2, e2)
                    if pair_fst(extend_walk(k)) < pair_fst(extend_walk(l)):
                        lt: pair_fst(extend_walk(k)) < pair_fst(extend_walk(l))
                        z: any((m < pair_fst(extend_walk(l))) & (w in S(m)) for m in nat) = by(L.conjI(lt, L.conjD1(L.conjD2(y1))), witness=pair_fst(extend_walk(k)))
                        bad: False = by(auto, z, L.conjD2(L.conjD2(y2)))
                    if pair_fst(extend_walk(l)) < pair_fst(extend_walk(k)):
                        lt: pair_fst(extend_walk(l)) < pair_fst(extend_walk(k))
                        z: any((m < pair_fst(extend_walk(k))) & (w in S(m)) for m in nat) = by(L.conjI(lt, L.conjD1(L.conjD2(y2))), witness=pair_fst(extend_walk(l)))
                        bad2: False = by(auto, z, L.conjD2(L.conjD2(y1)))
                    n1: ~(pair_fst(extend_walk(k)) < pair_fst(extend_walk(l))) = by(auto, bad)
                    n2: ~(pair_fst(extend_walk(l)) < pair_fst(extend_walk(k))) = by(auto, bad2)
                    ef: pair_fst(extend_walk(k)) == pair_fst(extend_walk(l)) = linarith(n1, n2)
                    x3: w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(l))) = by(ef, x2)
                    both: (w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k)))) & (w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(l)))) = L.conjI(x1, x3)
                    dd = vd(pair_fst(extend_walk(k)), pair_snd(extend_walk(k)), pair_snd(extend_walk(l)), w)
                    eg: pair_snd(extend_walk(k)) == pair_snd(extend_walk(l)) = by(auto, dd, both)
                    r: k == l = extend_walk_inj(ef, eg)
                dj: implies((w in W(k)) & (w in W(l)), k == l) = by(auto, r)
    for w in a:
        if w in A:
            y: w in A
            ex: any(w in S(n) for n in nat) = by(cov, y)
            n0, h0 = choose(ex)
            fi: any((w in S(k)) & ~any((l < k) & (w in S(l)) for l in nat) for k in nat) = L.first_index(h0, Q=lambda k: w in S(k))
            n, hn = choose(fi)
            c1 = vc(n)
            z: (w in A) & ((w in S(n)) & ~any((k < n) & (w in S(k)) for k in nat)) = L.conjI(y, hn)
            e: any(w in V(n)(i) for i in nat) = by(auto, c1, z)
            i, hi = choose(e)
            le0: i <= n + i = linarith
            wk: any((pair_fst(extend_walk(k)) == (n + i) - i) & (pair_snd(extend_walk(k)) == i) for k in nat) = extend_walk_surj(le0, s=n + i, j=i)
            k, hk = choose(wk)
            kk: (n + i) - i == n = linarith
            h1: pair_fst(extend_walk(k)) == (n + i) - i = L.conjD1(hk)
            e1: pair_fst(extend_walk(k)) == n = linarith(h1, kk)
            e2: pair_snd(extend_walk(k)) == i = L.conjD2(hk)
            wq: w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k))) = by(e1, e2, hi)
            got: any(w in W(k) for k in nat) = by(wq, witness=k)
        if any(w in W(k) for k in nat):
            k, hk = choose(any(w in W(k) for k in nat))
            hw: w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k))) = hk
            e1x: any(w in V(pair_fst(extend_walk(k)))(i) for i in nat) = by(hw, witness=pair_snd(extend_walk(k)))
            c2 = vc(pair_fst(extend_walk(k)))
            yy: (w in A) & ((w in S(pair_fst(extend_walk(k)))) & ~any((m < pair_fst(extend_walk(k))) & (w in S(m)) for m in nat)) = by(auto, c2, e1x)
            back: w in A = L.conjD1(yy)
        cu: (w in {w for w in a if any(w in W(k) for k in nat)}) == any(w in W(k) for k in nat) = L.member_collect
        ue: (w in {w for w in a if any(w in W(k) for k in nat)}) == (w in A) = by(auto, cu, got, back)
    q: {w for w in a if any(w in W(k) for k in nat)} == A = L.member_ext(ue)
    inR: {w for w in a if any(w in W(k) for k in nat)} in R = by(q, hA)
    add1 = add(lambda k: W(k))
    lim: seq_lim(psum(lambda n: p(W(n))), p({w for w in a if any(w in W(k) for k in nat)})) = by(add1, wR, dj, inR)
    lim2: seq_lim(psum(lambda n: p(W(n))), p(A)) = by(q, lim)
    for i in nat:
        for j in nat:
            vij: V(i)(j) in R = vt
            nn: 0 <= p(V(i)(j)) = by(pn, vij)
    for i in nat:
        si: S(i) in R = hS
        m, hm = choose(vl(i))
        for j in nat:
            for w in a:
                if w in V(i)(j):
                    y: w in V(i)(j)
                    e1: any(w in V(i)(j) for j in nat) = by(y, witness=j)
                    c2 = vc(i)
                    yy: (w in A) & ((w in S(i)) & ~any((l < i) & (w in S(l)) for l in nat)) = by(auto, c2, e1)
                    ins: w in S(i) = L.conjD1(L.conjD2(yy))
                sb: implies(w in V(i)(j), w in S(i)) = auto
        ti = vt(i)
        di = vd(i)
        for k in nat:
            row: psum(lambda j: p(V(i)(j)), k) <= p(S(i)) = extend_pre_sub(h, si, ti, di, hm, sb, k=k, T=lambda j: V(i)(j), n=m)
    for N in nat:
        le: psum(lambda n: p(W(n)), N) <= b = extend_double_le(nn, row, bd, v=lambda i: lambda j: p(V(i)(j)), r=lambda i: p(S(i)), B=b, N=N)
    cl: seq_lim(lambda n: b, b) = L.seq_lim_const
    return L.seq_lim_le(lim2, cl, le)


@theorem(theory='measure_extension')
def extend_lim_above(v: Fn[nat, real], l: real, n: nat):
    "The limit of an increasing sequence is above its terms."
    inc, lim = given(all(v(k) <= v(Suc(k)) for k in nat), seq_lim(v, l))
    show(v(n) <= l)
    if ~(v(n) <= l):
        no: ~(v(n) <= l)
        pos: 0 < v(n) - l = linarith(no)
        near: any(all(implies(N <= k, abs(v(k) - l) < v(n) - l) for k in nat) for N in nat) = L.seq_lim_near(lim, pos)
        N, hN = choose(near)
        mono: v(n) <= v(n + N) = L.increasing_steps(inc)
        ge: N <= n + N = linarith
        d: abs(v(n + N) - l) < v(n) - l = by(hN, ge)
        bad: False = linarith(mono, d)
    return auto


@theorem(theory='measure_extension')
def extend_cover_member(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], s: real):
    show(cover_sum(R, p, A, s) == any(all(S(n) in R for n in nat) & (all(implies(w in A, any(w in S(n) for n in nat)) for w in a) & seq_lim(psum(lambda n: p(S(n))), s)) for S in setseqs))
    return L.cover_sum_def


@theorem(theory='measure_extension')
def extend_outer_sets_member(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a]):
    show((A in outer_sets(R, p)) == any(cover_sum(R, p, A, s) for s in real))
    d: outer_sets(R, p) == {A for A in sets if any(cover_sum(R, p, A, s) for s in real)} = L.outer_sets_def
    m: (A in {A for A in sets if any(cover_sum(R, p, A, s) for s in real)}) == any(cover_sum(R, p, A, s) for s in real) = L.member_collect
    return by(d, m)


@theorem(theory='measure_extension')
def extend_cover_bounds(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], s: real):
    "A cover with sum s has partial sums at most s, and s is not negative."
    h, c = given(is_premeasure(R, p), cover_sum(R, p, A, s))
    show(any(all(S(n) in R for n in nat) & (all(implies(w in A, any(w in S(n) for n in nat)) for w in a) & all(psum(lambda n: p(S(n)), k) <= s for k in nat)) for S in setseqs) & (0 <= s))
    m = extend_cover_member(R=R, p=p, A=A, s=s)
    ex: any(all(S(n) in R for n in nat) & (all(implies(w in A, any(w in S(n) for n in nat)) for w in a) & seq_lim(psum(lambda n: p(S(n))), s)) for S in setseqs) = by(m, c)
    S, hS = choose(ex)
    sr: all(S(n) in R for n in nat) = L.conjD1(hS)
    cv: all(implies(w in A, any(w in S(n) for n in nat)) for w in a) = L.conjD1(L.conjD2(hS))
    lim: seq_lim(psum(lambda n: p(S(n))), s) = L.conjD2(L.conjD2(hS))
    pn = L.conjD2(L.conjD2(extend_pre_parts(h)))
    for n in nat:
        x: S(n) in R = sr
        nn: 0 <= p(S(n)) = by(pn, x)
        st: psum(lambda i: p(S(i)), Suc(n)) == psum(lambda i: p(S(i)), n) + p(S(n)) = L.psum_def_2
        inc: psum(lambda i: p(S(i)), n) <= psum(lambda i: p(S(i)), Suc(n)) = linarith(nn, st)
    for k in nat:
        up: psum(lambda i: p(S(i)), k) <= s = extend_lim_above(inc, lim, n=k, v=psum(lambda i: p(S(i))), l=s)
    z: psum(lambda i: p(S(i)), 0) == 0 = L.psum_def_1
    u0 = up(0)
    pos: 0 <= s = linarith(z, u0)
    all3 = L.conjI(sr, L.conjI(cv, up))
    e: any(all(S(n) in R for n in nat) & (all(implies(w in A, any(w in S(n) for n in nat)) for w in a) & all(psum(lambda n: p(S(n)), k) <= s for k in nat)) for S in setseqs) = by(all3, witness=lambda i: S(i))
    return L.conjI(e, pos)


@theorem(theory='measure_extension')
def extend_cover_le(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], S: Fn[nat, Set[a]], b: real):
    "Sets of the semiring that cover A with partial sums at most b bound its outer value by b."
    h, hS, cv, bd = given(is_premeasure(R, p), all(S(n) in R for n in nat), all(implies(w in A, any(w in S(n) for n in nat)) for w in a), all(psum(lambda n: p(S(n)), k) <= b for k in nat))
    show((A in outer_sets(R, p)) & (outer_value(R, p, A) <= b))
    pn = L.conjD2(L.conjD2(extend_pre_parts(h)))
    for n in nat:
        x: S(n) in R = hS
        nn: 0 <= p(S(n)) = by(pn, x)
        st: psum(lambda i: p(S(i)), Suc(n)) == psum(lambda i: p(S(i)), n) + p(S(n)) = L.psum_def_2
        inc: psum(lambda i: p(S(i)), n) <= psum(lambda i: p(S(i)), Suc(n)) = linarith(nn, st)
    lx = L.seq_lim_increasing(inc, bd)
    s, hs = choose(lx)
    lim2: seq_lim(psum(lambda i: p(S(i))), s) = L.conjD1(hs)
    sb: s <= b = L.conjD2(hs)
    both = L.conjI(hS, L.conjI(cv, lim2))
    ex: any(all(S(n) in R for n in nat) & (all(implies(w in A, any(w in S(n) for n in nat)) for w in a) & seq_lim(psum(lambda n: p(S(n))), s)) for S in setseqs) = by(both, witness=lambda i: S(i))
    m = extend_cover_member(R=R, p=p, A=A, s=s)
    c: cover_sum(R, p, A, s) = by(m, ex)
    om = extend_outer_sets_member(R=R, p=p, A=A)
    exs: any(cover_sum(R, p, A, s) for s in real) = by(c, witness=s)
    mem: A in outer_sets(R, p) = by(auto, om, exs)
    for t in real:
        mt2: (t in {t for t in real if cover_sum(R, p, A, t)}) == cover_sum(R, p, A, t) = L.member_collect
        if t in {t for t in real if cover_sum(R, p, A, t)}:
            x: t in {t for t in real if cover_sum(R, p, A, t)}
            ct: cover_sum(R, p, A, t) = by(mt2, x)
            b1 = extend_cover_bounds(h, ct)
            nn0: 0 <= t = L.conjD2(b1)
        lb2: implies(t in {t for t in real if cover_sum(R, p, A, t)}, 0 <= t) = auto
    mt: (s in {t for t in real if cover_sum(R, p, A, t)}) == cover_sum(R, p, A, s) = L.member_collect
    sin: s in {t for t in real if cover_sum(R, p, A, t)} = by(auto, mt, c)
    bex: any(all(implies(t in {t for t in real if cover_sum(R, p, A, t)}, y <= t) for t in real) for y in real) = by(lb2, witness=0)
    le: inf({t for t in real if cover_sum(R, p, A, t)}) <= s = L.inf_le_element(bex, sin)
    ov: outer_value(R, p, A) == inf({t for t in real if cover_sum(R, p, A, t)}) = L.outer_value_def
    last: outer_value(R, p, A) <= b = linarith(le, ov, sb)
    return L.conjI(mem, last)


@theorem(theory='measure_extension')
def extend_outer_ge(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], c: real):
    "A number below every cover sum is below the outer value."
    hA, lb = given(A in outer_sets(R, p), all(implies(cover_sum(R, p, A, s), c <= s) for s in real))
    show(c <= outer_value(R, p, A))
    m = extend_outer_sets_member(R=R, p=p, A=A)
    ex: any(cover_sum(R, p, A, s) for s in real) = by(auto, m, hA)
    s, hs = choose(ex)
    mt: (s in {t for t in real if cover_sum(R, p, A, t)}) == cover_sum(R, p, A, s) = L.member_collect
    sin: s in {t for t in real if cover_sum(R, p, A, t)} = by(auto, mt, hs)
    if {t for t in real if cover_sum(R, p, A, t)} == Set[real]():
        eq: {t for t in real if cover_sum(R, p, A, t)} == Set[real]()
        y: s in Set[real]() = by(eq, sin)
        no: ~(s in Set[real]()) = L.member_empty
        bad: False = by(auto, y, no)
    ne: ~({t for t in real if cover_sum(R, p, A, t)} == Set[real]()) = by(auto, bad)
    for t in real:
        m2: (t in {t for t in real if cover_sum(R, p, A, t)}) == cover_sum(R, p, A, t) = L.member_collect
        if t in {t for t in real if cover_sum(R, p, A, t)}:
            x: t in {t for t in real if cover_sum(R, p, A, t)}
            ct: cover_sum(R, p, A, t) = by(m2, x)
            v: c <= t = by(lb, ct)
        lb2: implies(t in {t for t in real if cover_sum(R, p, A, t)}, c <= t) = auto
    bex: any(all(implies(t in {t for t in real if cover_sum(R, p, A, t)}, y <= t) for t in real) for y in real) = by(lb2, witness=c)
    both = L.conjI(ne, bex)
    k = L.inf_conj(both)
    k2 = L.conjD2(k)
    g: c <= inf({t for t in real if cover_sum(R, p, A, t)}) = by(k2, lb2)
    ov: outer_value(R, p, A) == inf({t for t in real if cover_sum(R, p, A, t)}) = L.outer_value_def
    return linarith(g, ov)


@theorem(theory='measure_extension')
def extend_outer_approx(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], e: real):
    "Covers with sum close to the outer value."
    h, hA, he = given(is_premeasure(R, p), A in outer_sets(R, p), 0 < e)
    show(any(all(S(n) in R for n in nat) & (all(implies(w in A, any(w in S(n) for n in nat)) for w in a) & all(psum(lambda n: p(S(n)), k) <= outer_value(R, p, A) + e for k in nat)) for S in setseqs))
    if ~any(cover_sum(R, p, A, s) & (s <= outer_value(R, p, A) + e) for s in real):
        no: ~any(cover_sum(R, p, A, s) & (s <= outer_value(R, p, A) + e) for s in real)
        for s in real:
            if cover_sum(R, p, A, s):
                cs: cover_sum(R, p, A, s)
                if s <= outer_value(R, p, A) + e:
                    le: s <= outer_value(R, p, A) + e
                    w1: any(cover_sum(R, p, A, s) & (s <= outer_value(R, p, A) + e) for s in real) = by(L.conjI(cs, le), witness=s)
                    bad: False = by(auto, w1, no)
                nle: ~(s <= outer_value(R, p, A) + e) = by(auto, bad)
                ge: outer_value(R, p, A) + e <= s = linarith(nle)
            lb: implies(cover_sum(R, p, A, s), outer_value(R, p, A) + e <= s) = auto
        low: outer_value(R, p, A) + e <= outer_value(R, p, A) = extend_outer_ge(hA, lb, c=outer_value(R, p, A) + e)
        bad2: False = linarith(low, he)
    ex: any(cover_sum(R, p, A, s) & (s <= outer_value(R, p, A) + e) for s in real) = by(auto, bad2)
    s, hs = choose(ex)
    cs: cover_sum(R, p, A, s) = L.conjD1(hs)
    le: s <= outer_value(R, p, A) + e = L.conjD2(hs)
    k = L.conjD1(extend_cover_bounds(h, cs))
    S, hS = choose(k)
    sr = L.conjD1(hS)
    cv = L.conjD1(L.conjD2(hS))
    up: all(psum(lambda n: p(S(n)), k) <= s for k in nat) = L.conjD2(L.conjD2(hS))
    for k in nat:
        u1: psum(lambda n: p(S(n)), k) <= s = up
        u2: psum(lambda n: p(S(n)), k) <= outer_value(R, p, A) + e = linarith(u1, le)
    all3 = L.conjI(sr, L.conjI(cv, u2))
    return by(all3, witness=lambda i: S(i))


@theorem(theory='measure_extension')
def extend_outer_countable(R: Set[Set[a]], p: "'a set ⇒ real", S: Fn[nat, Set[a]], C: Set[a], b: real):
    "The outer value is countably subadditive."
    h, hS, bd, c = given(is_premeasure(R, p), all(S(n) in outer_sets(R, p) for n in nat), all(psum(lambda n: outer_value(R, p, S(n)), k) <= b for k in nat), all((w in C) == any(w in S(n) for n in nat) for w in a))
    show((C in outer_sets(R, p)) & (outer_value(R, p, C) <= b))
    pn = L.conjD2(L.conjD2(extend_pre_parts(h)))
    for e in real:
        if 0 < e:
            he: 0 < e
            for n in nat:
                g = L.cond_geo(n=n)
                pos: 0 < power(real(1) / 2, n) = L.conjD1(g)
                ee: 0 < e / 4 * (2 * power(real(1) / 2, n)) = by(auto, pos, he)
                sn: S(n) in outer_sets(R, p) = hS
                ap = extend_outer_approx(h, sn, ee)
            qq: all(any(all(T(i) in R for i in nat) & (all(implies(w in S(n), any(w in T(i) for i in nat)) for w in a) & all(psum(lambda i: p(T(i)), k) <= outer_value(R, p, S(n)) + e / 4 * (2 * power(real(1) / 2, n)) for k in nat)) for T in setseqs) for n in nat) = ap
            sk: any(all(all(V(n)(i) in R for i in nat) & (all(implies(w in S(n), any(w in V(n)(i) for i in nat)) for w in a) & all(psum(lambda i: p(V(n)(i)), k) <= outer_value(R, p, S(n)) + e / 4 * (2 * power(real(1) / 2, n)) for k in nat)) for n in nat) for V in setsqs) = by(L.skolem_thm, qq)
            V, hV = choose(sk)
            for n in nat:
                hv = hV(n)
                vr: all(V(n)(i) in R for i in nat) = L.conjD1(hv)
                vc: all(implies(w in S(n), any(w in V(n)(i) for i in nat)) for w in a) = L.conjD1(L.conjD2(hv))
                vb: all(psum(lambda i: p(V(n)(i)), k) <= outer_value(R, p, S(n)) + e / 4 * (2 * power(real(1) / 2, n)) for k in nat) = L.conjD2(L.conjD2(hv))

            def W(k: nat):
                return V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k)))

            for k in nat:
                wR: W(k) in R = vr(pair_fst(extend_walk(k)), pair_snd(extend_walk(k)))
            for w in a:
                cc: (w in C) == any(w in S(n) for n in nat) = c
                if w in C:
                    y: w in C
                    ex: any(w in S(n) for n in nat) = by(cc, y)
                    n, hn = choose(ex)
                    cv = vc(n, w)
                    ex2: any(w in V(n)(i) for i in nat) = by(cv, hn)
                    i, hi = choose(ex2)
                    le0: i <= n + i = linarith
                    wk: any((pair_fst(extend_walk(k)) == (n + i) - i) & (pair_snd(extend_walk(k)) == i) for k in nat) = extend_walk_surj(le0, s=n + i, j=i)
                    k, hk = choose(wk)
                    kk: (n + i) - i == n = linarith
                    h1: pair_fst(extend_walk(k)) == (n + i) - i = L.conjD1(hk)
                    e1: pair_fst(extend_walk(k)) == n = linarith(h1, kk)
                    e2: pair_snd(extend_walk(k)) == i = L.conjD2(hk)
                    wq: w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k))) = by(e1, e2, hi)
                    got: any(w in W(k) for k in nat) = by(wq, witness=k)
                wc: implies(w in C, any(w in W(k) for k in nat)) = auto
            for i in nat:
                for j in nat:
                    vij: V(i)(j) in R = vr
                    nn: 0 <= p(V(i)(j)) = by(pn, vij)
            for i in nat:
                for k in nat:
                    row: psum(lambda j: p(V(i)(j)), k) <= outer_value(R, p, S(i)) + e / 4 * (2 * power(real(1) / 2, i)) = vb
            for k in nat:
                g = L.cond_geo(n=k)
                gp: 0 < power(real(1) / 2, k) = L.conjD1(g)
                gs: psum(lambda j: 2 * power(real(1) / 2, j), k) == 4 - 4 * power(real(1) / 2, k) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(g))))
                sc: psum(lambda j: e / 4 * (2 * power(real(1) / 2, j)), k) == e / 4 * psum(lambda j: 2 * power(real(1) / 2, j), k) = L.psum_scale
                ad: psum(lambda i: outer_value(R, p, S(i)) + e / 4 * (2 * power(real(1) / 2, i)), k) == psum(lambda i: outer_value(R, p, S(i)), k) + psum(lambda i: e / 4 * (2 * power(real(1) / 2, i)), k) = L.psum_add
                s1: e / 4 * psum(lambda j: 2 * power(real(1) / 2, j), k) == e / 4 * (4 - 4 * power(real(1) / 2, k)) = by(gs)
                s2: e / 4 * (4 - 4 * power(real(1) / 2, k)) == e - e * power(real(1) / 2, k) = by(ring)
                sc2: psum(lambda j: e / 4 * (2 * power(real(1) / 2, j)), k) == e - e * power(real(1) / 2, k) = linarith(sc, s1, s2)
                ep: 0 <= e * power(real(1) / 2, k) = by(auto, he, gp)
                bk: psum(lambda n: outer_value(R, p, S(n)), k) <= b = bd
                tot: psum(lambda i: outer_value(R, p, S(i)) + e / 4 * (2 * power(real(1) / 2, i)), k) <= b + e = linarith(ad, sc2, ep, bk)
            for N in nat:
                le: psum(lambda n: p(W(n)), N) <= b + e = extend_double_le(nn, row, tot, v=lambda i: lambda j: p(V(i)(j)), r=lambda i: outer_value(R, p, S(i)) + e / 4 * (2 * power(real(1) / 2, i)), B=b + e, N=N)
            res = extend_cover_le(h, wR, wc, le, S=lambda k: W(k), A=C, b=b + e)
        all1: implies(0 < e, (C in outer_sets(R, p)) & (outer_value(R, p, C) <= b + e)) = auto
    one: 0 < 1 = linarith
    a1 = all1(1)
    r1: (C in outer_sets(R, p)) & (outer_value(R, p, C) <= b + 1) = by(a1, one)
    for d in real:
        if 0 < d:
            hd: 0 < d
            a2 = all1(d)
            r2: (C in outer_sets(R, p)) & (outer_value(R, p, C) <= b + d) = by(a2, hd)
            r3: outer_value(R, p, C) <= b + d * 1 = linarith(L.conjD2(r2))
        le1: implies(0 < d, outer_value(R, p, C) <= b + d * 1) = auto
    z1: 0 <= real(1) = linarith
    fin: outer_value(R, p, C) <= b = L.measure_le_all(z1, le1)
    return L.conjI(L.conjD1(r1), fin)


@theorem(theory='measure_extension')
def is_outer_measure_outer_value(R: Set[Set[a]], p: "'a set ⇒ real"):
    "The outer value of a premeasure is an outer measure."
    h = given(is_premeasure(R, p))
    show(is_outer_measure(outer_sets(R, p), outer_value(R, p)))
    s = L.conjD1(extend_pre_parts(h))
    pz = L.conjD1(L.conjD2(extend_pre_parts(h)))
    e0 = L.conjD1(extend_semi_parts(s))

    def Z(n: nat):
        return Set[a]()

    for n in nat:
        zr: Z(n) in R = e0
        zp: p(Z(n)) == 0 = by(pz)
    for w in a:
        em: ~(w in Set[a]()) = L.member_empty
        cz: implies(w in Set[a](), any(w in Z(n) for n in nat)) = by(auto, em)
    for k in nat:
        ps: psum(lambda n: p(Z(n)), k) == 0 = L.psum_zero(zp)
        zb: psum(lambda n: p(Z(n)), k) <= 0 = linarith(ps)
    em0 = extend_cover_le(h, zr, cz, zb, A=Set[a](), S=lambda n: Z(n), b=0)
    mem0: Set[a]() in outer_sets(R, p) = L.conjD1(em0)
    for A in sets:
        if A in outer_sets(R, p):
            hA: A in outer_sets(R, p)
            for t in real:
                if cover_sum(R, p, A, t):
                    ct: cover_sum(R, p, A, t)
                    b1 = extend_cover_bounds(h, ct)
                    nt: 0 <= t = L.conjD2(b1)
                lb: implies(cover_sum(R, p, A, t), 0 <= t) = auto
            nn: 0 <= outer_value(R, p, A) = extend_outer_ge(hA, lb, c=0)
        pos: implies(A in outer_sets(R, p), 0 <= outer_value(R, p, A)) = auto
    z0a: 0 <= outer_value(R, p, Set[a]()) = by(pos, mem0)
    z0: outer_value(R, p, Set[a]()) == 0 = linarith(L.conjD2(em0), z0a)
    for A in sets:
        for B in sets:
            if (A <= B) & (B in outer_sets(R, p)):
                x: (A <= B) & (B in outer_sets(R, p))
                sub: A <= B = L.conjD1(x)
                hB: B in outer_sets(R, p) = L.conjD2(x)
                for t in real:
                    if cover_sum(R, p, B, t):
                        ct: cover_sum(R, p, B, t)
                        b1 = extend_cover_bounds(h, ct)
                        k = L.conjD1(b1)
                        S, hS = choose(k)
                        sr = L.conjD1(hS)
                        cv = L.conjD1(L.conjD2(hS))
                        up = L.conjD2(L.conjD2(hS))
                        for w in a:
                            if w in A:
                                wa: w in A
                                wb: w in B = L.subsetE(sub, wa)
                                cw = cv(w)
                                got: any(w in S(n) for n in nat) = by(cw, wb)
                            ca: implies(w in A, any(w in S(n) for n in nat)) = auto
                        r = extend_cover_le(h, sr, ca, up, A=A, S=lambda n: S(n), b=t)
                    lb: implies(cover_sum(R, p, B, t), (A in outer_sets(R, p)) & (outer_value(R, p, A) <= t)) = auto
                m = extend_outer_sets_member(R=R, p=p, A=B)
                ex: any(cover_sum(R, p, B, t) for t in real) = by(auto, m, hB)
                t0, h0 = choose(ex)
                l0 = lb(t0)
                q0: (A in outer_sets(R, p)) & (outer_value(R, p, A) <= t0) = by(l0, h0)
                hA: A in outer_sets(R, p) = L.conjD1(q0)
                for t in real:
                    if cover_sum(R, p, B, t):
                        ct: cover_sum(R, p, B, t)
                        l1 = lb(t)
                        q1: (A in outer_sets(R, p)) & (outer_value(R, p, A) <= t) = by(l1, ct)
                        v: outer_value(R, p, A) <= t = L.conjD2(q1)
                    lb2: implies(cover_sum(R, p, B, t), outer_value(R, p, A) <= t) = auto
                le: outer_value(R, p, A) <= outer_value(R, p, B) = extend_outer_ge(hB, lb2, c=outer_value(R, p, A))
                res: (A in outer_sets(R, p)) & (outer_value(R, p, A) <= outer_value(R, p, B)) = L.conjI(hA, le)
            mono: implies((A <= B) & (B in outer_sets(R, p)), (A in outer_sets(R, p)) & (outer_value(R, p, A) <= outer_value(R, p, B))) = auto
    for A in sets:
        for B in sets:
            if A <= B:
                s1: A <= B
                if B in outer_sets(R, p):
                    s2: B in outer_sets(R, p)
                    k = mono(A, B)
                    res: (A in outer_sets(R, p)) & (outer_value(R, p, A) <= outer_value(R, p, B)) = by(k, L.conjI(s1, s2))
            mono2: implies(A <= B, implies(B in outer_sets(R, p), (A in outer_sets(R, p)) & (outer_value(R, p, A) <= outer_value(R, p, B)))) = auto
    for S in setseqs:
        for b in real:
            if all(S(n) in outer_sets(R, p) for n in nat):
                y1: all(S(n) in outer_sets(R, p) for n in nat)
                if all(psum(lambda n: outer_value(R, p, S(n)), k) <= b for k in nat):
                    y2: all(psum(lambda n: outer_value(R, p, S(n)), k) <= b for k in nat)
                    for w in a:
                        c1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                    r: ({w for w in a if any(w in S(n) for n in nat)} in outer_sets(R, p)) & (outer_value(R, p, {w for w in a if any(w in S(n) for n in nat)}) <= b) = extend_outer_countable(h, y1, y2, c1)
            cnt: implies(all(S(n) in outer_sets(R, p) for n in nat), implies(all(psum(lambda n: outer_value(R, p, S(n)), k) <= b for k in nat), ({w for w in a if any(w in S(n) for n in nat)} in outer_sets(R, p)) & (outer_value(R, p, {w for w in a if any(w in S(n) for n in nat)}) <= b))) = auto
    d = L.is_outer_measure_def(H=outer_sets(R, p), u=outer_value(R, p))
    all5 = L.conjI(mem0, L.conjI(z0, L.conjI(pos, L.conjI(mono2, cnt))))
    return by(d, all5)


@theorem(theory='measure_extension')
def extend_outer_agrees(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a]):
    "On the semiring the outer value is the premeasure."
    h, hA = given(is_premeasure(R, p), A in R)
    show((A in outer_sets(R, p)) & (outer_value(R, p, A) == p(A)))
    s = L.conjD1(extend_pre_parts(h))
    pz = L.conjD1(L.conjD2(extend_pre_parts(h)))
    e0 = L.conjD1(extend_semi_parts(s))
    pa = L.conjD2(L.conjD2(extend_pre_parts(h)))

    def T(i: nat):
        return A if i == 0 else Set[a]()

    for i in nat:
        if i == 0:
            z: i == 0
            v: T(i) == A = L.if_P1(z)
            t1: T(i) in R = by(v, hA)
            nb: ~(1 <= i) = linarith(z)
            tl1: implies(1 <= i, T(i) == Set[a]()) = by(auto, nb)
        else:
            z: ~(i == 0)
            v: T(i) == Set[a]() = L.if_not_P1(z)
            t1: T(i) in R = by(v, e0)
            tl1: implies(1 <= i, T(i) == Set[a]()) = by(auto, v)
        t: T(i) in R = t1
        tl: implies(1 <= i, T(i) == Set[a]()) = tl1
    for w in a:
        if w in A:
            y: w in A
            v0: T(0) == A = L.if_P1
            y0: w in T(0) = by(v0, y)
            got: any(w in T(i) for i in nat) = by(y0, witness=0)
        cv: implies(w in A, any(w in T(i) for i in nat)) = auto
    for i in nat:
        if 1 <= i:
            ge: 1 <= i
            e: T(i) == Set[a]() = by(tl, ge)
            z0: p(T(i)) == 0 = by(e, pz)
        tz: implies(1 <= i, p(T(i)) == 0) = auto
    for k in nat:
        v0: T(0) == A = L.if_P1
        p0: p(T(0)) == p(A) == p(A) = by(v0, L.eq_refl)
        s1: psum(lambda i: p(T(i)), Suc(0)) == psum(lambda i: p(T(i)), 0) + p(T(0)) = L.psum_def_2
        s0: psum(lambda i: p(T(i)), 0) == 0 = L.psum_def_1
        one: psum(lambda i: p(T(i)), Suc(0)) == p(A) = linarith(s1, s0, p0)
        nn: 0 <= p(A) = by(pa, hA)
        if 1 <= k:
            ge: 1 <= k
            st = extend_psum_stable(tz, k=k - 1, v=lambda i: p(T(i)), m=1)
            kk: 1 + (k - 1) == k = linarith(ge)
            o1: 1 == Suc(0) = linarith
            st2: psum(lambda i: p(T(i)), k) == psum(lambda i: p(T(i)), Suc(0)) = by(kk, o1, st)
            r1: psum(lambda i: p(T(i)), k) <= p(A) = linarith(st2, one)
        else:
            lt: ~(1 <= k)
            k0: k == 0 = linarith(lt)
            st3: psum(lambda i: p(T(i)), k) == 0 = by(k0, s0)
            r1: psum(lambda i: p(T(i)), k) <= p(A) = linarith(st3, nn)
        bd: psum(lambda i: p(T(i)), k) <= p(A) = r1
    up = extend_cover_le(h, t, cv, bd, A=A, S=lambda i: T(i), b=p(A))
    mem: A in outer_sets(R, p) = L.conjD1(up)
    for t2 in real:
        if cover_sum(R, p, A, t2):
            ct: cover_sum(R, p, A, t2)
            b1 = extend_cover_bounds(h, ct)
            k = L.conjD1(b1)
            S, hS = choose(k)
            sr = L.conjD1(hS)
            cv2 = L.conjD1(L.conjD2(hS))
            up2 = L.conjD2(L.conjD2(hS))
            r = extend_pre_subadd(h, hA, sr, cv2, up2, S=lambda n: S(n), b=t2)
        lb: implies(cover_sum(R, p, A, t2), p(A) <= t2) = auto
    low: p(A) <= outer_value(R, p, A) = extend_outer_ge(mem, lb, c=p(A))
    eq: outer_value(R, p, A) == p(A) = linarith(low, L.conjD2(up))
    return L.conjI(mem, eq)


@theorem(theory='measure_extension')
def extend_psum_cons(x: real, v: Fn[nat, real], n: nat):
    show(psum(lambda i: x if i == 0 else v(i - 1), Suc(n)) == x + psum(v, n))
    match n:
        case 0:
            s1: psum(lambda i: x if i == 0 else v(i - 1), Suc(0)) == psum(lambda i: x if i == 0 else v(i - 1), 0) + (x if nat(0) == 0 else v(nat(0) - 1)) = L.psum_def_2
            s0: psum(lambda i: x if i == 0 else v(i - 1), 0) == 0 = L.psum_def_1
            v0: (x if nat(0) == 0 else v(nat(0) - 1)) == x = L.if_P1
            z: psum(v, 0) == 0 = L.psum_def_1
            return linarith(s1, s0, v0, z)
        case Suc(j):
            ih = extend_psum_cons(x, v, j)
            s1: psum(lambda i: x if i == 0 else v(i - 1), Suc(Suc(j))) == psum(lambda i: x if i == 0 else v(i - 1), Suc(j)) + (x if Suc(j) == 0 else v(Suc(j) - 1)) = L.psum_def_2
            nz: ~(Suc(j) == 0) = linarith
            v1: (x if Suc(j) == 0 else v(Suc(j) - 1)) == v(Suc(j) - 1) = L.if_not_P1(nz)
            je: Suc(j) - 1 == j = linarith
            v2: v(Suc(j) - 1) == v(j) == v(j) = by(je, L.eq_refl)
            z: psum(v, Suc(j)) == psum(v, j) + v(j) = L.psum_def_2
            r: psum(lambda i: x if i == 0 else v(i - 1), Suc(Suc(j))) == x + psum(v, Suc(j)) = linarith(s1, ih, v1, v2, z)
            sk: Suc(j) == j + 1 = linarith
            sk2: Suc(Suc(j)) == j + 1 + 1 = linarith
            return by(sk2, sk, r)


@theorem(theory='measure_extension')
def extend_pre_split(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a], B: Set[a], C: Set[a], T: Fn[nat, Set[a]], n: nat, k: nat):
    "Splitting a set of the semiring by another: the part inside and disjoint pieces outside have at most its measure."
    h, hB, hC, hT, dj, tail, inB, ain = given(is_premeasure(R, p), B in R, C in R, all(T(i) in R for i in nat), all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a), all(implies(n <= i, T(i) == Set[a]()) for i in nat), all(implies(w in T(i), (w in B) & ~(w in C)) for i in nat for w in a), all((w in A) == ((w in B) & (w in C)) for w in a))
    show(p(A) + psum(lambda i: p(T(i)), k) <= p(B))
    s = L.conjD1(extend_pre_parts(h))
    cl = L.conjD2(extend_semi_parts(s))
    both: (B in R) & (C in R) = L.conjI(hB, hC)
    k0 = cl(B, C)
    bc: B & C in R = by(k0, both)
    for w in a:
        m: (w in B & C) == ((w in B) & (w in C)) = L.member_inter_iff
        c1: (w in A) == ((w in B) & (w in C)) = ain
        e: (w in B & C) == (w in A) = by(auto, m, c1)
    qe: B & C == A = L.member_ext(e)
    hA: A in R = by(qe, bc)

    def W(i: nat):
        return A if i == 0 else T(i - 1)

    for i in nat:
        if i == 0:
            z: i == 0
            v: W(i) == A = L.if_P1(z)
            t1: W(i) in R = by(v, hA)
        else:
            z: ~(i == 0)
            v: W(i) == T(i - 1) = L.if_not_P1(z)
            a1: T(i - 1) in R = hT
            t1: W(i) in R = by(v, a1)
        t: W(i) in R = t1
        if n + 1 <= i:
            le: n + 1 <= i
            z: ~(i == 0) = linarith(le)
            v: W(i) == T(i - 1) = L.if_not_P1(z)
            ge: n <= i - 1 = linarith(le)
            e2: T(i - 1) == Set[a]() = by(tail, ge)
            r: W(i) == Set[a]() = by(v, e2)
        tl: implies(n + 1 <= i, W(i) == Set[a]()) = auto
    for i in nat:
        for w in a:
            c1: (w in A) == ((w in B) & (w in C)) = ain
            if w in W(i):
                y: w in W(i)
                if i == 0:
                    z: i == 0
                    v: W(i) == A = L.if_P1(z)
                    y1: w in A = by(v, y)
                    inb: w in B = by(auto, c1, y1)
                    s1: ((i == 0) & (w in A)) | (~(i == 0) & (w in T(i - 1))) = by(auto, L.conjI(z, y1))
                else:
                    z: ~(i == 0)
                    v: W(i) == T(i - 1) = L.if_not_P1(z)
                    y2: w in T(i - 1) = by(v, y)
                    k1 = inB(i - 1, w)
                    both2: (w in B) & ~(w in C) = by(k1, y2)
                    inb: w in B = L.conjD1(both2)
                    s1: ((i == 0) & (w in A)) | (~(i == 0) & (w in T(i - 1))) = by(auto, L.conjI(z, y2))
                sd0: ((i == 0) & (w in A)) | (~(i == 0) & (w in T(i - 1))) = s1
                ib: w in B = inb
    for i in nat:
        for j in nat:
            for w in a:
                if (w in W(i)) & (w in W(j)):
                    x: (w in W(i)) & (w in W(j))
                    x1: w in W(i) = L.conjD1(x)
                    x2: w in W(j) = L.conjD2(x)
                    f1 = sd0(i, w)
                    f2 = sd0(j, w)
                    s1: ((i == 0) & (w in A)) | (~(i == 0) & (w in T(i - 1))) = by(f1, x1)
                    s2: ((j == 0) & (w in A)) | (~(j == 0) & (w in T(j - 1))) = by(f2, x2)
                    c1: (w in A) == ((w in B) & (w in C)) = ain
                    if (i == 0) & (w in A):
                        p1: (i == 0) & (w in A)
                        if (j == 0) & (w in A):
                            p2: (j == 0) & (w in A)
                            e1: i == j = linarith(L.conjD1(p1), L.conjD1(p2))
                        else:
                            np: ~((j == 0) & (w in A))
                            q: ~(j == 0) & (w in T(j - 1)) = by(auto, s2, np)
                            k1 = inB(j - 1, w)
                            tt: w in T(j - 1) = L.conjD2(q)
                            both2: (w in B) & ~(w in C) = by(k1, tt)
                            wa: w in A = L.conjD2(p1)
                            bad: False = by(auto, c1, wa, L.conjD2(both2))
                            e1: i == j = by(auto, bad)
                        r1: i == j = e1
                    else:
                        np: ~((i == 0) & (w in A))
                        q: ~(i == 0) & (w in T(i - 1)) = by(auto, s1, np)
                        if (j == 0) & (w in A):
                            p2: (j == 0) & (w in A)
                            k1 = inB(i - 1, w)
                            tt: w in T(i - 1) = L.conjD2(q)
                            both2: (w in B) & ~(w in C) = by(k1, tt)
                            wa: w in A = L.conjD2(p2)
                            bad: False = by(auto, c1, wa, L.conjD2(both2))
                            e2: i == j = by(auto, bad)
                        else:
                            np2: ~((j == 0) & (w in A))
                            q2: ~(j == 0) & (w in T(j - 1)) = by(auto, s2, np2)
                            both3: (w in T(i - 1)) & (w in T(j - 1)) = L.conjI(L.conjD2(q), L.conjD2(q2))
                            d = dj(i - 1, j - 1, w)
                            eq: i - 1 == j - 1 = by(d, both3)
                            e2: i == j = linarith(eq, L.conjD1(q), L.conjD1(q2))
                        r1: i == j = e2
                    f: i == j = r1
                wd: implies((w in W(i)) & (w in W(j)), i == j) = by(auto, f)
    r = extend_pre_sub(h, hB, t, wd, tl, ib, k=Suc(k), T=lambda i: W(i), n=n + 1)
    for i in nat:
        if i == 0:
            z: i == 0
            v: W(i) == A = L.if_P1(z)
            r0: p(W(i)) == p(A) = by(v)
            v5: (p(A) if i == 0 else p(T(i - 1))) == p(A) = L.if_P1(z)
            r1: p(W(i)) == (p(A) if i == 0 else p(T(i - 1))) = linarith(r0, v5)
        else:
            z: ~(i == 0)
            v: W(i) == T(i - 1) = L.if_not_P1(z)
            r0: p(W(i)) == p(T(i - 1)) = by(v)
            v5: (p(A) if i == 0 else p(T(i - 1))) == p(T(i - 1)) = L.if_not_P1(z)
            r1: p(W(i)) == (p(A) if i == 0 else p(T(i - 1))) = linarith(r0, v5)
        pt: p(W(i)) == (p(A) if i == 0 else p(T(i - 1))) = r1
    c1: psum(lambda i: p(W(i)), Suc(k)) == psum(lambda i: p(A) if i == 0 else p(T(i - 1)), Suc(k)) = L.psum_cong(pt)
    c2: psum(lambda i: p(A) if i == 0 else p(T(i - 1)), Suc(k)) == p(A) + psum(lambda i: p(T(i)), k) = extend_psum_cons
    return linarith(r, c1, c2)


@theorem(theory='measure_extension')
def extend_outer_pieces(R: Set[Set[a]], B: Set[a], A: Set[a]):
    "The difference of two sets of a semiring as disjoint sets of it."
    h, hB, hA = given(is_semiring(R), B in R, A in R)
    show(any(all(T(i) in R for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (any(all(implies(m <= i, T(i) == Set[a]()) for i in nat) for m in nat) & all(any(w in T(i) for i in nat) == ((w in B) & ~(w in A)) for w in a))) for T in setseqs))
    for w in a:
        md: (w in diff(B, A)) == ((w in B) & ~(w in A)) = L.member_diff
    f = extend_fdu_diff_pair(h, hB, hA, md)
    T1, h1 = choose(extend_fdu_elim(f))
    m, k1 = choose(h1)
    t1 = L.conjD1(k1)
    d1 = L.conjD1(L.conjD2(k1))
    l1 = L.conjD1(L.conjD2(L.conjD2(k1)))
    c1 = L.conjD2(L.conjD2(L.conjD2(k1)))
    ex: any(all(implies(m2 <= i, T1(i) == Set[a]()) for i in nat) for m2 in nat) = by(l1, witness=m)
    for w in a:
        c2: (w in diff(B, A)) == any(w in T1(i) for i in nat) = c1
        md: (w in diff(B, A)) == ((w in B) & ~(w in A)) = L.member_diff
        c3: any(w in T1(i) for i in nat) == ((w in B) & ~(w in A)) = by(auto, c2, md)
    both = L.conjI(t1, L.conjI(d1, L.conjI(ex, c3)))
    return by(both, witness=lambda i: T1(i))


@theorem(theory='measure_extension')
def extend_outer_cuts(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a]):
    "Every set of the semiring is measurable for the outer value."
    h, hA = given(is_premeasure(R, p), A in R)
    show(A in caratheodory_sets(outer_sets(R, p), outer_value(R, p)))
    om = is_outer_measure_outer_value(h)
    s = L.conjD1(extend_pre_parts(h))
    pn = L.conjD2(L.conjD2(extend_pre_parts(h)))
    cl = L.conjD2(extend_semi_parts(s))
    for E in sets:
        if E in outer_sets(R, p):
            hE: E in outer_sets(R, p)
            for e in real:
                if 0 < e:
                    he: 0 < e
                    ap = extend_outer_approx(h, hE, he)
                    S, hS = choose(ap)
                    sr = L.conjD1(hS)
                    cv = L.conjD1(L.conjD2(hS))
                    up: all(psum(lambda n: p(S(n)), k) <= outer_value(R, p, E) + e for k in nat) = L.conjD2(L.conjD2(hS))
                    for n in nat:
                        sn: S(n) in R = sr
                        pc = extend_outer_pieces(s, sn, hA)
                    sk: any(all(all(V(n)(i) in R for i in nat) & (all(implies((w in V(n)(i)) & (w in V(n)(j)), i == j) for i in nat for j in nat for w in a) & (any(all(implies(m <= i, V(n)(i) == Set[a]()) for i in nat) for m in nat) & all(any(w in V(n)(i) for i in nat) == ((w in S(n)) & ~(w in A)) for w in a))) for n in nat) for V in setsqs) = by(L.skolem_thm, pc)
                    V, hV = choose(sk)

                    def x(n: nat):
                        return p(S(n) & A)

                    def d(n: nat):
                        return p(S(n)) - p(S(n) & A)

                    for n in nat:
                        hv = hV(n)
                        vr: all(V(n)(i) in R for i in nat) = L.conjD1(hv)
                        vd: all(implies((w in V(n)(i)) & (w in V(n)(j)), i == j) for i in nat for j in nat for w in a) = L.conjD1(L.conjD2(hv))
                        vl: any(all(implies(m <= i, V(n)(i) == Set[a]()) for i in nat) for m in nat) = L.conjD1(L.conjD2(L.conjD2(hv)))
                        vc: all(any(w in V(n)(i) for i in nat) == ((w in S(n)) & ~(w in A)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hv)))
                    for n in nat:
                        sn: S(n) in R = sr
                        both: (S(n) in R) & (A in R) = L.conjI(sn, hA)
                        k0 = cl(S(n), A)
                        ic: S(n) & A in R = by(k0, both)
                        for w in a:
                            mi: (w in S(n) & A) == ((w in S(n)) & (w in A)) = L.member_inter_iff
                        m, hm = choose(vl(n))
                        for i in nat:
                            for w in a:
                                if w in V(n)(i):
                                    y: w in V(n)(i)
                                    e1: any(w in V(n)(i) for i in nat) = by(y, witness=i)
                                    c2 = vc(n, w)
                                    yy: (w in S(n)) & ~(w in A) = by(auto, c2, e1)
                                ins: implies(w in V(n)(i), (w in S(n)) & ~(w in A)) = auto
                        vrn = vr(n)
                        vdn = vd(n)
                        for k in nat:
                            sp = extend_pre_split(h, sn, hA, vrn, vdn, hm, ins, mi, A=S(n) & A, B=S(n), C=A, T=lambda i: V(n)(i), n=m, k=k)
                            row: psum(lambda i: p(V(n)(i)), k) <= d(n) = linarith(sp)
                        ni: 0 <= p(S(n) & A) = by(pn, ic)
                    for n in nat:
                        for w in a:
                            mi: (w in S(n) & A) == ((w in S(n)) & (w in A)) = L.member_inter_iff
                            sm: implies(w in S(n) & A, w in S(n)) = by(auto, mi)
                        sn: S(n) in R = sr
                        both: (S(n) in R) & (A in R) = L.conjI(sn, hA)
                        k0 = cl(S(n), A)
                        ic: S(n) & A in R = by(k0, both)
                        mono = extend_pre_mono(h, ic, sn, sm)
                        dn: 0 <= d(n) = linarith(mono)
                        xn: 0 <= x(n) = by(pn, ic)
                        st1: psum(lambda i: x(i), Suc(n)) == psum(lambda i: x(i), n) + x(n) = L.psum_def_2
                        st2: psum(lambda i: d(i), Suc(n)) == psum(lambda i: d(i), n) + d(n) = L.psum_def_2
                        incx: psum(lambda i: x(i), n) <= psum(lambda i: x(i), Suc(n)) = linarith(st1, xn)
                        incd: psum(lambda i: d(i), n) <= psum(lambda i: d(i), Suc(n)) = linarith(st2, dn)
                    for k in nat:
                        ad: psum(lambda i: x(i) + d(i), k) == psum(lambda i: x(i), k) + psum(lambda i: d(i), k) = L.psum_add
                        for i in nat:
                            pt: x(i) + d(i) == p(S(i)) = linarith
                        cg: psum(lambda i: x(i) + d(i), k) == psum(lambda i: p(S(i)), k) = L.psum_cong(pt)
                        u1: psum(lambda i: p(S(i)), k) <= outer_value(R, p, E) + e = up
                        tot: psum(lambda i: x(i), k) + psum(lambda i: d(i), k) <= outer_value(R, p, E) + e = linarith(ad, cg, u1)
                    for k in nat:
                        t1: psum(lambda i: x(i), k) + psum(lambda i: d(i), k) <= outer_value(R, p, E) + e = tot
                        z1: 0 <= psum(lambda i: d(i), k) = L.psum_nonneg(dn)
                        z2: 0 <= psum(lambda i: x(i), k) = L.psum_nonneg(xn)
                        bx: psum(lambda i: x(i), k) <= outer_value(R, p, E) + e = linarith(t1, z1)
                        bdd: psum(lambda i: d(i), k) <= outer_value(R, p, E) + e = linarith(t1, z2)
                    lx = L.seq_lim_increasing(incx, bx)
                    al, hal = choose(lx)
                    limx: seq_lim(psum(lambda i: x(i)), al) = L.conjD1(hal)
                    ld = L.seq_lim_increasing(incd, bdd)
                    be, hbe = choose(ld)
                    limd: seq_lim(psum(lambda i: d(i)), be) = L.conjD1(hbe)
                    for k in nat:
                        ux: psum(lambda i: x(i), k) <= al = extend_lim_above(incx, limx, n=k, v=psum(lambda i: x(i)), l=al)
                        ud: psum(lambda i: d(i), k) <= be = extend_lim_above(incd, limd, n=k, v=psum(lambda i: d(i)), l=be)
                    sumlim = L.seq_lim_add(limx, limd)
                    cst: seq_lim(lambda n: outer_value(R, p, E) + e, outer_value(R, p, E) + e) = L.seq_lim_const
                    albe: al + be <= outer_value(R, p, E) + e = L.seq_lim_le(sumlim, cst, tot)
                    for w in a:
                        mi: (w in E & A) == ((w in E) & (w in A)) = L.member_inter_iff
                        md: (w in diff(E, A)) == ((w in E) & ~(w in A)) = L.member_diff
                        if w in E & A:
                            y: w in E & A
                            wE: w in E = by(auto, mi, y)
                            wA: w in A = by(auto, mi, y)
                            cw = cv(w)
                            ex: any(w in S(n) for n in nat) = by(cw, wE)
                            n, hn = choose(ex)
                            mm: (w in S(n) & A) == ((w in S(n)) & (w in A)) = L.member_inter_iff
                            yy: w in S(n) & A = by(auto, mm, hn, wA)
                            got: any(w in S(n) & A for n in nat) = by(yy, witness=n)
                        cv1: implies(w in E & A, any(w in S(n) & A for n in nat)) = auto
                    for n in nat:
                        sn: S(n) in R = sr
                        both: (S(n) in R) & (A in R) = L.conjI(sn, hA)
                        k0 = cl(S(n), A)
                        ic: S(n) & A in R = by(k0, both)
                        icc: S(n) & A in R = ic
                    for k in nat:
                        xx: psum(lambda i: p(S(i) & A), k) <= al = ux
                    r1 = extend_cover_le(h, icc, cv1, xx, A=E & A, S=lambda n: S(n) & A, b=al)

                    def W(k: nat):
                        return V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k)))

                    for k in nat:
                        wR: W(k) in R = vr(pair_fst(extend_walk(k)), pair_snd(extend_walk(k)))
                    for w in a:
                        md: (w in diff(E, A)) == ((w in E) & ~(w in A)) = L.member_diff
                        if w in diff(E, A):
                            y: w in diff(E, A)
                            wE: w in E = by(auto, md, y)
                            nA: ~(w in A) = by(auto, md, y)
                            cw = cv(w)
                            ex: any(w in S(n) for n in nat) = by(cw, wE)
                            n, hn = choose(ex)
                            c2 = vc(n, w)
                            ex2: any(w in V(n)(i) for i in nat) = by(auto, c2, hn, nA)
                            i, hi = choose(ex2)
                            le0: i <= n + i = linarith
                            wk: any((pair_fst(extend_walk(k)) == (n + i) - i) & (pair_snd(extend_walk(k)) == i) for k in nat) = extend_walk_surj(le0, s=n + i, j=i)
                            k, hk = choose(wk)
                            kk: (n + i) - i == n = linarith
                            h1: pair_fst(extend_walk(k)) == (n + i) - i = L.conjD1(hk)
                            e1: pair_fst(extend_walk(k)) == n = linarith(h1, kk)
                            e2: pair_snd(extend_walk(k)) == i = L.conjD2(hk)
                            wq: w in V(pair_fst(extend_walk(k)))(pair_snd(extend_walk(k))) = by(e1, e2, hi)
                            got: any(w in W(k) for k in nat) = by(wq, witness=k)
                        cv2: implies(w in diff(E, A), any(w in W(k) for k in nat)) = auto
                    for i in nat:
                        for j in nat:
                            vij: V(i)(j) in R = vr
                            nn: 0 <= p(V(i)(j)) = by(pn, vij)
                    for i in nat:
                        for k in nat:
                            rr: psum(lambda j: p(V(i)(j)), k) <= d(i) = row
                    for k in nat:
                        td: psum(lambda i: d(i), k) <= be = ud
                    for N in nat:
                        le: psum(lambda n: p(W(n)), N) <= be = extend_double_le(nn, rr, td, v=lambda i: lambda j: p(V(i)(j)), r=lambda i: d(i), B=be, N=N)
                    r2 = extend_cover_le(h, wR, cv2, le, S=lambda k: W(k), A=diff(E, A), b=be)
                    tt: outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E) + e = linarith(L.conjD2(r1), L.conjD2(r2), albe)
                lt: implies(0 < e, outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E) + e) = auto
            for e in real:
                if 0 < e:
                    he: 0 < e
                    l1 = lt(e)
                    l2: outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E) + e = by(l1, he)
                    l3: outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E) + e * 1 = linarith(l2)
                lq: implies(0 < e, outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E) + e * 1) = auto
            z1: 0 <= real(1) = linarith
            fin: outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E) = L.measure_le_all(z1, lq)
        res: implies(E in outer_sets(R, p), outer_value(R, p, E & A) + outer_value(R, p, diff(E, A)) <= outer_value(R, p, E)) = auto
    return extend_car_intro(om, res)


@theorem(theory='measure_extension')
def premeasure_extension(R: Set[Set[a]], p: "'a set ⇒ real"):
    "Hahn-Kolmogorov: the outer value of a premeasure is a measure on the extension sets, which contain the semiring, and it agrees with the premeasure there. Every set of the generated sigma algebra is measurable. Tao, Theorem 1.7.8."
    h = given(is_premeasure(R, p))
    show(all(implies(A in R, (A in extension_sets(R, p)) & (outer_value(R, p, A) == p(A))) for A in sets) & (is_measure(extension_sets(R, p), outer_value(R, p)) & all(implies(all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), A in M) for M in setfams), A in caratheodory_sets(outer_sets(R, p), outer_value(R, p))) for A in sets)))
    om = is_outer_measure_outer_value(h)
    ct = caratheodory_measure(om)
    sm = L.conjD1(ct)
    sg = L.conjD1(sm)
    mo = L.conjD2(sm)
    mm = L.conjD1(L.measure_on_parts(mo))
    ed: extension_sets(R, p) == outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = L.extension_sets_def
    ms: is_measure(extension_sets(R, p), outer_value(R, p)) = by(auto, mm, ed)
    for B in sets:
        if B in R:
            hB: B in R
            ct1: B in caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = extend_outer_cuts(h, hB)
    for A in sets:
        if A in R:
            hA: A in R
            ag = extend_outer_agrees(h, hA)
            a1: A in outer_sets(R, p) = L.conjD1(ag)
            a2: outer_value(R, p, A) == p(A) = L.conjD2(ag)
            a3: A in caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = extend_outer_cuts(h, hA)
            mi: (A in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p))) == ((A in outer_sets(R, p)) & (A in caratheodory_sets(outer_sets(R, p), outer_value(R, p)))) = L.member_inter_iff
            a4: A in extension_sets(R, p) = by(auto, a1, a3, mi, ed)
            a5: (A in extension_sets(R, p)) & (outer_value(R, p, A) == p(A)) = L.conjI(a4, a2)
    q1: all(implies(A in R, (A in extension_sets(R, p)) & (outer_value(R, p, A) == p(A))) for A in sets) = auto
    for A in sets:
        if all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), A in M) for M in setfams):
            hg: all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), A in M) for M in setfams)
            both = L.conjI(sg, ct1)
            res: A in caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = by(hg, both)
    q3: all(implies(all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), A in M) for M in setfams), A in caratheodory_sets(outer_sets(R, p), outer_value(R, p))) for A in sets) = auto
    return L.conjI(q1, L.conjI(ms, q3))


@theorem(theory='measure_extension')
def extend_new_exists(S: Fn[nat, Set[a]], w: a, n: nat):
    show(implies(any((k < n) & (w in S(k)) for k in nat), any(w in diff(S(m), {x for x in a if any((k < m) & (x in S(k)) for k in nat)}) for m in nat)))
    match n:
        case 0:
            if any((k < 0) & (w in S(k)) for k in nat):
                h: any((k < 0) & (w in S(k)) for k in nat)
                k, hk = choose(h)
                b: False = linarith(L.conjD1(hk))
                z: any(w in diff(S(m), {x for x in a if any((k < m) & (x in S(k)) for k in nat)}) for m in nat) = by(auto, b)
        case Suc(j):
            ih = extend_new_exists(S, w, j)
            sk: Suc(j) == j + 1 = linarith
            if any((k < Suc(j)) & (w in S(k)) for k in nat):
                h: any((k < Suc(j)) & (w in S(k)) for k in nat)
                st: any((k < Suc(j)) & (w in S(k)) for k in nat) == (any((k < j) & (w in S(k)) for k in nat) | (w in S(j))) = L.measure_ex_below_step
                h2: any((k < j) & (w in S(k)) for k in nat) | (w in S(j)) = by(st, h)
                if any((k < j) & (w in S(k)) for k in nat):
                    h3: any((k < j) & (w in S(k)) for k in nat)
                    r1: any(w in diff(S(m), {x for x in a if any((k < m) & (x in S(k)) for k in nat)}) for m in nat) = by(ih, h3)
                else:
                    hn: ~any((k < j) & (w in S(k)) for k in nat)
                    wj: w in S(j) = by(auto, h2, hn)
                    mc: (w in {x for x in a if any((k < j) & (x in S(k)) for k in nat)}) == any((k < j) & (w in S(k)) for k in nat) = L.member_collect
                    nm: ~(w in {x for x in a if any((k < j) & (x in S(k)) for k in nat)}) = by(auto, mc, hn)
                    md: (w in diff(S(j), {x for x in a if any((k < j) & (x in S(k)) for k in nat)})) == ((w in S(j)) & ~(w in {x for x in a if any((k < j) & (x in S(k)) for k in nat)})) = L.member_diff
                    wd: w in diff(S(j), {x for x in a if any((k < j) & (x in S(k)) for k in nat)}) = by(auto, md, wj, nm)
                    r2: any(w in diff(S(m), {x for x in a if any((k < m) & (x in S(k)) for k in nat)}) for m in nat) = by(wd, witness=j)


@theorem(theory='measure_extension')
def extend_meas_semiring(E: Set[Set[a]], k: "'a set ⇒ real"):
    "The sets of a measure form a semiring."
    h = given(is_measure(E, k))
    show(is_semiring(E))
    e0: Set[a]() in E = L.conjD1(L.measure_empty(h))
    for A in sets:
        for B in sets:
            if A in E:
                hA: A in E
                if B in E:
                    hB: B in E
                    i1: A & B in E = L.measure_inter(h, hA, hB)
                    dd: diff(A, B) in E = L.measure_diff(h, hA, hB)

                    def T(i: nat):
                        return diff(A, B) if i == 0 else Set[a]()

                    for i in nat:
                        if i == 0:
                            i0: i == 0
                            t1: T(i) == diff(A, B) = L.if_P1(i0)
                            r1: T(i) in E = by(auto, t1, dd)
                        else:
                            i0n: ~(i == 0)
                            t2: T(i) == Set[a]() = L.if_not_P1(i0n)
                            r2: T(i) in E = by(auto, t2, e0)
                        ti: T(i) in E = auto
                    tz: T(0) == diff(A, B) = L.if_P1
                    for i in nat:
                        for j in nat:
                            for w in a:
                                if (w in T(i)) & (w in T(j)):
                                    b1: (w in T(i)) & (w in T(j))
                                    em: ~(w in Set[a]()) = L.member_empty
                                    for l in nat:
                                        if w in T(l):
                                            tl: w in T(l)
                                            if l == 0:
                                                q1: l == 0
                                                c1: l == 0 = q1
                                            else:
                                                q2: ~(l == 0)
                                                t3: T(l) == Set[a]() = L.if_not_P1(q2)
                                                c2: l == 0 = by(auto, t3, tl, em)
                                            c3: l == 0 = auto
                                    zi: i == 0 = auto
                                    zj: j == 0 = auto
                                    ij: i == j = linarith(zi, zj)
                    for w in a:
                        mc: (w in {w for w in a if any((i < 1) & (w in T(i)) for i in nat)}) == any((i < 1) & (w in T(i)) for i in nat) = L.member_collect
                        if w in diff(A, B):
                            f1: w in diff(A, B)
                            f2: w in T(0) = by(auto, tz, f1)
                            o1: nat(0) < 1 = linarith
                            f3 = L.conjI(o1, f2)
                            f4: any((i < 1) & (w in T(i)) for i in nat) = by(f3, witness=0)
                            g1: w in {w for w in a if any((i < 1) & (w in T(i)) for i in nat)} = by(auto, mc, f4)
                        if w in {w for w in a if any((i < 1) & (w in T(i)) for i in nat)}:
                            g2: w in {w for w in a if any((i < 1) & (w in T(i)) for i in nat)}
                            g3: any((i < 1) & (w in T(i)) for i in nat) = by(auto, mc, g2)
                            i, hi = choose(g3)
                            il: i < 1 = L.conjD1(hi)
                            iz: i == 0 = linarith(il)
                            iw: w in T(i) = L.conjD2(hi)
                            f5: w in diff(A, B) = by(auto, iz, iw, tz)
                        ee: (w in diff(A, B)) == (w in {w for w in a if any((i < 1) & (w in T(i)) for i in nat)}) = auto
                    eq: diff(A, B) == {w for w in a if any((i < 1) & (w in T(i)) for i in nat)} = L.member_ext(ee)
                    tin: all(T(i) in E for i in nat) = auto
                    dis: all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) = auto
                    q0 = L.conjI(tin, L.conjI(dis, eq))
                    ex1: any(all(T(i) in E for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) & (diff(A, B) == {w for w in a if any((i < n) & (w in T(i)) for i in nat)})) for n in nat) = by(q0, witness=1)
                    ex: any(any(all(V(i) in E for i in nat) & (all(implies((w in V(i)) & (w in V(j)), i == j) for i in nat for j in nat for w in a) & (diff(A, B) == {w for w in a if any((i < n) & (w in V(i)) for i in nat)})) for n in nat) for V in setseqs) = by(ex1, witness=T)
                    p2: any(any(all(V(i) in E for i in nat) & (all(implies((w in V(i)) & (w in V(j)), i == j) for i in nat for j in nat for w in a) & (diff(A, B) == {w for w in a if any((i < n) & (w in V(i)) for i in nat)})) for n in nat) for V in setseqs) = ex
    for A in sets:
        for B in sets:
            if A in E:
                hA: A in E
                if B in E:
                    hB: B in E
                    m1: A & B in E = L.measure_inter(h, hA, hB)
    d: is_semiring(E) == ((Set[a]() in E) & (all(implies(A in E, implies(B in E, A & B in E)) for A in sets for B in sets) & all(implies(A in E, implies(B in E, any(any(all(V(i) in E for i in nat) & (all(implies((w in V(i)) & (w in V(j)), i == j) for i in nat for j in nat for w in a) & (diff(A, B) == {w for w in a if any((i < n) & (w in V(i)) for i in nat)})) for n in nat) for V in setseqs))) for A in sets for B in sets))) = L.is_semiring_def
    cj = L.conjI(e0, L.conjI(m1, p2))
    return by(d, cj)


@theorem(theory='measure_extension')
def extend_meas_premeasure(E: Set[Set[a]], k: "'a set ⇒ real"):
    "A measure is a premeasure on its sets."
    h = given(is_measure(E, k))
    show(is_premeasure(E, k))
    s = extend_meas_semiring(h)
    z = L.conjD2(L.measure_empty(h))
    for A in sets:
        if A in E:
            hA: A in E
            nn: 0 <= k(A) = L.measure_nonneg(h, hA)
    for S in setseqs:
        if all(S(n) in E for n in nat):
            hS: all(S(n) in E for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a):
                dj: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a)
                if {w for w in a if any(w in S(n) for n in nat)} in E:
                    hU: {w for w in a if any(w in S(n) for n in nat)} in E

                    def W(n: nat):
                        return {w for w in a if any((i < n) & (w in S(i)) for i in nat)}

                    for n in nat:
                        bf = L.measure_before(h, hS, n=n)
                        b1: W(n) in E = L.conjD1(bf)
                        b2: psum(lambda i: k(diff(S(i), W(i))), n) == k(W(n)) = L.conjD2(bf)
                        for i in nat:
                            if i < n:
                                il: i < n
                                for w in a:
                                    md: (w in diff(S(i), W(i))) == ((w in S(i)) & ~(w in W(i))) = L.member_diff
                                    mc: (w in W(i)) == any((m < i) & (w in S(m)) for m in nat) = L.member_collect
                                    if w in S(i):
                                        wi: w in S(i)
                                        if w in W(i):
                                            wm: w in W(i)
                                            ex: any((m < i) & (w in S(m)) for m in nat) = by(mc, wm)
                                            m, hm = choose(ex)
                                            ml: m < i = L.conjD1(hm)
                                            mw: w in S(m) = L.conjD2(hm)
                                            both = L.conjI(mw, wi)
                                            eq: m == i = by(dj, both)
                                            bad: False = linarith(eq, ml)
                                        nw: ~(w in W(i)) = by(auto, bad)
                                    ee: (w in diff(S(i), W(i))) == (w in S(i)) = by(auto, md, nw)
                                de: diff(S(i), W(i)) == S(i) = L.member_ext(ee)
                                ke: k(diff(S(i), W(i))) == k(S(i)) == k(S(i)) = by(de, L.eq_refl)
                        pc: psum(lambda i: k(diff(S(i), W(i))), n) == psum(lambda i: k(S(i)), n) = L.psum_cong(ke)
                        for w in a:
                            mc1: (w in W(n)) == any((i < n) & (w in S(i)) for i in nat) = L.member_collect
                            mc2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                            if w in W(n):
                                wn: w in W(n)
                                e1: any((i < n) & (w in S(i)) for i in nat) = by(mc1, wn)
                                i, hi = choose(e1)
                                iw: w in S(i) = L.conjD2(hi)
                                e2: any(w in S(n) for n in nat) = by(iw, witness=i)
                                r: w in {w for w in a if any(w in S(n) for n in nat)} = by(auto, mc2, e2)
                        sub: all(implies(w in W(n), w in {w for w in a if any(w in S(n) for n in nat)}) for w in a) = auto
                        mono: k(W(n)) <= k({w for w in a if any(w in S(n) for n in nat)}) = L.measure_mono(h, b1, hU, sub)
                        bd: psum(lambda i: k(S(i)), n) <= k({w for w in a if any(w in S(n) for n in nat)}) = linarith(b2, pc, mono)
                    bds: all(psum(lambda i: k(S(i)), n) <= k({w for w in a if any(w in S(n) for n in nat)}) for n in nat) = bd
                    cnt = L.measure_count(h, hS, dj, bds)
                    lim: seq_lim(psum(lambda i: k(S(i))), k({w for w in a if any(w in S(n) for n in nat)})) = L.conjD2(cnt)
    d: is_premeasure(E, k) == (is_semiring(E) & ((k(Set[a]()) == 0) & (all(implies(A in E, 0 <= k(A)) for A in sets) & all(implies(all(S(n) in E for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in a), implies({w for w in a if any(w in S(n) for n in nat)} in E, seq_lim(psum(lambda n: k(S(n))), k({w for w in a if any(w in S(n) for n in nat)}))))) for S in setseqs)))) = L.is_premeasure_def
    cj = L.conjI(s, L.conjI(z, L.conjI(nn, lim)))
    return by(d, cj)


@theorem(theory='measure_extension')
def extend_meas_fdu(E: Set[Set[a]], k: "'a set ⇒ real", F: Set[Set[a]], l: "'a set ⇒ real", R: Set[Set[a]], X: Set[a]):
    "Two measures that agree on R agree on finite disjoint unions of sets of R."
    h, hF, ag, fx = given(is_measure(E, k), is_measure(F, l), all(implies(A in R, (A in E) & ((A in F) & (k(A) == l(A)))) for A in sets), extend_fdu(R, X))
    show((X in E) & ((X in F) & (k(X) == l(X))))
    el = extend_fdu_elim(fx)
    T, hT0 = choose(el)
    n, hT = choose(hT0)
    tr: all(T(i) in R for i in nat) = L.conjD1(hT)
    dj: all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a) = L.conjD1(L.conjD2(hT))
    tail: all(implies(n <= i, T(i) == Set[a]()) for i in nat) = L.conjD1(L.conjD2(L.conjD2(hT)))
    cv: all((w in X) == any(w in T(i) for i in nat) for w in a) = L.conjD2(L.conjD2(L.conjD2(hT)))
    for i in nat:
        ti: T(i) in R = tr
        a1 = ag(T(i))
        b1: (T(i) in E) & ((T(i) in F) & (k(T(i)) == l(T(i)))) = by(a1, ti)
        te: T(i) in E = L.conjD1(b1)
        tf: T(i) in F = L.conjD1(L.conjD2(b1))
        tk: k(T(i)) == l(T(i)) = L.conjD2(L.conjD2(b1))

    def W(m: nat):
        return {w for w in a if any((i < m) & (w in T(i)) for i in nat)}

    for w in a:
        mc: (w in W(n)) == any((i < n) & (w in T(i)) for i in nat) = L.member_collect
        cw: (w in X) == any(w in T(i) for i in nat) = cv
        if w in X:
            wx: w in X
            e1: any(w in T(i) for i in nat) = by(cw, wx)
            i, hi = choose(e1)
            if n <= i:
                le: n <= i
                t0: T(i) == Set[a]() = by(tail, le)
                em: ~(w in Set[a]()) = L.member_empty
                bad: False = by(auto, t0, hi, em)
            nl: ~(n <= i) = by(auto, bad)
            lt: i < n = linarith(nl)
            c1 = L.conjI(lt, hi)
            c2: any((i < n) & (w in T(i)) for i in nat) = by(c1, witness=i)
            r1: w in W(n) = by(auto, mc, c2)
        if w in W(n):
            wn: w in W(n)
            e2: any((i < n) & (w in T(i)) for i in nat) = by(mc, wn)
            j, hj = choose(e2)
            jw: w in T(j) = L.conjD2(hj)
            e3: any(w in T(i) for i in nat) = by(jw, witness=j)
            r2: w in X = by(auto, cw, e3)
        ee: (w in W(n)) == (w in X) = auto
    wx: W(n) == X = L.member_ext(ee)
    me: W(n) in E = L.conjD1(L.measure_before(h, te, n=n))
    mf: W(n) in F = L.conjD1(L.measure_before(hF, tf, n=n))
    xe: X in E = by(wx, me)
    xf: X in F = by(wx, mf)
    pe = extend_meas_premeasure(h)
    pf = extend_meas_premeasure(hF)
    cve: all((w in X) == any(w in T(i) for i in nat) for w in a) = cv
    ke: k(X) == psum(lambda i: k(T(i)), n) = extend_pre_finite(pe, te, dj, tail, xe, cve)
    lf: l(X) == psum(lambda i: l(T(i)), n) = extend_pre_finite(pf, tf, dj, tail, xf, cve)
    for i in nat:
        if i < n:
            il: i < n
            q: k(T(i)) == l(T(i)) = tk
    pc: psum(lambda i: k(T(i)), n) == psum(lambda i: l(T(i)), n) = L.psum_cong(q)
    kl: k(X) == l(X) = linarith(ke, lf, pc)
    return L.conjI(xe, L.conjI(xf, kl))


@theorem(theory='measure_extension')
def extend_meas_agree_union(E: Set[Set[a]], k: "'a set ⇒ real", F: Set[Set[a]], l: "'a set ⇒ real", R: Set[Set[a]], S: Fn[nat, Set[a]], b: real):
    "Two measures that agree on a semiring agree on countable unions of its sets with bounded partial sums."
    sr, h, hF, ag, hS, bd = given(is_semiring(R), is_measure(E, k), is_measure(F, l), all(implies(A in R, (A in E) & ((A in F) & (k(A) == l(A)))) for A in sets), all(S(n) in R for n in nat), all(psum(lambda i: k(S(i)), m) <= b for m in nat))
    show(({w for w in a if any(w in S(n) for n in nat)} in E) & (({w for w in a if any(w in S(n) for n in nat)} in F) & (k({w for w in a if any(w in S(n) for n in nat)}) == l({w for w in a if any(w in S(n) for n in nat)}))))

    def W(n: nat):
        return {w for w in a if any((i < n) & (w in S(i)) for i in nat)}

    def D(n: nat):
        return diff(S(n), W(n))

    for n in nat:
        sn: S(n) in R = hS
        a1 = ag(S(n))
        b1: (S(n) in E) & ((S(n) in F) & (k(S(n)) == l(S(n)))) = by(a1, sn)
        se: S(n) in E = L.conjD1(b1)
        sf: S(n) in F = L.conjD1(L.conjD2(b1))
        fx = extend_fdu_single(sr, sn)
        mn = extend_fdu_minus(sr, fx, hS, n=n)
        for w in a:
            md: (w in D(n)) == ((w in S(n)) & ~(w in W(n))) = L.member_diff
            mc: (w in W(n)) == any((i < n) & (w in S(i)) for i in nat) = L.member_collect
            mc2: (w in {w for w in a if (w in S(n)) & ~any((i < n) & (w in S(i)) for i in nat)}) == ((w in S(n)) & ~any((i < n) & (w in S(i)) for i in nat)) = L.member_collect
            ee: (w in D(n)) == (w in {w for w in a if (w in S(n)) & ~any((i < n) & (w in S(i)) for i in nat)}) = by(auto, md, mc, mc2)
        de: D(n) == {w for w in a if (w in S(n)) & ~any((i < n) & (w in S(i)) for i in nat)} = L.member_ext(ee)
        fd: extend_fdu(R, D(n)) = by(de, mn)
        ad = extend_meas_fdu(h, hF, ag, fd)
        de1: D(n) in E = L.conjD1(ad)
        df1: D(n) in F = L.conjD1(L.conjD2(ad))
        kl: k(D(n)) == l(D(n)) = L.conjD2(L.conjD2(ad))
        for w in a:
            md2: (w in D(n)) == ((w in S(n)) & ~(w in W(n))) = L.member_diff
            if w in D(n):
                wd: w in D(n)
                q: w in S(n) = by(auto, md2, wd)
            sb: implies(w in D(n), w in S(n)) = auto
        kle: k(D(n)) <= k(S(n)) = L.measure_mono(h, de1, se, sb)
        nn: 0 <= k(D(n)) = L.measure_nonneg(h, de1)
    for i in nat:
        for j in nat:
            for w in a:
                if (w in D(i)) & (w in D(j)):
                    b2: (w in D(i)) & (w in D(j))
                    wi: w in D(i) = L.conjD1(b2)
                    wj: w in D(j) = L.conjD2(b2)
                    ni: ~(i < j) = L.measure_new_apart(wi, wj)
                    nj: ~(j < i) = L.measure_new_apart(wj, wi)
                    ij: i == j = linarith(ni, nj)
    dd: all(implies((w in D(i)) & (w in D(j)), i == j) for i in nat for j in nat for w in a) = ij
    for m in nat:
        pm: psum(lambda i: k(D(i)), m) <= psum(lambda i: k(S(i)), m) = L.psum_mono(kle)
        bs: psum(lambda i: k(S(i)), m) <= b = bd
        bE: psum(lambda i: k(D(i)), m) <= b = linarith(pm, bs)
        for i in nat:
            if i < m:
                il: i < m
                q: k(D(i)) == l(D(i)) = kl
        pc: psum(lambda i: k(D(i)), m) == psum(lambda i: l(D(i)), m) = L.psum_cong(q)
        bF: psum(lambda i: l(D(i)), m) <= b = linarith(pc, bE)
        le1: psum(lambda i: k(D(i)), m) <= psum(lambda i: l(D(i)), m) = linarith(pc)
        le2: psum(lambda i: l(D(i)), m) <= psum(lambda i: k(D(i)), m) = linarith(pc)
    ce = L.measure_count(h, de1, dd, bE)
    cf = L.measure_count(hF, df1, dd, bF)
    le: seq_lim(psum(lambda i: k(D(i))), k({w for w in a if any(w in D(n) for n in nat)})) = L.conjD2(ce)
    lf: seq_lim(psum(lambda i: l(D(i))), l({w for w in a if any(w in D(n) for n in nat)})) = L.conjD2(cf)
    v1: k({w for w in a if any(w in D(n) for n in nat)}) <= l({w for w in a if any(w in D(n) for n in nat)}) = L.seq_lim_le(le, lf, le1)
    v2: l({w for w in a if any(w in D(n) for n in nat)}) <= k({w for w in a if any(w in D(n) for n in nat)}) = L.seq_lim_le(lf, le, le2)
    for w in a:
        cD: (w in {w for w in a if any(w in D(n) for n in nat)}) == any(w in D(n) for n in nat) = L.member_collect
        cS: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
        if any(w in D(n) for n in nat):
            ex: any(w in D(n) for n in nat)
            n, hn = choose(ex)
            md3: (w in D(n)) == ((w in S(n)) & ~(w in W(n))) = L.member_diff
            sn: w in S(n) = by(auto, md3, hn)
            f1: any(w in S(n) for n in nat) = by(sn, witness=n)
        if any(w in S(n) for n in nat):
            ey: any(w in S(n) for n in nat)
            n, hn = choose(ey)
            lt: n < Suc(n) = linarith
            c3 = L.conjI(lt, hn)
            c4: any((k < Suc(n)) & (w in S(k)) for k in nat) = by(c3, witness=n)
            ne = extend_new_exists(S=S, w=w, n=Suc(n))
            f2: any(w in D(n) for n in nat) = by(ne, c4)
        ee: (w in {w for w in a if any(w in D(n) for n in nat)}) == (w in {w for w in a if any(w in S(n) for n in nat)}) = by(auto, cD, cS, f1, f2)
    un: {w for w in a if any(w in D(n) for n in nat)} == {w for w in a if any(w in S(n) for n in nat)} = L.member_ext(ee)
    ue0: {w for w in a if any(w in D(n) for n in nat)} in E = L.conjD1(ce)
    uf0: {w for w in a if any(w in D(n) for n in nat)} in F = L.conjD1(cf)
    ue: {w for w in a if any(w in S(n) for n in nat)} in E = by(un, ue0)
    uf: {w for w in a if any(w in S(n) for n in nat)} in F = by(un, uf0)
    kd: k({w for w in a if any(w in D(n) for n in nat)}) == l({w for w in a if any(w in D(n) for n in nat)}) = linarith(v1, v2)
    ku: k({w for w in a if any(w in S(n) for n in nat)}) == l({w for w in a if any(w in S(n) for n in nat)}) = by(un, kd)
    return L.conjI(ue, L.conjI(uf, ku))


@theorem(theory='measure_extension')
def extend_unique_le(R: Set[Set[a]], p: "'a set ⇒ real", E: Set[Set[a]], k: "'a set ⇒ real", A: Set[a]):
    "A measure that agrees with a premeasure on its semiring is at most the outer value."
    h, m, ag, hA, ho = given(is_premeasure(R, p), is_measure(E, k), all(implies(B in R, (B in E) & (k(B) == p(B))) for B in sets), A in E, A in outer_sets(R, p))
    show(k(A) <= outer_value(R, p, A))
    pe = extend_meas_premeasure(m)
    for e in real:
        if 0 < e:
            he: 0 < e
            ap = extend_outer_approx(h, ho, he)
            S, hS = choose(ap)
            sr = L.conjD1(hS)
            cv = L.conjD1(L.conjD2(hS))
            up: all(psum(lambda n: p(S(n)), j) <= outer_value(R, p, A) + e for j in nat) = L.conjD2(L.conjD2(hS))
            for n in nat:
                sn: S(n) in R = sr
                a1 = ag(S(n))
                b1: (S(n) in E) & (k(S(n)) == p(S(n))) = by(a1, sn)
                se: S(n) in E = L.conjD1(b1)
                kp: k(S(n)) == p(S(n)) = L.conjD2(b1)
            for j in nat:
                for i in nat:
                    if i < j:
                        il: i < j
                        q: k(S(i)) == p(S(i)) = kp
                pc: psum(lambda i: k(S(i)), j) == psum(lambda i: p(S(i)), j) = L.psum_cong(q)
                u1: psum(lambda n: p(S(n)), j) <= outer_value(R, p, A) + e = up
                bd: psum(lambda i: k(S(i)), j) <= outer_value(R, p, A) + e = linarith(pc, u1)
            sa = extend_pre_subadd(pe, hA, se, cv, bd)
            r: k(A) <= outer_value(R, p, A) + e * 1 = linarith(sa)
        x: implies(0 < e, k(A) <= outer_value(R, p, A) + e * 1) = auto
    c0: real(0) <= 1 = linarith
    return L.measure_le_all(c0, x)


@theorem(theory='measure_extension')
def premeasure_extension_agree(R: Set[Set[a]], p: "'a set ⇒ real", E: Set[Set[a]], k: "'a set ⇒ real", A: Set[a]):
    "A measure that agrees with a premeasure on its semiring agrees with the extension on every set both measure. No sigma-finiteness is needed. Tao, Theorem 1.7.8 and the exercise on uniqueness that follows it."
    h, m, ag, hA, hx = given(is_premeasure(R, p), is_measure(E, k), all(implies(B in R, (B in E) & (k(B) == p(B))) for B in sets), A in E, A in extension_sets(R, p))
    show(k(A) == outer_value(R, p, A))
    s = L.conjD1(extend_pre_parts(h))
    px = premeasure_extension(h)
    mx: is_measure(extension_sets(R, p), outer_value(R, p)) = L.conjD1(L.conjD2(px))
    q1: all(implies(B in R, (B in extension_sets(R, p)) & (outer_value(R, p, B) == p(B))) for B in sets) = L.conjD1(px)
    ed: extension_sets(R, p) == outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = L.extension_sets_def
    for B in sets:
        if B in extension_sets(R, p):
            hB: B in extension_sets(R, p)
            mi: (B in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p))) == ((B in outer_sets(R, p)) & (B in caratheodory_sets(outer_sets(R, p), outer_value(R, p)))) = L.member_inter_iff
            ho: B in outer_sets(R, p) = by(auto, hB, mi, ed)
        out: implies(B in extension_sets(R, p), B in outer_sets(R, p)) = auto
    for B in sets:
        if B in R:
            hB: B in R
            a1 = ag(B)
            b1: (B in E) & (k(B) == p(B)) = by(a1, hB)
            a2 = q1(B)
            b2: (B in extension_sets(R, p)) & (outer_value(R, p, B) == p(B)) = by(a2, hB)
            be: B in E = L.conjD1(b1)
            bx: B in extension_sets(R, p) = L.conjD1(b2)
            kv: k(B) == outer_value(R, p, B) = linarith(L.conjD2(b1), L.conjD2(b2))
            ag2 = L.conjI(be, L.conjI(bx, kv))
    o1 = out(A)
    hao: A in outer_sets(R, p) = by(o1, hx)
    one: real(0) < 1 = linarith
    ap = extend_outer_approx(h, hao, one)
    S, hS = choose(ap)
    sr = L.conjD1(hS)
    cv = L.conjD1(L.conjD2(hS))
    up: all(psum(lambda n: p(S(n)), j) <= outer_value(R, p, A) + 1 for j in nat) = L.conjD2(L.conjD2(hS))
    for n in nat:
        sn: S(n) in R = sr
        a1 = ag(S(n))
        b1: (S(n) in E) & (k(S(n)) == p(S(n))) = by(a1, sn)
        kp: k(S(n)) == p(S(n)) = L.conjD2(b1)
    for j in nat:
        for i in nat:
            if i < j:
                il: i < j
                q: k(S(i)) == p(S(i)) = kp
        pc: psum(lambda i: k(S(i)), j) == psum(lambda i: p(S(i)), j) = L.psum_cong(q)
        u1: psum(lambda n: p(S(n)), j) <= outer_value(R, p, A) + 1 = up
        bd: psum(lambda i: k(S(i)), j) <= outer_value(R, p, A) + 1 = linarith(pc, u1)

    au = extend_meas_agree_union(s, m, mx, ag2, sr, bd)
    ue: {w for w in a if any(w in S(n) for n in nat)} in E = L.conjD1(au)
    ux: {w for w in a if any(w in S(n) for n in nat)} in extension_sets(R, p) = L.conjD1(L.conjD2(au))
    uv: k({w for w in a if any(w in S(n) for n in nat)}) == outer_value(R, p, {w for w in a if any(w in S(n) for n in nat)}) = L.conjD2(L.conjD2(au))
    dE: diff({w for w in a if any(w in S(n) for n in nat)}, A) in E = L.measure_diff(m, ue, hA)
    dx: diff({w for w in a if any(w in S(n) for n in nat)}, A) in extension_sets(R, p) = L.measure_diff(mx, ux, hx)
    o2 = out(diff({w for w in a if any(w in S(n) for n in nat)}, A))
    do: diff({w for w in a if any(w in S(n) for n in nat)}, A) in outer_sets(R, p) = by(o2, dx)
    dle = extend_unique_le(h, m, ag, dE, do)
    for w in a:
        cS: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
        md: (w in diff({w for w in a if any(w in S(n) for n in nat)}, A)) == ((w in {w for w in a if any(w in S(n) for n in nat)}) & ~(w in A)) = L.member_diff
        if w in A:
            wa: w in A
            c1 = cv(w)
            ex: any(w in S(n) for n in nat) = by(c1, wa)
            wu: w in {w for w in a if any(w in S(n) for n in nat)} = by(auto, cS, ex)
        d1: ~((w in A) & (w in diff({w for w in a if any(w in S(n) for n in nat)}, A))) = by(auto, md)
        d2: (w in {w for w in a if any(w in S(n) for n in nat)}) == ((w in A) | (w in diff({w for w in a if any(w in S(n) for n in nat)}, A))) = by(auto, md, wu)
    ek = L.measure_two(m, hA, dE, d1, d2)
    ev = L.measure_two(mx, hx, dx, d1, d2)
    e1: k({w for w in a if any(w in S(n) for n in nat)}) == k(A) + k(diff({w for w in a if any(w in S(n) for n in nat)}, A)) = L.conjD2(ek)
    e2: outer_value(R, p, {w for w in a if any(w in S(n) for n in nat)}) == outer_value(R, p, A) + outer_value(R, p, diff({w for w in a if any(w in S(n) for n in nat)}, A)) = L.conjD2(ev)
    ale = extend_unique_le(h, m, ag, hA, hao)
    return linarith(uv, e1, e2, dle, ale)


@theorem(theory='measure_extension')
def premeasure_extension_unique(R: Set[Set[a]], p: "'a set ⇒ real", E: Set[Set[a]], k: "'a set ⇒ real", A: Set[a]):
    "If countably many sets of the semiring cover the space, a measure that agrees with the premeasure on it measures the same sets of the generated sigma algebra as the extension, with the same values. Tao, Theorem 1.7.8 and the exercise on uniqueness that follows it."
    h, m, ag, sf, gen = given(is_premeasure(R, p), is_measure(E, k), all(implies(B in R, (B in E) & (k(B) == p(B))) for B in sets), any(all(V(n) in R for n in nat) & all(any(w in V(n) for n in nat) for w in a) for V in setseqs), all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), A in M) for M in setfams))
    show(((A in E) == (A in extension_sets(R, p))) & implies(A in E, k(A) == outer_value(R, p, A)))
    px = premeasure_extension(h)
    mx: is_measure(extension_sets(R, p), outer_value(R, p)) = L.conjD1(L.conjD2(px))
    q1: all(implies(B in R, (B in extension_sets(R, p)) & (outer_value(R, p, B) == p(B))) for B in sets) = L.conjD1(px)
    q3: all(implies(all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), C in M) for M in setfams), C in caratheodory_sets(outer_sets(R, p), outer_value(R, p))) for C in sets) = L.conjD2(L.conjD2(px))
    qa = q3(A)
    car: A in caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = by(qa, gen)
    ct = caratheodory_measure(is_outer_measure_outer_value(h))
    mo = L.conjD2(L.conjD1(ct))
    ed: extension_sets(R, p) == outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = L.extension_sets_def
    mp = L.measure_on_parts(mo)
    cl4 = L.conjD2(L.conjD2(L.conjD2(mp)))
    V, hV = choose(sf)
    vr: all(V(n) in R for n in nat) = L.conjD1(hV)
    vc: all(any(w in V(n) for n in nat) for w in a) = L.conjD2(hV)
    for n in nat:
        vn: V(n) in R = vr
        a1 = ag(V(n))
        b1: (V(n) in E) & (k(V(n)) == p(V(n))) = by(a1, vn)
        ve: V(n) in E = L.conjD1(b1)
        a2 = q1(V(n))
        b2: (V(n) in extension_sets(R, p)) & (outer_value(R, p, V(n)) == p(V(n))) = by(a2, vn)
        vx: V(n) in extension_sets(R, p) = L.conjD1(b2)

    def W(n: nat):
        return {w for w in a if any((i < n) & (w in V(i)) for i in nat)}

    for n in nat:
        we: W(n) in E = L.conjD1(L.measure_before(m, ve, n=n))
        wx: W(n) in extension_sets(R, p) = L.conjD1(L.measure_before(mx, vx, n=n))

    def T(n: nat):
        return A & W(n)

    for n in nat:
        for w in a:
            mi: (w in T(n)) == ((w in A) & (w in W(n))) = L.member_inter_iff
            mc: (w in W(n)) == any((i < n) & (w in V(i)) for i in nat) = L.member_collect
            mi2: (w in T(Suc(n))) == ((w in A) & (w in W(Suc(n)))) = L.member_inter_iff
            mc2: (w in W(Suc(n))) == any((i < Suc(n)) & (w in V(i)) for i in nat) = L.member_collect
            if w in T(n):
                tn: w in T(n)
                ia: w in A = by(auto, mi, tn)
                iw: w in W(n) = by(auto, mi, tn)
                ex: any((i < n) & (w in V(i)) for i in nat) = by(mc, iw)
                i, hi = choose(ex)
                il: i < n = L.conjD1(hi)
                iv: w in V(i) = L.conjD2(hi)
                il2: i < Suc(n) = linarith(il)
                c1 = L.conjI(il2, iv)
                c2: any((i < Suc(n)) & (w in V(i)) for i in nat) = by(c1, witness=i)
                iw2: w in W(Suc(n)) = by(auto, mc2, c2)
                r: w in T(Suc(n)) = by(auto, mi2, ia, iw2)
            up: implies(w in T(n), w in T(Suc(n))) = auto
            sa: implies(w in T(n), w in A) = auto
    for w in a:
        cT: (w in {w for w in a if any(w in T(n) for n in nat)}) == any(w in T(n) for n in nat) = L.member_collect
        if w in A:
            wa: w in A
            cv1 = vc(w)
            n, hn = choose(cv1)
            lt: n < Suc(n) = linarith
            c3 = L.conjI(lt, hn)
            c4: any((i < Suc(n)) & (w in V(i)) for i in nat) = by(c3, witness=n)
            mc3: (w in W(Suc(n))) == any((i < Suc(n)) & (w in V(i)) for i in nat) = L.member_collect
            iw3: w in W(Suc(n)) = by(auto, mc3, c4)
            mi3: (w in T(Suc(n))) == ((w in A) & (w in W(Suc(n)))) = L.member_inter_iff
            it: w in T(Suc(n)) = by(auto, mi3, wa, iw3)
            f1: any(w in T(n) for n in nat) = by(it, witness=Suc(n))
        if any(w in T(n) for n in nat):
            ey: any(w in T(n) for n in nat)
            n, hn = choose(ey)
            s1 = sa(n, w)
            f2: w in A = by(s1, hn)
        ee: (w in {w for w in a if any(w in T(n) for n in nat)}) == (w in A) = by(auto, cT, f1, f2)
    un: {w for w in a if any(w in T(n) for n in nat)} == A = L.member_ext(ee)

    if A in E:
        hA: A in E
        for n in nat:
            te: T(n) in E = L.measure_inter(m, hA, we)
            wn: W(n) in extension_sets(R, p) = wx
            wm: W(n) in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = by(ed, wn)
            tx0: A & W(n) in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = by(cl4, car, wm)
            tx: T(n) in extension_sets(R, p) = by(ed, tx0)
            s2: all(implies(w in T(n), w in A) for w in a) = sa(n)
            kt: k(T(n)) <= k(A) = L.measure_mono(m, te, hA, s2)
            eq = premeasure_extension_agree(h, m, ag, te, tx)
            bd: outer_value(R, p, T(n)) <= k(A) = linarith(eq, kt)
        inc: all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat) = up
        iu = L.measure_increasing_union(mx, tx, inc, bd)
        r1: A in extension_sets(R, p) = by(un, iu)
    if A in extension_sets(R, p):
        hx: A in extension_sets(R, p)
        hao: A in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = by(ed, hx)
        for n in nat:
            wn0: W(n) in E = we
            cs = L.measure_cut_sigma(m, wn0)
            for B in sets:
                if B in R:
                    hB: B in R
                    a3 = ag(B)
                    b3: (B in E) & (k(B) == p(B)) = by(a3, hB)
                    be: B in E = L.conjD1(b3)
                    bw: B & W(n) in E = L.measure_inter(m, be, we)
                    ci: (B in cut_sets(E, W(n))) == (B & W(n) in E) = L.measure_cut_in
                    bc: B in cut_sets(E, W(n)) = by(ci, bw)
                sub: implies(B in R, B in cut_sets(E, W(n))) = auto
            g2 = gen(cut_sets(E, W(n)))
            both = L.conjI(cs, sub)
            ac: A in cut_sets(E, W(n)) = by(g2, both)
            ci2: (A in cut_sets(E, W(n))) == (A & W(n) in E) = L.measure_cut_in
            te: T(n) in E = by(ci2, ac)
            tx: T(n) in extension_sets(R, p) = L.measure_inter(mx, hx, wx)
            eq = premeasure_extension_agree(h, m, ag, te, tx)
            s3: all(implies(w in T(n), w in A) for w in a) = sa(n)
            ot: outer_value(R, p, T(n)) <= outer_value(R, p, A) = L.measure_mono(mx, tx, hx, s3)
            bd: k(T(n)) <= outer_value(R, p, A) = linarith(eq, ot)
        inc: all(all(implies(w in T(n), w in T(Suc(n))) for w in a) for n in nat) = up
        iu = L.measure_increasing_union(m, te, inc, bd)
        r2: A in E = by(un, iu)
    iff: (A in E) == (A in extension_sets(R, p)) = by(auto, r1, r2)
    if A in E:
        hA: A in E
        hx: A in extension_sets(R, p) = by(auto, iff, hA)
        v: k(A) == outer_value(R, p, A) = premeasure_extension_agree(h, m, ag, hA, hx)
    val: implies(A in E, k(A) == outer_value(R, p, A)) = auto
    return L.conjI(iff, val)

@theorem(theory='measure_extension')
def extend_half_any(x: real, y: real):
    "An interval open on the left and closed on the right is in the semiring, also when it is empty."
    show({t for t in real if (x < t) & (t <= y)} in half_open_sets)
    d: half_open_sets == {A for A in realsets if any(any((c <= d) & (A == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real)} = L.half_open_sets_def
    m: ({t for t in real if (x < t) & (t <= y)} in {A for A in realsets if any(any((c <= d) & (A == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real)}) == any(any((c <= d) & ({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real) = L.member_collect
    if x <= y:
        le: x <= y
        e: {t for t in real if (x < t) & (t <= y)} == {t for t in real if (x < t) & (t <= y)} = auto
        b = L.conjI(le, e)
        x1: any((x <= d) & ({t for t in real if (x < t) & (t <= y)} == {t for t in real if (x < t) & (t <= d)}) for d in real) = by(b, witness=y)
        r1: any(any((c <= d) & ({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real) = by(x1, witness=x)
    else:
        nl: ~(x <= y)
        for t in real:
            m1: (t in {t for t in real if (x < t) & (t <= y)}) == ((x < t) & (t <= y)) = L.member_collect
            m2: (t in {t for t in real if (real(0) < t) & (t <= 0)}) == ((real(0) < t) & (t <= 0)) = L.member_collect
            if (x < t) & (t <= y):
                k: (x < t) & (t <= y)
                bad: False = linarith(L.conjD1(k), L.conjD2(k), nl)
            if (real(0) < t) & (t <= 0):
                k2: (real(0) < t) & (t <= 0)
                bad2: False = linarith(L.conjD1(k2), L.conjD2(k2))
            ee: (t in {t for t in real if (x < t) & (t <= y)}) == (t in {t for t in real if (real(0) < t) & (t <= 0)}) = by(auto, m1, m2, bad, bad2)
        eq: {t for t in real if (x < t) & (t <= y)} == {t for t in real if (real(0) < t) & (t <= 0)} = L.member_ext(ee)
        z: real(0) <= 0 = linarith
        b2 = L.conjI(z, eq)
        x2: any((real(0) <= d) & ({t for t in real if (x < t) & (t <= y)} == {t for t in real if (real(0) < t) & (t <= d)}) for d in real) = by(b2, witness=real(0))
        r2: any(any((c <= d) & ({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real) = by(x2, witness=real(0))
    r: any(any((c <= d) & ({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real) = auto
    q: {t for t in real if (x < t) & (t <= y)} in {A for A in realsets if any(any((c <= d) & (A == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real)} = by(auto, m, r)
    return by(d, q)


@theorem(theory='measure_extension')
def extend_half_elim(A: Set[real]):
    h = given(A in half_open_sets)
    show(any(any((c <= d) & (A == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real))
    d: half_open_sets == {B for B in realsets if any(any((c <= d) & (B == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real)} = L.half_open_sets_def
    m: (A in {B for B in realsets if any(any((c <= d) & (B == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real)}) == any(any((c <= d) & (A == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real) = L.member_collect
    q: A in {B for B in realsets if any(any((c <= d) & (B == {t for t in real if (c < t) & (t <= d)}) for d in real) for c in real)} = by(d, h)
    return by(auto, m, q)


@theorem(theory='measure_extension')
def extend_half_same(a0: real, b0: real, c0: real, d0: real):
    "A nonempty half-open interval determines its ends."
    lt, lt2, eq = given(a0 < b0, c0 <= d0, {t for t in real if (a0 < t) & (t <= b0)} == {t for t in real if (c0 < t) & (t <= d0)})
    show((a0 == c0) & (b0 == d0))
    for t in real:
        m1: (t in {t for t in real if (a0 < t) & (t <= b0)}) == ((a0 < t) & (t <= b0)) = L.member_collect
        m2: (t in {t for t in real if (c0 < t) & (t <= d0)}) == ((c0 < t) & (t <= d0)) = L.member_collect
        e1: (t in {t for t in real if (a0 < t) & (t <= b0)}) == (t in {t for t in real if (c0 < t) & (t <= d0)}) = by(auto, eq)
        k: ((a0 < t) & (t <= b0)) == ((c0 < t) & (t <= d0)) = by(auto, m1, m2, e1)
    b1: (a0 < b0) & (b0 <= b0) = by(auto, lt)
    kb = k(b0)
    r1: (c0 < b0) & (b0 <= d0) = by(auto, kb, b1)
    cb: c0 < b0 = L.conjD1(r1)
    bd: b0 <= d0 = L.conjD2(r1)
    cd: (c0 < d0) & (d0 <= d0) = by(auto, cb, bd)
    kd = k(d0)
    r2: (a0 < d0) & (d0 <= b0) = by(auto, kd, cd)
    db: d0 <= b0 = L.conjD2(r2)
    bb: b0 == d0 = linarith(bd, db)
    if ~(a0 == c0):
        ne: ~(a0 == c0)
        if a0 < c0:
            ac: a0 < c0
            t1: (a0 < min(c0, b0)) & (min(c0, b0) <= b0) = linarith(ac, lt)
            km = k(min(c0, b0))
            t2: (c0 < min(c0, b0)) & (min(c0, b0) <= d0) = by(auto, km, t1)
            bad1: False = linarith(L.conjD1(t2))
        else:
            nac: ~(a0 < c0)
            ca: c0 < a0 = linarith(nac, ne)
            u1: (c0 < min(a0, d0)) & (min(a0, d0) <= d0) = linarith(ca, cb, bb, lt)
            ku = k(min(a0, d0))
            u2: (a0 < min(a0, d0)) & (min(a0, d0) <= b0) = by(auto, ku, u1)
            bad2: False = linarith(L.conjD1(u2))
        bad: False = auto
    aa: a0 == c0 = by(auto, bad)
    return L.conjI(aa, bb)


@theorem(theory='measure_extension')
def extend_stieltjes_value(F: Fn[real, real], x: real, y: real):
    "The Stieltjes value of a half-open interval."
    le = given(x <= y)
    show(stieltjes_value(F, {t for t in real if (x < t) & (t <= y)}) == F(y) - F(x))
    d: stieltjes_value(F, {t for t in real if (x < t) & (t <= y)}) == The(Fn[real, bool](lambda r: any(any((c <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)}) & (r == F(e) - F(c))) for e in real) for c in real))) = L.stieltjes_value_def
    e0: {t for t in real if (x < t) & (t <= y)} == {t for t in real if (x < t) & (t <= y)} = auto
    r0: F(y) - F(x) == F(y) - F(x) = auto
    c0 = L.conjI(le, L.conjI(e0, r0))
    x1: any((x <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (x < t) & (t <= e)}) & (F(y) - F(x) == F(e) - F(x))) for e in real) = by(c0, witness=y)
    ex: any(any((c <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)}) & (F(y) - F(x) == F(e) - F(c))) for e in real) for c in real) = by(x1, witness=x)
    for r in real:
        if any(any((c <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)}) & (r == F(e) - F(c))) for e in real) for c in real):
            hr: any(any((c <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)}) & (r == F(e) - F(c))) for e in real) for c in real)
            c, hc = choose(hr)
            e, he = choose(hc)
            ce: c <= e = L.conjD1(he)
            se: {t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)} = L.conjD1(L.conjD2(he))
            rv: r == F(e) - F(c) = L.conjD2(L.conjD2(he))
            if x < y:
                lt: x < y
                ss = extend_half_same(lt, ce, se)
                xc: x == c = L.conjD1(ss)
                ye: y == e = L.conjD2(ss)
                fx: F(x) == F(c) == F(c) = by(xc, L.eq_refl)
                fy: F(y) == F(e) == F(e) = by(ye, L.eq_refl)
                q1: r == F(y) - F(x) = linarith(rv, fx, fy)
            else:
                nl: ~(x < y)
                xy: x == y = linarith(nl, le)
                for t in real:
                    n1: (t in {t for t in real if (x < t) & (t <= y)}) == ((x < t) & (t <= y)) = L.member_collect
                    n2: (t in {t for t in real if (c < t) & (t <= e)}) == ((c < t) & (t <= e)) = L.member_collect
                    n3: (t in {t for t in real if (x < t) & (t <= y)}) == (t in {t for t in real if (c < t) & (t <= e)}) = by(auto, se)
                    kk: ((x < t) & (t <= y)) == ((c < t) & (t <= e)) = by(auto, n1, n2, n3)
                if c < e:
                    cl: c < e
                    u: (c < e) & (e <= e) = by(auto, cl)
                    ke = kk(e)
                    v: (x < e) & (e <= y) = by(auto, ke, u)
                    bad: False = linarith(L.conjD1(v), L.conjD2(v), xy)
                ncl: ~(c < e) = by(auto, bad)
                ceq: c == e = linarith(ncl, ce)
                fx2: F(x) == F(y) == F(y) = by(xy, L.eq_refl)
                fc2: F(c) == F(e) == F(e) = by(ceq, L.eq_refl)
                q2: r == F(y) - F(x) = linarith(rv, fx2, fc2)
            q: r == F(y) - F(x) = auto
        u1: implies(any(any((c <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)}) & (r == F(e) - F(c))) for e in real) for c in real), r == F(y) - F(x)) = auto
    th = L.the_equality(ex, u1, P=Fn[real, bool](lambda r: any(any((c <= e) & (({t for t in real if (x < t) & (t <= y)} == {t for t in real if (c < t) & (t <= e)}) & (r == F(e) - F(c))) for e in real) for c in real)), a=F(y) - F(x))
    return by(d, th)

@theorem(theory='measure_extension')
def extend_half_inter(a0: real, b0: real, c0: real, d0: real):
    show(({t for t in real if (a0 < t) & (t <= b0)} & {t for t in real if (c0 < t) & (t <= d0)}) == {t for t in real if (max(a0, c0) < t) & (t <= min(b0, d0))})
    for t in real:
        m0: (t in ({t for t in real if (a0 < t) & (t <= b0)} & {t for t in real if (c0 < t) & (t <= d0)})) == ((t in {t for t in real if (a0 < t) & (t <= b0)}) & (t in {t for t in real if (c0 < t) & (t <= d0)})) = L.member_inter_iff
        m1: (t in {t for t in real if (a0 < t) & (t <= b0)}) == ((a0 < t) & (t <= b0)) = L.member_collect
        m2: (t in {t for t in real if (c0 < t) & (t <= d0)}) == ((c0 < t) & (t <= d0)) = L.member_collect
        m3: (t in {t for t in real if (max(a0, c0) < t) & (t <= min(b0, d0))}) == ((max(a0, c0) < t) & (t <= min(b0, d0))) = L.member_collect
        if (max(a0, c0) < t) & (t <= min(b0, d0)):
            k: (max(a0, c0) < t) & (t <= min(b0, d0))
            u: ((a0 < t) & (t <= b0)) & ((c0 < t) & (t <= d0)) = linarith(L.conjD1(k), L.conjD2(k))
        if ((a0 < t) & (t <= b0)) & ((c0 < t) & (t <= d0)):
            k2: ((a0 < t) & (t <= b0)) & ((c0 < t) & (t <= d0))
            u2: (max(a0, c0) < t) & (t <= min(b0, d0)) = linarith(L.conjD1(L.conjD1(k2)), L.conjD2(L.conjD1(k2)), L.conjD1(L.conjD2(k2)), L.conjD2(L.conjD2(k2)))
        m4: ((max(a0, c0) < t) & (t <= min(b0, d0))) == (((a0 < t) & (t <= b0)) & ((c0 < t) & (t <= d0))) = by(auto, u, u2)
        ee: (t in ({t for t in real if (a0 < t) & (t <= b0)} & {t for t in real if (c0 < t) & (t <= d0)})) == (t in {t for t in real if (max(a0, c0) < t) & (t <= min(b0, d0))}) = by(auto, m0, m1, m2, m3, m4)
    return L.member_ext(ee)


@theorem(theory='measure_extension')
def extend_half_semiring():
    "The half-open intervals form a semiring."
    show(is_semiring(half_open_sets))
    z0: real(0) <= 0 = linarith
    for t in real:
        m1: (t in {t for t in real if (real(0) < t) & (t <= 0)}) == ((real(0) < t) & (t <= 0)) = L.member_collect
        em: ~(t in Set[real]()) = L.member_empty
        if (real(0) < t) & (t <= 0):
            k: (real(0) < t) & (t <= 0)
            bad: False = linarith(L.conjD1(k), L.conjD2(k))
        ee: (t in {t for t in real if (real(0) < t) & (t <= 0)}) == (t in Set[real]()) = by(auto, m1, em, bad)
    eq: {t for t in real if (real(0) < t) & (t <= 0)} == Set[real]() = L.member_ext(ee)
    h0 = extend_half_any(real(0), real(0))
    e1: Set[real]() in half_open_sets = by(eq, h0)
    for A in realsets:
        for B in realsets:
            if A in half_open_sets:
                hA: A in half_open_sets
                if B in half_open_sets:
                    hB: B in half_open_sets
                    x1 = extend_half_elim(hA)
                    a0, y1 = choose(x1)
                    b0, z1 = choose(y1)
                    ea: A == {t for t in real if (a0 < t) & (t <= b0)} = L.conjD2(z1)
                    x2 = extend_half_elim(hB)
                    c0, y2 = choose(x2)
                    d0, z2 = choose(y2)
                    cd: c0 <= d0 = L.conjD1(z2)
                    eb: B == {t for t in real if (c0 < t) & (t <= d0)} = L.conjD2(z2)
                    ie = extend_half_inter(a0, b0, c0, d0)
                    ha = extend_half_any(max(a0, c0), min(b0, d0))
                    ii: {t for t in real if (a0 < t) & (t <= b0)} & {t for t in real if (c0 < t) & (t <= d0)} in half_open_sets = by(ie, ha)
                    i1: A & B in half_open_sets = by(auto, ii, ea, eb)

                    def T(i: nat):
                        return {t for t in real if (a0 < t) & (t <= min(b0, c0))} if i == 0 else ({t for t in real if (max(a0, d0) < t) & (t <= b0)} if i == 1 else Set[real]())

                    for i in nat:
                        if i == 0:
                            i0: i == 0
                            v0: T(i) == {t for t in real if (a0 < t) & (t <= min(b0, c0))} = L.if_P1(i0)
                        if ~(i == 0):
                            n0: ~(i == 0)
                            v1: T(i) == ({t for t in real if (max(a0, d0) < t) & (t <= b0)} if i == 1 else Set[real]()) = L.if_not_P1(n0)
                            if i == 1:
                                i1b: i == 1
                                v2: ({t for t in real if (max(a0, d0) < t) & (t <= b0)} if i == 1 else Set[real]()) == {t for t in real if (max(a0, d0) < t) & (t <= b0)} = L.if_P1(i1b)
                                v3: T(i) == {t for t in real if (max(a0, d0) < t) & (t <= b0)} = by(auto, v1, v2)
                            if ~(i == 1):
                                n1: ~(i == 1)
                                v4: ({t for t in real if (max(a0, d0) < t) & (t <= b0)} if i == 1 else Set[real]()) == Set[real]() = L.if_not_P1(n1)
                                v5: T(i) == Set[real]() = by(auto, v1, v4)
                        if i == 0:
                            i0b: i == 0
                            e3: T(i) == {t for t in real if (a0 < t) & (t <= min(b0, c0))} = by(v0, i0b)
                            h3 = extend_half_any(a0, min(b0, c0))
                            u1: T(i) in half_open_sets = by(e3, h3)
                        else:
                            if i == 1:
                                i1c: i == 1
                                n0c: ~(i == 0) = linarith(i1c)
                                e4: T(i) == {t for t in real if (max(a0, d0) < t) & (t <= b0)} = by(auto, v3, n0c, i1c)
                                h4 = extend_half_any(max(a0, d0), b0)
                                u2: T(i) in half_open_sets = by(e4, h4)
                            else:
                                n0d: ~(i == 0)
                                n1d: ~(i == 1)
                                e5: T(i) == Set[real]() = by(auto, v5, n0d, n1d)
                                u3: T(i) in half_open_sets = by(e5, e1)
                            u4: T(i) in half_open_sets = auto
                        ti: T(i) in half_open_sets = auto
                    for i in nat:
                        for w in real:
                            if w in T(i):
                                wt: w in T(i)
                                if i == 0:
                                    j0: i == 0
                                    e6: T(i) == {t for t in real if (a0 < t) & (t <= min(b0, c0))} = by(v0, j0)
                                    q1: w in {t for t in real if (a0 < t) & (t <= min(b0, c0))} = by(e6, wt)
                                    m6: (w in {t for t in real if (a0 < t) & (t <= min(b0, c0))}) == ((a0 < w) & (w <= min(b0, c0))) = L.member_collect
                                    k0: (a0 < w) & (w <= min(b0, c0)) = by(auto, m6, q1)
                                    z0b: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = by(auto, j0, k0)
                                else:
                                    j0n: ~(i == 0)
                                    if i == 1:
                                        j1: i == 1
                                        e7: T(i) == {t for t in real if (max(a0, d0) < t) & (t <= b0)} = by(auto, v3, j0n, j1)
                                        q2: w in {t for t in real if (max(a0, d0) < t) & (t <= b0)} = by(e7, wt)
                                        m7: (w in {t for t in real if (max(a0, d0) < t) & (t <= b0)}) == ((max(a0, d0) < w) & (w <= b0)) = L.member_collect
                                        k1: (max(a0, d0) < w) & (w <= b0) = by(auto, m7, q2)
                                        z1b: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = by(auto, j1, k1)
                                    else:
                                        j1n: ~(i == 1)
                                        e8: T(i) == Set[real]() = by(auto, v5, j0n, j1n)
                                        q3: w in Set[real]() = by(e8, wt)
                                        em2: ~(w in Set[real]()) = L.member_empty
                                        bad2: False = by(auto, q3, em2)
                                        z2b: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = by(auto, bad2)
                                    z3b: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = auto
                                z4: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = auto
                            wT: implies(w in T(i), ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0)))) = auto
                    for i in nat:
                        for j in nat:
                            for w in real:
                                if (w in T(i)) & (w in T(j)):
                                    both: (w in T(i)) & (w in T(j))
                                    q11 = wT(i, w)
                                    p1: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = by(q11, L.conjD1(both))
                                    q22 = wT(j, w)
                                    p2: ((j == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((j == 1) & ((max(a0, d0) < w) & (w <= b0))) = by(q22, L.conjD2(both))
                                    if (i == 0) & ((a0 < w) & (w <= min(b0, c0))):
                                        a1: (i == 0) & ((a0 < w) & (w <= min(b0, c0)))
                                        if (j == 0) & ((a0 < w) & (w <= min(b0, c0))):
                                            a2: (j == 0) & ((a0 < w) & (w <= min(b0, c0)))
                                            r3: i == j = linarith(L.conjD1(a1), L.conjD1(a2))
                                        else:
                                            a3: ~((j == 0) & ((a0 < w) & (w <= min(b0, c0))))
                                            a4: (j == 1) & ((max(a0, d0) < w) & (w <= b0)) = by(auto, p2, a3)
                                            bad3: False = linarith(L.conjD2(L.conjD2(a1)), L.conjD1(L.conjD2(a4)), cd)
                                            r4: i == j = by(auto, bad3)
                                        r5: i == j = auto
                                    else:
                                        a5: ~((i == 0) & ((a0 < w) & (w <= min(b0, c0))))
                                        a6: (i == 1) & ((max(a0, d0) < w) & (w <= b0)) = by(auto, p1, a5)
                                        if (j == 0) & ((a0 < w) & (w <= min(b0, c0))):
                                            a7: (j == 0) & ((a0 < w) & (w <= min(b0, c0)))
                                            bad4: False = linarith(L.conjD1(L.conjD2(a6)), L.conjD2(L.conjD2(a7)), cd)
                                            r6: i == j = by(auto, bad4)
                                        else:
                                            a8: ~((j == 0) & ((a0 < w) & (w <= min(b0, c0))))
                                            a9: (j == 1) & ((max(a0, d0) < w) & (w <= b0)) = by(auto, p2, a8)
                                            r7: i == j = linarith(L.conjD1(a6), L.conjD1(a9))
                                        r8: i == j = auto
                                    r9: i == j = auto
                    tin: all(T(i) in half_open_sets for i in nat) = ti
                    dis: all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in real) = r9
                    two: nat(0) < 2 = linarith
                    one2: nat(1) < 2 = linarith
                    for w in real:
                        md: (w in diff(A, B)) == ((w in A) & ~(w in B)) = L.member_diff
                        ma0: (w in {t for t in real if (a0 < t) & (t <= b0)}) == ((a0 < w) & (w <= b0)) = L.member_collect
                        mb0: (w in {t for t in real if (c0 < t) & (t <= d0)}) == ((c0 < w) & (w <= d0)) = L.member_collect
                        ma: (w in A) == ((a0 < w) & (w <= b0)) = by(auto, ea, ma0)
                        mb: (w in B) == ((c0 < w) & (w <= d0)) = by(auto, eb, mb0)
                        mc: (w in {w for w in real if any((i < 2) & (w in T(i)) for i in nat)}) == any((i < 2) & (w in T(i)) for i in nat) = L.member_collect
                        if w in diff(A, B):
                            wd: w in diff(A, B)
                            f1: (a0 < w) & (w <= b0) = by(auto, md, ma, wd)
                            f2: ~((c0 < w) & (w <= d0)) = by(auto, md, mb, wd)
                            if w <= c0:
                                le: w <= c0
                                m8: (w in {t for t in real if (a0 < t) & (t <= min(b0, c0))}) == ((a0 < w) & (w <= min(b0, c0))) = L.member_collect
                                f3: (a0 < w) & (w <= min(b0, c0)) = linarith(L.conjD1(f1), L.conjD2(f1), le)
                                f4: w in {t for t in real if (a0 < t) & (t <= min(b0, c0))} = by(auto, m8, f3)
                                z00: nat(0) == 0 = auto
                                e9: T(0) == {t for t in real if (a0 < t) & (t <= min(b0, c0))} = L.if_P1
                                f5: w in T(0) = by(e9, f4)
                                f6 = L.conjI(two, f5)
                                f7: any((i < 2) & (w in T(i)) for i in nat) = by(f6, witness=0)
                            else:
                                nle: ~(w <= c0)
                                m9: (w in {t for t in real if (max(a0, d0) < t) & (t <= b0)}) == ((max(a0, d0) < w) & (w <= b0)) = L.member_collect
                                if w <= d0:
                                    lw: w <= d0
                                    cw: c0 < w = linarith(nle)
                                    bad5: False = by(auto, f2, cw, lw)
                                nd: ~(w <= d0) = by(auto, bad5)
                                g3: (max(a0, d0) < w) & (w <= b0) = linarith(L.conjD1(f1), L.conjD2(f1), nd)
                                g4: w in {t for t in real if (max(a0, d0) < t) & (t <= b0)} = by(auto, m9, g3)
                                n10: ~(nat(1) == 0) = linarith
                                g1: T(1) == ({t for t in real if (max(a0, d0) < t) & (t <= b0)} if nat(1) == 1 else Set[real]()) = L.if_not_P1(n10)
                                g2: ({t for t in real if (max(a0, d0) < t) & (t <= b0)} if nat(1) == 1 else Set[real]()) == {t for t in real if (max(a0, d0) < t) & (t <= b0)} = L.if_P1
                                g5: w in T(1) = by(auto, g1, g2, g4)
                                g6 = L.conjI(one2, g5)
                                g7: any((i < 2) & (w in T(i)) for i in nat) = by(g6, witness=1)
                            f8: any((i < 2) & (w in T(i)) for i in nat) = auto
                            f9: w in {w for w in real if any((i < 2) & (w in T(i)) for i in nat)} = by(auto, mc, f8)
                        if w in {w for w in real if any((i < 2) & (w in T(i)) for i in nat)}:
                            we: w in {w for w in real if any((i < 2) & (w in T(i)) for i in nat)}
                            h1: any((i < 2) & (w in T(i)) for i in nat) = by(auto, mc, we)
                            i, hi = choose(h1)
                            q33 = wT(i, w)
                            pp: ((i == 0) & ((a0 < w) & (w <= min(b0, c0)))) | ((i == 1) & ((max(a0, d0) < w) & (w <= b0))) = by(q33, L.conjD2(hi))
                            if (i == 0) & ((a0 < w) & (w <= min(b0, c0))):
                                c1: (i == 0) & ((a0 < w) & (w <= min(b0, c0)))
                                k2: (a0 < w) & (w <= b0) = linarith(L.conjD1(L.conjD2(c1)), L.conjD2(L.conjD2(c1)))
                                if (c0 < w) & (w <= d0):
                                    k4: (c0 < w) & (w <= d0)
                                    bad6: False = linarith(L.conjD1(k4), L.conjD2(L.conjD2(c1)))
                                k3b: ~((c0 < w) & (w <= d0)) = by(auto, bad6)
                                res1: (w in A) & ~(w in B) = by(auto, ma, mb, k2, k3b)
                            else:
                                c2: ~((i == 0) & ((a0 < w) & (w <= min(b0, c0))))
                                c3: (i == 1) & ((max(a0, d0) < w) & (w <= b0)) = by(auto, pp, c2)
                                k5: (a0 < w) & (w <= b0) = linarith(L.conjD1(L.conjD2(c3)), L.conjD2(L.conjD2(c3)))
                                if (c0 < w) & (w <= d0):
                                    k6: (c0 < w) & (w <= d0)
                                    bad7: False = linarith(L.conjD2(k6), L.conjD1(L.conjD2(c3)))
                                k7: ~((c0 < w) & (w <= d0)) = by(auto, bad7)
                                res2: (w in A) & ~(w in B) = by(auto, ma, mb, k5, k7)
                            res3: (w in A) & ~(w in B) = auto
                            h2: w in diff(A, B) = by(auto, md, res3)
                        dd: (w in diff(A, B)) == (w in {w for w in real if any((i < 2) & (w in T(i)) for i in nat)}) = auto
                    eqd: diff(A, B) == {w for w in real if any((i < 2) & (w in T(i)) for i in nat)} = L.member_ext(dd)
                    q0 = L.conjI(tin, L.conjI(dis, eqd))
                    ex1: any(all(T(i) in half_open_sets for i in nat) & (all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in real) & (diff(A, B) == {w for w in real if any((i < n) & (w in T(i)) for i in nat)})) for n in nat) = by(q0, witness=2)
                    ex: any(any(all(V(i) in half_open_sets for i in nat) & (all(implies((w in V(i)) & (w in V(j)), i == j) for i in nat for j in nat for w in real) & (diff(A, B) == {w for w in real if any((i < n) & (w in V(i)) for i in nat)})) for n in nat) for V in realsetseqs) = by(ex1, witness=T)
                    both2 = L.conjI(i1, ex)
    s1: all(implies(A in half_open_sets, implies(B in half_open_sets, A & B in half_open_sets)) for A in realsets for B in realsets) = i1
    s2: all(implies(A in half_open_sets, implies(B in half_open_sets, any(any(all(V(i) in half_open_sets for i in nat) & (all(implies((w in V(i)) & (w in V(j)), i == j) for i in nat for j in nat for w in real) & (diff(A, B) == {w for w in real if any((i < n) & (w in V(i)) for i in nat)})) for n in nat) for V in realsetseqs))) for A in realsets for B in realsets) = ex
    d: is_semiring(half_open_sets) == ((Set[real]() in half_open_sets) & (all(implies(A in half_open_sets, implies(B in half_open_sets, A & B in half_open_sets)) for A in realsets for B in realsets) & all(implies(A in half_open_sets, implies(B in half_open_sets, any(any(all(V(i) in half_open_sets for i in nat) & (all(implies((w in V(i)) & (w in V(j)), i == j) for i in nat for j in nat for w in real) & (diff(A, B) == {w for w in real if any((i < n) & (w in V(i)) for i in nat)})) for n in nat) for V in realsetseqs))) for A in realsets for B in realsets))) = L.is_semiring_def
    cj = L.conjI(e1, L.conjI(s1, s2))
    return by(d, cj)

@theorem(theory='measure_extension')
def extend_geom(n: nat):
    show(psum(lambda i: power(real(1) / 2, i + 1), n) == 1 - power(real(1) / 2, n))
    match n:
        case 0:
            s0: psum(lambda i: power(real(1) / 2, i + 1), 0) == 0 = L.psum_def_1
            p0: power(real(1) / 2, 0) == 1 = ring
            r: psum(lambda i: power(real(1) / 2, i + 1), 0) == 1 - power(real(1) / 2, 0) = linarith(s0, p0)
        case Suc(j):
            ih = extend_geom(j)
            sk: Suc(j) == j + 1 = linarith
            s1: psum(lambda i: power(real(1) / 2, i + 1), Suc(j)) == psum(lambda i: power(real(1) / 2, i + 1), j) + power(real(1) / 2, j + 1) = L.psum_def_2
            p2: power(real(1) / 2, j + 1) == power(real(1) / 2, j) * power(real(1) / 2, 1) = L.real_pow_add
            p3: power(real(1) / 2, 1) == real(1) / 2 = L.real_pow_1
            p1: power(real(1) / 2, j + 1) == power(real(1) / 2, j) * (real(1) / 2) = by(p3, p2)
            s2: psum(lambda i: power(real(1) / 2, i + 1), j + 1) == psum(lambda i: power(real(1) / 2, i + 1), j) + power(real(1) / 2, j + 1) = by(sk, s1)
            r2: psum(lambda i: power(real(1) / 2, i + 1), j + 1) == 1 - power(real(1) / 2, j + 1) = linarith(ih, s2, p1)


@theorem(theory='measure_extension')
def extend_int_sum(F: Fn[real, real], l: Fn[nat, real], r: Fn[nat, real], n: nat, x: real, y: real):
    "Disjoint subintervals of an interval have at most its increase."
    show(implies(all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & ((x <= y) & (all(l(i) <= r(i) for i in nat) & (all(implies((i < n) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) & all(implies((i < n) & ((j < n) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real)))), psum(lambda i: F(r(i)) - F(l(i)), n) <= F(y) - F(x)))
    match n:
        case 0:
            if all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & ((x <= y) & (all(l(i) <= r(i) for i in nat) & (all(implies((i < 0) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) & all(implies((i < 0) & ((j < 0) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real)))):
                h: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & ((x <= y) & (all(l(i) <= r(i) for i in nat) & (all(implies((i < 0) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) & all(implies((i < 0) & ((j < 0) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real))))
                mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(h)
                xy: x <= y = L.conjD1(L.conjD2(h))
                m1 = mono(x, y)
                fx: F(x) <= F(y) = by(m1, xy)
                s0: psum(lambda i: F(r(i)) - F(l(i)), 0) == 0 = L.psum_def_1
                z: psum(lambda i: F(r(i)) - F(l(i)), 0) <= F(y) - F(x) = linarith(s0, fx)
        case Suc(m):
            sk: Suc(m) == m + 1 = linarith
            if all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & ((x <= y) & (all(l(i) <= r(i) for i in nat) & (all(implies((i < Suc(m)) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) & all(implies((i < Suc(m)) & ((j < Suc(m)) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real)))):
                h: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & ((x <= y) & (all(l(i) <= r(i) for i in nat) & (all(implies((i < Suc(m)) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) & all(implies((i < Suc(m)) & ((j < Suc(m)) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real))))
                mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(h)
                xy: x <= y = L.conjD1(L.conjD2(h))
                le: all(l(i) <= r(i) for i in nat) = L.conjD1(L.conjD2(L.conjD2(h)))
                inn: all(implies((i < Suc(m)) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(h))))
                dis: all(implies((i < Suc(m)) & ((j < Suc(m)) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(h))))
                sm: psum(lambda i: F(r(i)) - F(l(i)), Suc(m)) == psum(lambda i: F(r(i)) - F(l(i)), m) + (F(r(m)) - F(l(m))) = L.psum_def_2
                lm: l(m) <= r(m) = le
                for i in nat:
                    for j in nat:
                        for t in real:
                            if (i < m) & ((j < m) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))):
                                q: (i < m) & ((j < m) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j))))))
                                a1: i < Suc(m) = linarith(L.conjD1(q))
                                a2: j < Suc(m) = linarith(L.conjD1(L.conjD2(q)))
                                q2 = L.conjI(a1, L.conjI(a2, L.conjD2(L.conjD2(q))))
                                d0 = dis(i, j, t)
                                r0: i == j = by(d0, q2)
                dism: all(implies((i < m) & ((j < m) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))), i == j) for i in nat for j in nat for t in real) = r0
                if ~(l(m) < r(m)):
                    ne: ~(l(m) < r(m))
                    em: l(m) == r(m) = linarith(ne, lm)
                    fe: F(l(m)) == F(r(m)) == F(r(m)) = by(em, L.eq_refl)
                    for i in nat:
                        if (i < m) & (l(i) < r(i)):
                            qi: (i < m) & (l(i) < r(i))
                            a3: i < Suc(m) = linarith(L.conjD1(qi))
                            q3 = L.conjI(a3, L.conjD2(qi))
                            d1 = inn(i)
                            r1: (x <= l(i)) & (r(i) <= y) = by(d1, q3)
                    inm: all(implies((i < m) & (l(i) < r(i)), (x <= l(i)) & (r(i) <= y)) for i in nat) = r1
                    ih = extend_int_sum(F, l, r, m, x, y)
                    cj = L.conjI(mono, L.conjI(xy, L.conjI(le, L.conjI(inm, dism))))
                    s1: psum(lambda i: F(r(i)) - F(l(i)), m) <= F(y) - F(x) = by(ih, cj)
                    res1: psum(lambda i: F(r(i)) - F(l(i)), Suc(m)) <= F(y) - F(x) = linarith(sm, s1, fe)
                if l(m) < r(m):
                    ne2: l(m) < r(m)
                    mm: (m < Suc(m)) & (l(m) < r(m)) = by(auto, ne2)
                    d2 = inn(m)
                    cm: (x <= l(m)) & (r(m) <= y) = by(d2, mm)

                    for i in nat:
                        ylf: any(y == (l(i) if r(i) <= l(m) else x) for y in real) = by(L.eq_refl, witness=(l(i) if r(i) <= l(m) else x))
                    sklf: any(all(f(i) == (l(i) if r(i) <= l(m) else x) for i in nat) for f in realseqs) = by(L.skolem_thm, ylf)
                    lf, hlf = choose(sklf)
                    for i in nat:
                        yrf: any(y == (r(i) if r(i) <= l(m) else x) for y in real) = by(L.eq_refl, witness=(r(i) if r(i) <= l(m) else x))
                    skrf: any(all(f(i) == (r(i) if r(i) <= l(m) else x) for i in nat) for f in realseqs) = by(L.skolem_thm, yrf)
                    rf, hrf = choose(skrf)
                    for i in nat:
                        ylg: any(y == (l(i) if r(m) <= l(i) else r(m)) for y in real) = by(L.eq_refl, witness=(l(i) if r(m) <= l(i) else r(m)))
                    sklg: any(all(f(i) == (l(i) if r(m) <= l(i) else r(m)) for i in nat) for f in realseqs) = by(L.skolem_thm, ylg)
                    lg, hlg = choose(sklg)
                    for i in nat:
                        yrg: any(y == (r(i) if r(m) <= l(i) else r(m)) for y in real) = by(L.eq_refl, witness=(r(i) if r(m) <= l(i) else r(m)))
                    skrg: any(all(f(i) == (r(i) if r(m) <= l(i) else r(m)) for i in nat) for f in realseqs) = by(L.skolem_thm, yrg)
                    rg, hrg = choose(skrg)
                    for i in nat:
                        li: l(i) <= r(i) = le
                        if r(i) <= l(m):
                            c1: r(i) <= l(m)
                            e1a: (l(i) if r(i) <= l(m) else x) == l(i) = L.if_P1(c1)
                            e1b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                            e1: lf(i) == l(i) = by(auto, e1b, e1a)
                            e2a: (r(i) if r(i) <= l(m) else x) == r(i) = L.if_P1(c1)
                            e2b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                            e2: rf(i) == r(i) = by(auto, e2b, e2a)
                            a1l: lf(i) <= rf(i) = linarith(e1, e2, li)
                        else:
                            c2: ~(r(i) <= l(m))
                            e3a: (l(i) if r(i) <= l(m) else x) == x = L.if_not_P1(c2)
                            e3b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                            e3: lf(i) == x = by(auto, e3b, e3a)
                            e4a: (r(i) if r(i) <= l(m) else x) == x = L.if_not_P1(c2)
                            e4b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                            e4: rf(i) == x = by(auto, e4b, e4a)
                            a2l: lf(i) <= rf(i) = linarith(e3, e4)
                        al: lf(i) <= rf(i) = auto
                        if r(m) <= l(i):
                            c3: r(m) <= l(i)
                            e5a: (l(i) if r(m) <= l(i) else r(m)) == l(i) = L.if_P1(c3)
                            e5b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                            e5: lg(i) == l(i) = by(auto, e5b, e5a)
                            e6a: (r(i) if r(m) <= l(i) else r(m)) == r(i) = L.if_P1(c3)
                            e6b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                            e6: rg(i) == r(i) = by(auto, e6b, e6a)
                            a1g: lg(i) <= rg(i) = linarith(e5, e6, li)
                        else:
                            c4: ~(r(m) <= l(i))
                            e7a: (l(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(c4)
                            e7b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                            e7: lg(i) == r(m) = by(auto, e7b, e7a)
                            e8a: (r(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(c4)
                            e8b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                            e8: rg(i) == r(m) = by(auto, e8b, e8a)
                            a2g: lg(i) <= rg(i) = linarith(e7, e8)
                        ag: lg(i) <= rg(i) = auto
                    lfle: all(lf(i) <= rf(i) for i in nat) = al
                    lgle: all(lg(i) <= rg(i) for i in nat) = ag
                    xl: x <= l(m) = L.conjD1(cm)
                    ry: r(m) <= y = L.conjD2(cm)
                    for i in nat:
                        if (i < m) & (lf(i) < rf(i)):
                            qf: (i < m) & (lf(i) < rf(i))
                            li2: l(i) <= r(i) = le
                            if ~(r(i) <= l(m)):
                                c5: ~(r(i) <= l(m))
                                e9a: (l(i) if r(i) <= l(m) else x) == x = L.if_not_P1(c5)
                                e9b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                                e9: lf(i) == x = by(auto, e9b, e9a)
                                e10a: (r(i) if r(i) <= l(m) else x) == x = L.if_not_P1(c5)
                                e10b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                                e10: rf(i) == x = by(auto, e10b, e10a)
                                bad: False = linarith(e9, e10, L.conjD2(qf))
                            c6: r(i) <= l(m) = by(auto, bad)
                            f1a: (l(i) if r(i) <= l(m) else x) == l(i) = L.if_P1(c6)
                            f1b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                            f1: lf(i) == l(i) = by(auto, f1b, f1a)
                            f2a: (r(i) if r(i) <= l(m) else x) == r(i) = L.if_P1(c6)
                            f2b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                            f2: rf(i) == r(i) = by(auto, f2b, f2a)
                            lr: l(i) < r(i) = linarith(f1, f2, L.conjD2(qf))
                            a4: i < Suc(m) = linarith(L.conjD1(qf))
                            q4 = L.conjI(a4, lr)
                            d3 = inn(i)
                            r2: (x <= l(i)) & (r(i) <= y) = by(d3, q4)
                            r3: (x <= lf(i)) & (rf(i) <= l(m)) = linarith(L.conjD1(r2), f1, f2, c6)
                    inf: all(implies((i < m) & (lf(i) < rf(i)), (x <= lf(i)) & (rf(i) <= l(m))) for i in nat) = r3
                    for i in nat:
                        if (i < m) & (lg(i) < rg(i)):
                            qg: (i < m) & (lg(i) < rg(i))
                            li3: l(i) <= r(i) = le
                            if ~(r(m) <= l(i)):
                                c7: ~(r(m) <= l(i))
                                g9a: (l(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(c7)
                                g9b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                                g9: lg(i) == r(m) = by(auto, g9b, g9a)
                                g10a: (r(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(c7)
                                g10b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                                g10: rg(i) == r(m) = by(auto, g10b, g10a)
                                badg: False = linarith(g9, g10, L.conjD2(qg))
                            c8: r(m) <= l(i) = by(auto, badg)
                            h1a: (l(i) if r(m) <= l(i) else r(m)) == l(i) = L.if_P1(c8)
                            h1b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                            h1: lg(i) == l(i) = by(auto, h1b, h1a)
                            h2a: (r(i) if r(m) <= l(i) else r(m)) == r(i) = L.if_P1(c8)
                            h2b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                            h2: rg(i) == r(i) = by(auto, h2b, h2a)
                            lr2: l(i) < r(i) = linarith(h1, h2, L.conjD2(qg))
                            a5: i < Suc(m) = linarith(L.conjD1(qg))
                            q5 = L.conjI(a5, lr2)
                            d4 = inn(i)
                            r4: (x <= l(i)) & (r(i) <= y) = by(d4, q5)
                            r5: (r(m) <= lg(i)) & (rg(i) <= y) = linarith(L.conjD2(r4), h1, h2, c8)
                    ing: all(implies((i < m) & (lg(i) < rg(i)), (r(m) <= lg(i)) & (rg(i) <= y)) for i in nat) = r5
                    for i in nat:
                        for j in nat:
                            for t in real:
                                if (i < m) & ((j < m) & ((lf(i) < t) & ((t <= rf(i)) & ((lf(j) < t) & (t <= rf(j)))))):
                                    qd: (i < m) & ((j < m) & ((lf(i) < t) & ((t <= rf(i)) & ((lf(j) < t) & (t <= rf(j))))))
                                    u1: (lf(i) < t) & ((t <= rf(i)) & ((lf(j) < t) & (t <= rf(j)))) = L.conjD2(L.conjD2(qd))
                                    if ~(r(i) <= l(m)):
                                        c9: ~(r(i) <= l(m))
                                        k1a: (l(i) if r(i) <= l(m) else x) == x = L.if_not_P1(c9)
                                        k1b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                                        k1: lf(i) == x = by(auto, k1b, k1a)
                                        k2a: (r(i) if r(i) <= l(m) else x) == x = L.if_not_P1(c9)
                                        k2b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                                        k2: rf(i) == x = by(auto, k2b, k2a)
                                        badk: False = linarith(k1, k2, L.conjD1(u1), L.conjD1(L.conjD2(u1)))
                                    ci: r(i) <= l(m) = by(auto, badk)
                                    if ~(r(j) <= l(m)):
                                        c10: ~(r(j) <= l(m))
                                        k3a: (l(j) if r(j) <= l(m) else x) == x = L.if_not_P1(c10)
                                        k3b: lf(j) == (l(j) if r(j) <= l(m) else x) = hlf
                                        k3: lf(j) == x = by(auto, k3b, k3a)
                                        k4a: (r(j) if r(j) <= l(m) else x) == x = L.if_not_P1(c10)
                                        k4b: rf(j) == (r(j) if r(j) <= l(m) else x) = hrf
                                        k4: rf(j) == x = by(auto, k4b, k4a)
                                        badk2: False = linarith(k3, k4, L.conjD1(L.conjD2(L.conjD2(u1))), L.conjD2(L.conjD2(L.conjD2(u1))))
                                    cj2: r(j) <= l(m) = by(auto, badk2)
                                    w1a: (l(i) if r(i) <= l(m) else x) == l(i) = L.if_P1(ci)
                                    w1b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                                    w1: lf(i) == l(i) = by(auto, w1b, w1a)
                                    w2a: (r(i) if r(i) <= l(m) else x) == r(i) = L.if_P1(ci)
                                    w2b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                                    w2: rf(i) == r(i) = by(auto, w2b, w2a)
                                    w3a: (l(j) if r(j) <= l(m) else x) == l(j) = L.if_P1(cj2)
                                    w3b: lf(j) == (l(j) if r(j) <= l(m) else x) = hlf
                                    w3: lf(j) == l(j) = by(auto, w3b, w3a)
                                    w4a: (r(j) if r(j) <= l(m) else x) == r(j) = L.if_P1(cj2)
                                    w4b: rf(j) == (r(j) if r(j) <= l(m) else x) = hrf
                                    w4: rf(j) == r(j) = by(auto, w4b, w4a)
                                    u2: (l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))) = linarith(L.conjD1(u1), L.conjD1(L.conjD2(u1)), L.conjD1(L.conjD2(L.conjD2(u1))), L.conjD2(L.conjD2(L.conjD2(u1))), w1, w2, w3, w4)
                                    a6: i < m = L.conjD1(qd)
                                    a7: j < m = L.conjD1(L.conjD2(qd))
                                    q6 = L.conjI(a6, L.conjI(a7, u2))
                                    d5 = dism(i, j, t)
                                    r6: i == j = by(d5, q6)
                    disf: all(implies((i < m) & ((j < m) & ((lf(i) < t) & ((t <= rf(i)) & ((lf(j) < t) & (t <= rf(j)))))), i == j) for i in nat for j in nat for t in real) = r6
                    for i in nat:
                        for j in nat:
                            for t in real:
                                if (i < m) & ((j < m) & ((lg(i) < t) & ((t <= rg(i)) & ((lg(j) < t) & (t <= rg(j)))))):
                                    qe: (i < m) & ((j < m) & ((lg(i) < t) & ((t <= rg(i)) & ((lg(j) < t) & (t <= rg(j))))))
                                    v1: (lg(i) < t) & ((t <= rg(i)) & ((lg(j) < t) & (t <= rg(j)))) = L.conjD2(L.conjD2(qe))
                                    if ~(r(m) <= l(i)):
                                        c11: ~(r(m) <= l(i))
                                        n1a: (l(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(c11)
                                        n1b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                                        n1: lg(i) == r(m) = by(auto, n1b, n1a)
                                        n2a: (r(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(c11)
                                        n2b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                                        n2: rg(i) == r(m) = by(auto, n2b, n2a)
                                        badn: False = linarith(n1, n2, L.conjD1(v1), L.conjD1(L.conjD2(v1)))
                                    di: r(m) <= l(i) = by(auto, badn)
                                    if ~(r(m) <= l(j)):
                                        c12: ~(r(m) <= l(j))
                                        n3a: (l(j) if r(m) <= l(j) else r(m)) == r(m) = L.if_not_P1(c12)
                                        n3b: lg(j) == (l(j) if r(m) <= l(j) else r(m)) = hlg
                                        n3: lg(j) == r(m) = by(auto, n3b, n3a)
                                        n4a: (r(j) if r(m) <= l(j) else r(m)) == r(m) = L.if_not_P1(c12)
                                        n4b: rg(j) == (r(j) if r(m) <= l(j) else r(m)) = hrg
                                        n4: rg(j) == r(m) = by(auto, n4b, n4a)
                                        badn2: False = linarith(n3, n4, L.conjD1(L.conjD2(L.conjD2(v1))), L.conjD2(L.conjD2(L.conjD2(v1))))
                                    dj2: r(m) <= l(j) = by(auto, badn2)
                                    z1a: (l(i) if r(m) <= l(i) else r(m)) == l(i) = L.if_P1(di)
                                    z1b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                                    z1: lg(i) == l(i) = by(auto, z1b, z1a)
                                    z2a: (r(i) if r(m) <= l(i) else r(m)) == r(i) = L.if_P1(di)
                                    z2b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                                    z2: rg(i) == r(i) = by(auto, z2b, z2a)
                                    z3a: (l(j) if r(m) <= l(j) else r(m)) == l(j) = L.if_P1(dj2)
                                    z3b: lg(j) == (l(j) if r(m) <= l(j) else r(m)) = hlg
                                    z3: lg(j) == l(j) = by(auto, z3b, z3a)
                                    z4a: (r(j) if r(m) <= l(j) else r(m)) == r(j) = L.if_P1(dj2)
                                    z4b: rg(j) == (r(j) if r(m) <= l(j) else r(m)) = hrg
                                    z4: rg(j) == r(j) = by(auto, z4b, z4a)
                                    v2: (l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))) = linarith(L.conjD1(v1), L.conjD1(L.conjD2(v1)), L.conjD1(L.conjD2(L.conjD2(v1))), L.conjD2(L.conjD2(L.conjD2(v1))), z1, z2, z3, z4)
                                    a8: i < m = L.conjD1(qe)
                                    a9: j < m = L.conjD1(L.conjD2(qe))
                                    q7 = L.conjI(a8, L.conjI(a9, v2))
                                    d6 = dism(i, j, t)
                                    r7: i == j = by(d6, q7)
                    disg: all(implies((i < m) & ((j < m) & ((lg(i) < t) & ((t <= rg(i)) & ((lg(j) < t) & (t <= rg(j)))))), i == j) for i in nat for j in nat for t in real) = r7
                    ihf = extend_int_sum(F, lf, rf, m, x, l(m))
                    cjf = L.conjI(mono, L.conjI(xl, L.conjI(lfle, L.conjI(inf, disf))))
                    sf: psum(lambda i: F(rf(i)) - F(lf(i)), m) <= F(l(m)) - F(x) = by(ihf, cjf)
                    ihg = extend_int_sum(F, lg, rg, m, r(m), y)
                    cjg = L.conjI(mono, L.conjI(ry, L.conjI(lgle, L.conjI(ing, disg))))
                    sg: psum(lambda i: F(rg(i)) - F(lg(i)), m) <= F(y) - F(r(m)) = by(ihg, cjg)
                    for i in nat:
                        if i < m:
                            il: i < m
                            li4: l(i) <= r(i) = le
                            if r(i) <= l(m):
                                p1: r(i) <= l(m)
                                e11a: (l(i) if r(i) <= l(m) else x) == l(i) = L.if_P1(p1)
                                e11b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                                e11: lf(i) == l(i) = by(auto, e11b, e11a)
                                e12a: (r(i) if r(i) <= l(m) else x) == r(i) = L.if_P1(p1)
                                e12b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                                e12: rf(i) == r(i) = by(auto, e12b, e12a)
                                nr: ~(r(m) <= l(i)) = linarith(p1, li4, ne2)
                                e13a: (l(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(nr)
                                e13b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                                e13: lg(i) == r(m) = by(auto, e13b, e13a)
                                e14a: (r(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(nr)
                                e14b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                                e14: rg(i) == r(m) = by(auto, e14b, e14a)
                                fa: F(lf(i)) == F(l(i)) == F(l(i)) = by(e11, L.eq_refl)
                                fb: F(rf(i)) == F(r(i)) == F(r(i)) = by(e12, L.eq_refl)
                                fc: F(lg(i)) == F(r(m)) == F(r(m)) = by(e13, L.eq_refl)
                                fd: F(rg(i)) == F(r(m)) == F(r(m)) = by(e14, L.eq_refl)
                                pw1: F(r(i)) - F(l(i)) == (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))) = linarith(fa, fb, fc, fd)
                            else:
                                p2: ~(r(i) <= l(m))
                                e15a: (l(i) if r(i) <= l(m) else x) == x = L.if_not_P1(p2)
                                e15b: lf(i) == (l(i) if r(i) <= l(m) else x) = hlf
                                e15: lf(i) == x = by(auto, e15b, e15a)
                                e16a: (r(i) if r(i) <= l(m) else x) == x = L.if_not_P1(p2)
                                e16b: rf(i) == (r(i) if r(i) <= l(m) else x) = hrf
                                e16: rf(i) == x = by(auto, e16b, e16a)
                                ga: F(lf(i)) == F(x) == F(x) = by(e15, L.eq_refl)
                                gb: F(rf(i)) == F(x) == F(x) = by(e16, L.eq_refl)
                                if r(m) <= l(i):
                                    p3: r(m) <= l(i)
                                    e17a: (l(i) if r(m) <= l(i) else r(m)) == l(i) = L.if_P1(p3)
                                    e17b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                                    e17: lg(i) == l(i) = by(auto, e17b, e17a)
                                    e18a: (r(i) if r(m) <= l(i) else r(m)) == r(i) = L.if_P1(p3)
                                    e18b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                                    e18: rg(i) == r(i) = by(auto, e18b, e18a)
                                    gc: F(lg(i)) == F(l(i)) == F(l(i)) = by(e17, L.eq_refl)
                                    gd: F(rg(i)) == F(r(i)) == F(r(i)) = by(e18, L.eq_refl)
                                    pw2: F(r(i)) - F(l(i)) == (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))) = linarith(ga, gb, gc, gd)
                                else:
                                    p4: ~(r(m) <= l(i))
                                    e19a: (l(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(p4)
                                    e19b: lg(i) == (l(i) if r(m) <= l(i) else r(m)) = hlg
                                    e19: lg(i) == r(m) = by(auto, e19b, e19a)
                                    e20a: (r(i) if r(m) <= l(i) else r(m)) == r(m) = L.if_not_P1(p4)
                                    e20b: rg(i) == (r(i) if r(m) <= l(i) else r(m)) = hrg
                                    e20: rg(i) == r(m) = by(auto, e20b, e20a)
                                    he: F(lg(i)) == F(r(m)) == F(r(m)) = by(e19, L.eq_refl)
                                    hf: F(rg(i)) == F(r(m)) == F(r(m)) = by(e20, L.eq_refl)
                                    if l(i) < r(i):
                                        ni: l(i) < r(i)
                                        tt: (l(i) < min(r(i), r(m))) & ((min(r(i), r(m)) <= r(i)) & ((l(m) < min(r(i), r(m))) & (min(r(i), r(m)) <= r(m)))) = linarith(ni, p2, p4, ne2)
                                        a6: i < Suc(m) = linarith(il)
                                        a7: m < Suc(m) = linarith
                                        q8 = L.conjI(a6, L.conjI(a7, tt))
                                        d7 = dis(i, m, min(r(i), r(m)))
                                        im: i == m = by(d7, q8)
                                        bad8: False = linarith(im, il)
                                    ei: ~(l(i) < r(i)) = by(auto, bad8)
                                    zz: l(i) == r(i) = linarith(ei, li4)
                                    zf: F(l(i)) == F(r(i)) == F(r(i)) = by(zz, L.eq_refl)
                                    pw3: F(r(i)) - F(l(i)) == (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))) = linarith(zf, ga, gb, he, hf)
                                pw4: F(r(i)) - F(l(i)) == (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))) = auto
                            pw: F(r(i)) - F(l(i)) == (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))) = auto
                    pc: psum(lambda i: F(r(i)) - F(l(i)), m) == psum(lambda i: (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))), m) = L.psum_cong(pw)
                    pa: psum(lambda i: (F(rf(i)) - F(lf(i))) + (F(rg(i)) - F(lg(i))), m) == psum(lambda i: F(rf(i)) - F(lf(i)), m) + psum(lambda i: F(rg(i)) - F(lg(i)), m) = L.psum_add
                    res2: psum(lambda i: F(r(i)) - F(l(i)), Suc(m)) <= F(y) - F(x) = linarith(sm, pc, pa, sf, sg)
                res: psum(lambda i: F(r(i)) - F(l(i)), Suc(m)) <= F(y) - F(x) = auto

@theorem(theory='measure_extension')
def extend_psum_len(v: Fn[nat, real], n: nat, k: nat):
    show(implies(all(0 <= v(i) for i in nat), psum(v, n) <= psum(v, n + k)))
    match k:
        case 0:
            if all(0 <= v(i) for i in nat):
                h: all(0 <= v(i) for i in nat)
                z0: n + 0 == n = linarith
                r0: psum(v, n + 0) == psum(v, n) == psum(v, n) = by(z0, L.eq_refl)
                r: psum(v, n) <= psum(v, n + 0) = linarith(r0)
        case Suc(j):
            ih = extend_psum_len(v=v, n=n, k=j)
            sk: n + Suc(j) == Suc(n + j) = linarith
            if all(0 <= v(i) for i in nat):
                h: all(0 <= v(i) for i in nat)
                prev: psum(v, n) <= psum(v, n + j) = by(ih, h)
                s1: psum(v, Suc(n + j)) == psum(v, n + j) + v(n + j) = L.psum_def_2
                nn: 0 <= v(n + j) = h
                s2: psum(v, n + Suc(j)) == psum(v, Suc(n + j)) == psum(v, Suc(n + j)) = by(sk, L.eq_refl)
                r1: psum(v, n) <= psum(v, n + Suc(j)) = linarith(prev, s1, nn, s2)


@theorem(theory='measure_extension')
def extend_int_cover(F: Fn[real, real], l: Fn[nat, real], r: Fn[nat, real], x: real, y: real, B: real):
    "Finitely many of countably many open intervals that cover a closed interval carry its increase."
    mono, xy, le, cov, bd = given(all(implies(u <= v, F(u) <= F(v)) for u in real for v in real), x <= y, all(l(i) <= r(i) for i in nat), all(implies((x <= t) & (t <= y), any((l(i) < t) & (t < r(i)) for i in nat)) for t in real), all(psum(lambda i: F(r(i)) - F(l(i)), n) <= B for n in nat))
    show(F(y) - F(x) <= B)

    def c(i: nat):
        return F(r(i)) - F(l(i))

    for i in nat:
        li: l(i) <= r(i) = le
        m1 = mono(l(i), r(i))
        fle: F(l(i)) <= F(r(i)) = by(m1, li)
        cn: 0 <= F(r(i)) - F(l(i)) = linarith(fle)
    for s in real:
        if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds):
            hp: (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)
            e1: any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = L.conjD2(hp)
            U, hU = choose(e1)
            N, hN = choose(hU)
            fs: F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N) = L.conjD2(hN)
            for i in nat:
                ci: 0 <= F(r(i)) - F(l(i)) = cn
                if U(i):
                    u1: U(i)
                    t1: ((F(r(i)) - F(l(i))) if U(i) else real(0)) == F(r(i)) - F(l(i)) = L.if_P1(u1)
                    b1: ((F(r(i)) - F(l(i))) if U(i) else real(0)) <= F(r(i)) - F(l(i)) = linarith(t1)
                else:
                    u2: ~U(i)
                    t2: ((F(r(i)) - F(l(i))) if U(i) else real(0)) == real(0) = L.if_not_P1(u2)
                    b2: ((F(r(i)) - F(l(i))) if U(i) else real(0)) <= F(r(i)) - F(l(i)) = linarith(t2, ci)
                tle: ((F(r(i)) - F(l(i))) if U(i) else real(0)) <= F(r(i)) - F(l(i)) = auto
            pm: psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N) <= psum(lambda i: F(r(i)) - F(l(i)), N) = L.psum_mono(tle)
            pb: psum(lambda i: F(r(i)) - F(l(i)), N) <= B = bd
            res: F(s) - F(x) <= B = linarith(fs, pm, pb)
        bnd: implies((x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds), F(s) - F(x) <= B) = auto
    if ~(F(y) - F(x) <= B):
        neg: ~(F(y) - F(x) <= B)
        for t in real:
            mt: (t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) == ((x <= t) & any(any(all(implies(U(i), r(i) <= t) for i in nat) & (F(t) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)) = L.member_collect
            if t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}:
                tS: t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}
                pt: (x <= t) & any(any(all(implies(U(i), r(i) <= t) for i in nat) & (F(t) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = by(mt, tS)
                b0 = bnd(t)
                fb: F(t) - F(x) <= B = by(b0, pt)
                if y <= t:
                    yt: y <= t
                    mm = mono(y, t)
                    fy: F(y) <= F(t) = by(mm, yt)
                    bad: False = linarith(fy, fb, neg)
                nyt: ~(y <= t) = by(auto, bad)
                lty: t <= y = linarith(nyt)
            ub0: implies(t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}, t <= y) = auto
        ub: all(implies(t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}, t <= y) for t in real) = ub0

        def U0(i: nat):
            return ~(i == i)

        for i in nat:
            if U0(i):
                u0: U0(i)
                bad0: False = by(auto, u0)
                f0a: r(i) <= x = by(auto, bad0)
            f0: implies(U0(i), r(i) <= x) = auto
        s0: psum(lambda i: (F(r(i)) - F(l(i))) if U0(i) else real(0), 0) == 0 = L.psum_def_1
        x0: F(x) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U0(i) else real(0), 0) = linarith(s0)
        x1 = L.conjI(f0, x0)
        x2: any(all(implies(U0(i), r(i) <= x) for i in nat) & (F(x) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U0(i) else real(0), N)) for N in nat) = by(x1, witness=0)
        x3: any(any(all(implies(U(i), r(i) <= x) for i in nat) & (F(x) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = by(x2, witness=U0)
        xx: x <= x = linarith
        x4: (x <= x) & any(any(all(implies(U(i), r(i) <= x) for i in nat) & (F(x) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = L.conjI(xx, x3)
        mx: (x in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) == ((x <= x) & any(any(all(implies(U(i), r(i) <= x) for i in nat) & (F(x) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)) = L.member_collect
        xS: x in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)} = by(mx, x4)
        if {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)} == Set[real]():
            es: {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)} == Set[real]()
            x5: x in Set[real]() = by(es, xS)
            em: ~(x in Set[real]()) = L.member_empty
            bad2: False = by(auto, x5, em)
        ne2: ~({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)} == Set[real]()) = by(auto, bad2)
        xx2: x <= x = linarith
        lo: x <= sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) = L.real_le_sup(xS, xx2, ub)
        hi: sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) <= y = L.real_sup_le(ne2, ub)
        cz: (x <= sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)})) & (sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) <= y) = L.conjI(lo, hi)
        cv1 = cov(sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}))
        cv: any((l(i) < sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)})) & (sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) < r(i)) for i in nat) = by(cv1, cz)
        m, hm = choose(cv)
        lm: l(m) < sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) = L.conjD1(hm)
        rm: sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) < r(m) = L.conjD2(hm)
        if ~any((t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) & (l(m) < t) for t in real):
            nn: ~any((t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) & (l(m) < t) for t in real)
            for t in real:
                if t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}:
                    tS2: t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}
                    if l(m) < t:
                        lt1: l(m) < t
                        ex1: (t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) & (l(m) < t) = L.conjI(tS2, lt1)
                        ex2: any((t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) & (l(m) < t) for t in real) = by(ex1, witness=t)
                        bad3: False = by(auto, ex2, nn)
                    nl1: ~(l(m) < t) = by(auto, bad3)
                    le1: t <= l(m) = linarith(nl1)
                le2: implies(t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}, t <= l(m)) = auto
            al: all(implies(t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}, t <= l(m)) for t in real) = le2
            sle: sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) <= l(m) = L.real_sup_le(ne2, al)
            bad4: False = linarith(sle, lm)
        got: any((t in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) & (l(m) < t) for t in real) = by(auto, bad4)
        s, hs = choose(got)
        sS: s in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)} = L.conjD1(hs)
        ls: l(m) < s = L.conjD2(hs)
        ms: (s in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) == ((x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)) = L.member_collect
        ps: (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = by(ms, sS)
        e2: any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = L.conjD2(ps)
        U, hU = choose(e2)
        N, hN = choose(hU)
        ur: all(implies(U(i), r(i) <= s) for i in nat) = L.conjD1(hN)
        fs: F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N) = L.conjD2(hN)
        ss: s <= s = linarith
        sz: s <= sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) = L.real_le_sup(sS, ss, ub)
        if U(m):
            um: U(m)
            u3 = ur(m)
            rs: r(m) <= s = by(u3, um)
            bad5: False = linarith(rs, sz, rm)
        num: ~U(m) = by(auto, bad5)

        def U1(i: nat):
            return U(i) | (i == m)

        def t0(i: nat):
            return (F(r(i)) - F(l(i))) if U(i) else real(0)

        def t1(i: nat):
            return (F(r(i)) - F(l(i))) if U1(i) else real(0)

        for i in nat:
            ci: 0 <= F(r(i)) - F(l(i)) = cn
            if i == m:
                im: i == m
                n1: ~U(i) = by(auto, im, num)
                a1: (F(r(i)) - F(l(i)) if U(i) else real(0)) == 0 = L.if_not_P1(n1)
                o1: U(i) | (i == m) = by(auto, im)
                a2: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == F(r(i)) - F(l(i)) = L.if_P1(o1)
                a3: ((F(r(m)) - F(l(m))) if i == m else real(0)) == (F(r(m)) - F(l(m))) = L.if_P1(im)
                fr: F(r(i)) == F(r(m)) == F(r(m)) = by(im, L.eq_refl)
                fl: F(l(i)) == F(l(m)) == F(l(m)) = by(im, L.eq_refl)
                p1: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == (F(r(i)) - F(l(i)) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)) = linarith(a1, a2, a3, fr, fl)
            else:
                imn: ~(i == m)
                a4: ((F(r(m)) - F(l(m))) if i == m else real(0)) == 0 = L.if_not_P1(imn)
                if U(i):
                    u4: U(i)
                    a5: (F(r(i)) - F(l(i)) if U(i) else real(0)) == F(r(i)) - F(l(i)) = L.if_P1(u4)
                    o2: U(i) | (i == m) = by(auto, u4)
                    a6: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == F(r(i)) - F(l(i)) = L.if_P1(o2)
                    p2: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == (F(r(i)) - F(l(i)) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)) = linarith(a4, a5, a6)
                else:
                    u5: ~U(i)
                    a7: (F(r(i)) - F(l(i)) if U(i) else real(0)) == 0 = L.if_not_P1(u5)
                    o3: ~(U(i) | (i == m)) = by(auto, u5, imn)
                    a8: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == 0 = L.if_not_P1(o3)
                    p3: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == (F(r(i)) - F(l(i)) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)) = linarith(a4, a7, a8)
                p4: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == (F(r(i)) - F(l(i)) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)) = auto
            pw: (F(r(i)) - F(l(i)) if U1(i) else real(0)) == (F(r(i)) - F(l(i)) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)) = auto
            if U(i):
                u9: U(i)
                e9: (F(r(i)) - F(l(i)) if U(i) else real(0)) == F(r(i)) - F(l(i)) = L.if_P1(u9)
                g9: 0 <= (F(r(i)) - F(l(i)) if U(i) else real(0)) = linarith(e9, ci)
            else:
                u10: ~U(i)
                e10: (F(r(i)) - F(l(i)) if U(i) else real(0)) == 0 = L.if_not_P1(u10)
                g10: 0 <= (F(r(i)) - F(l(i)) if U(i) else real(0)) = linarith(e10)
            ge: 0 <= (F(r(i)) - F(l(i)) if U(i) else real(0)) = auto
        pc: psum(lambda i: (F(r(i)) - F(l(i))) if U1(i) else real(0), (N + Suc(m))) == psum(lambda i: ((F(r(i)) - F(l(i))) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)), (N + Suc(m))) = L.psum_cong(pw)
        pa: psum(lambda i: ((F(r(i)) - F(l(i))) if U(i) else real(0)) + ((F(r(m)) - F(l(m))) if i == m else real(0)), (N + Suc(m))) == psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), (N + Suc(m))) + psum(lambda j: (F(r(m)) - F(l(m))) if j == m else real(0), (N + Suc(m))) = L.psum_add
        pp: psum(lambda j: (F(r(m)) - F(l(m))) if j == m else real(0), (N + Suc(m))) == ((F(r(m)) - F(l(m))) if m < (N + Suc(m)) else real(0)) = extend_psum_point(c=(F(r(m)) - F(l(m))), q=m, n=(N + Suc(m)))
        mM: m < (N + Suc(m)) = linarith
        pq: ((F(r(m)) - F(l(m))) if m < (N + Suc(m)) else real(0)) == (F(r(m)) - F(l(m))) = L.if_P1(mM)
        pl = extend_psum_len(v=lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), n=N, k=Suc(m))
        plen: psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), (N + Suc(m))) = by(pl, ge)
        ms2 = mono(l(m), s)
        lss: l(m) <= s = linarith(ls)
        fl2: F(l(m)) <= F(s) = by(ms2, lss)
        big: F(r(m)) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U1(i) else real(0), (N + Suc(m))) = linarith(fs, fl2, pc, pa, pp, pq, plen)
        for i in nat:
            if U1(i):
                o4: U(i) | (i == m) = auto
                if U(i):
                    u6: U(i)
                    u7 = ur(i)
                    rs2: r(i) <= s = by(u7, u6)
                    g1: r(i) <= r(m) = linarith(rs2, sz, rm)
                else:
                    u8: ~U(i)
                    im2: i == m = by(auto, o4, u8)
                    ri: r(i) == r(m) == r(m) = by(im2, L.eq_refl)
                    g2: r(i) <= r(m) = linarith(ri)
                g3: r(i) <= r(m) = auto
            f1: implies(U1(i), r(i) <= r(m)) = auto
        y1 = L.conjI(f1, big)
        y2: any(all(implies(U1(i), r(i) <= r(m)) for i in nat) & (F(r(m)) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U1(i) else real(0), K)) for K in nat) = by(y1, witness=(N + Suc(m)))
        y3: any(any(all(implies(U(i), r(i) <= r(m)) for i in nat) & (F(r(m)) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = by(y2, witness=U1)
        xr: x <= r(m) = linarith(lo, rm)
        y4: (x <= r(m)) & any(any(all(implies(U(i), r(i) <= r(m)) for i in nat) & (F(r(m)) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds) = L.conjI(xr, y3)
        mr: (r(m) in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) == ((x <= r(m)) & any(any(all(implies(U(i), r(i) <= r(m)) for i in nat) & (F(r(m)) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)) = L.member_collect
        rS: r(m) in {s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)} = by(mr, y4)
        rr: r(m) <= r(m) = linarith
        rz: r(m) <= sup({s for s in real if (x <= s) & any(any(all(implies(U(i), r(i) <= s) for i in nat) & (F(s) - F(x) <= psum(lambda i: (F(r(i)) - F(l(i))) if U(i) else real(0), N)) for N in nat) for U in natpreds)}) = L.real_le_sup(rS, rr, ub)
        bad6: False = linarith(rz, rm)
    return by(auto, bad6)

@theorem(theory='measure_extension')
def extend_stieltjes_parts(F: Fn[real, real]):
    h = given(stieltjes_function(F))
    show(all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & all(implies(real(0) < e, any((real(0) < d) & all(implies((x < y) & (y < x + d), F(y) < F(x) + e) for y in real) for d in real)) for x in real for e in real))
    d: stieltjes_function(F) == (all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & all(implies(real(0) < e, any((real(0) < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real)) = L.stieltjes_function_def
    hh: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & all(implies(real(0) < e, any((real(0) < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real) = by(d, h)
    mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(hh)
    rc = L.conjD2(hh)
    for x in real:
        for e in real:
            if real(0) < e:
                he: real(0) < e
                r1 = rc(x, e)
                ex: any((real(0) < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real) = by(r1, he)
                d0, hd = choose(ex)
                dp: real(0) < d0 = L.conjD1(hd)
                da: all(implies(x < y, implies(y < x + d0, F(y) < F(x) + e)) for y in real) = L.conjD2(hd)
                for y in real:
                    if (x < y) & (y < x + d0):
                        q: (x < y) & (y < x + d0)
                        k = da(y)
                        k1: implies(y < x + d0, F(y) < F(x) + e) = by(k, L.conjD1(q))
                        res: F(y) < F(x) + e = by(k1, L.conjD2(q))
                    im: implies((x < y) & (y < x + d0), F(y) < F(x) + e) = auto
                both = L.conjI(dp, im)
                ex2: any((real(0) < d) & all(implies((x < y) & (y < x + d), F(y) < F(x) + e) for y in real) for d in real) = by(both, witness=d0)
            ee: implies(real(0) < e, any((real(0) < d) & all(implies((x < y) & (y < x + d), F(y) < F(x) + e) for y in real) for d in real)) = auto
    return L.conjI(mono, ee)


@theorem(theory='measure_extension')
def extend_stieltjes_subadd(F: Fn[real, real], l: Fn[nat, real], r: Fn[nat, real], x: real, y: real, B: real):
    "The increase of an interval is at most the sum over countably many half-open intervals that cover it."
    h, xy, le, cov, bd = given(stieltjes_function(F), x <= y, all(l(i) <= r(i) for i in nat), all(implies((x < t) & (t <= y), any((l(i) < t) & (t <= r(i)) for i in nat)) for t in real), all(psum(lambda i: F(r(i)) - F(l(i)), n) <= B for n in nat))
    show(F(y) - F(x) <= B)
    sp = extend_stieltjes_parts(h)
    mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(sp)
    rc = L.conjD2(sp)
    b0: psum(lambda i: F(r(i)) - F(l(i)), 0) <= B = bd
    s0: psum(lambda i: F(r(i)) - F(l(i)), 0) == 0 = L.psum_def_1
    B0: real(0) <= B = linarith(b0, s0)
    if ~(x < y):
        nl: ~(x < y)
        xe: x == y = linarith(nl, xy)
        fe: F(x) == F(y) == F(y) = by(xe, L.eq_refl)
        r0: F(y) - F(x) <= B = linarith(fe, B0)
    if x < y:
        xly: x < y
        for e in real:
            if real(0) < e:
                he: real(0) < e
                a0 = rc(x, e)
                a1: any((real(0) < d) & all(implies((x < z) & (z < x + d), F(z) < F(x) + e) for z in real) for d in real) = by(a0, he)
                d0, hd = choose(a1)
                dp: real(0) < d0 = L.conjD1(hd)
                da: all(implies((x < z) & (z < x + d0), F(z) < F(x) + e) for z in real) = L.conjD2(hd)
                xX: x < min(x + d0 / 2, y) = linarith(dp, xly)
                Xy: min(x + d0 / 2, y) <= y = linarith
                Xd: min(x + d0 / 2, y) < x + d0 = linarith(dp)
                k1 = da(min(x + d0 / 2, y))
                c1 = L.conjI(xX, Xd)
                fX: F(min(x + d0 / 2, y)) < F(x) + e = by(k1, c1)
                for n in nat:
                    hp: 0 < real(1) / 2 = linarith
                    pp: 0 < power(real(1) / 2, n + 1) = L.real_pow_lt(hp)
                    wp: 0 < e * power(real(1) / 2, n + 1) = L.real_lt_mul(he, pp)
                    b1 = rc(r(n), e * power(real(1) / 2, n + 1))
                    b2: any((real(0) < d) & all(implies((r(n) < z) & (z < r(n) + d), F(z) < F(r(n)) + e * power(real(1) / 2, n + 1)) for z in real) for d in real) = by(b1, wp)
                    d1, he1 = choose(b2)
                    dp1: real(0) < d1 = L.conjD1(he1)
                    da1: all(implies((r(n) < z) & (z < r(n) + d1), F(z) < F(r(n)) + e * power(real(1) / 2, n + 1)) for z in real) = L.conjD2(he1)
                    s1: r(n) < r(n) + d1 / 2 = linarith(dp1)
                    s2: r(n) + d1 / 2 < r(n) + d1 = linarith(dp1)
                    k2 = da1(r(n) + d1 / 2)
                    c2 = L.conjI(s1, s2)
                    s3: F(r(n) + d1 / 2) < F(r(n)) + e * power(real(1) / 2, n + 1) = by(k2, c2)
                    c3 = L.conjI(s1, s3)
                    ex: any((r(n) < t) & (F(t) < F(r(n)) + e * power(real(1) / 2, n + 1)) for t in real) = by(c3, witness=r(n) + d1 / 2)
                q: all(any((r(n) < t) & (F(t) < F(r(n)) + e * power(real(1) / 2, n + 1)) for t in real) for n in nat) = ex
                sk: any(all((r(n) < s(n)) & (F(s(n)) < F(r(n)) + e * power(real(1) / 2, n + 1)) for n in nat) for s in realseqs) = by(L.skolem_thm, q)
                s, hs = choose(sk)
                for n in nat:
                    a2 = hs(n)
                    rs: r(n) < s(n) = L.conjD1(a2)
                    fs: F(s(n)) < F(r(n)) + e * power(real(1) / 2, n + 1) = L.conjD2(a2)
                    ln: l(n) <= r(n) = le
                    ls: l(n) <= s(n) = linarith(ln, rs)
                    cmp: F(s(n)) - F(l(n)) <= (F(r(n)) - F(l(n))) + e * power(real(1) / 2, n + 1) = linarith(fs)
                lsa: all(l(n) <= s(n) for n in nat) = ls
                for t in real:
                    if (min(x + d0 / 2, y) <= t) & (t <= y):
                        q2: (min(x + d0 / 2, y) <= t) & (t <= y)
                        xt: x < t = linarith(xX, L.conjD1(q2))
                        c4 = L.conjI(xt, L.conjD2(q2))
                        cv1 = cov(t)
                        cv2: any((l(i) < t) & (t <= r(i)) for i in nat) = by(cv1, c4)
                        i, hi = choose(cv2)
                        a3 = hs(i)
                        rs2: r(i) < s(i) = L.conjD1(a3)
                        lt1: t < s(i) = linarith(L.conjD2(hi), rs2)
                        c5 = L.conjI(L.conjD1(hi), lt1)
                        got: any((l(i) < t) & (t < s(i)) for i in nat) = by(c5, witness=i)
                    cvi: implies((min(x + d0 / 2, y) <= t) & (t <= y), any((l(i) < t) & (t < s(i)) for i in nat)) = auto
                cvs: all(implies((min(x + d0 / 2, y) <= t) & (t <= y), any((l(i) < t) & (t < s(i)) for i in nat)) for t in real) = cvi
                for m in nat:
                    pm: psum(lambda i: F(s(i)) - F(l(i)), m) <= psum(lambda i: (F(r(i)) - F(l(i))) + e * power(real(1) / 2, i + 1), m) = L.psum_mono(cmp)
                    pa: psum(lambda i: (F(r(i)) - F(l(i))) + e * power(real(1) / 2, i + 1), m) == psum(lambda i: F(r(i)) - F(l(i)), m) + psum(lambda i: e * power(real(1) / 2, i + 1), m) = L.psum_add
                    pc: psum(lambda i: e * power(real(1) / 2, i + 1), m) == e * psum(lambda i: power(real(1) / 2, i + 1), m) = L.psum_scale
                    pg = extend_geom(m)
                    hp2: 0 < real(1) / 2 = linarith
                    qq: 0 < power(real(1) / 2, m) = L.real_pow_lt(hp2)
                    le1: psum(lambda i: power(real(1) / 2, i + 1), m) <= 1 = linarith(pg, qq)
                    z0: 0 <= e = linarith(he)
                    z1: 0 <= 1 - psum(lambda i: power(real(1) / 2, i + 1), m) = linarith(le1)
                    z2: 0 <= e * (1 - psum(lambda i: power(real(1) / 2, i + 1), m)) = L.real_le_mul(z0, z1)
                    z3: e * (1 - psum(lambda i: power(real(1) / 2, i + 1), m)) == e - e * psum(lambda i: power(real(1) / 2, i + 1), m) = ring
                    bb: psum(lambda i: F(r(i)) - F(l(i)), m) <= B = bd
                    tot: psum(lambda i: F(s(i)) - F(l(i)), m) <= B + e = linarith(pm, pa, pc, z2, z3, bb)
                tots: all(psum(lambda i: F(s(i)) - F(l(i)), m) <= B + e for m in nat) = tot
                Xy2: min(x + d0 / 2, y) <= y = linarith
                big: F(y) - F(min(x + d0 / 2, y)) <= B + e = extend_int_cover(mono, Xy2, lsa, cvs, tots)
                res: F(y) - F(x) <= B + e * 2 = linarith(big, fX)
            al: implies(real(0) < e, F(y) - F(x) <= B + e * 2) = auto
        alle: all(implies(real(0) < e, F(y) - F(x) <= B + e * 2) for e in real) = al
        two: real(0) <= 2 = linarith
        r1: F(y) - F(x) <= B = L.measure_le_all(two, alle)
    return by(auto, r0, r1)

@theorem(theory='measure_extension')
def stieltjes_premeasure(F: Fn[real, real]):
    "The increase of an increasing right continuous function is a premeasure on the half-open intervals. Tao, Theorem 1.7.9."
    h = given(stieltjes_function(F))
    show(is_premeasure(half_open_sets, stieltjes_value(F)))
    mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(extend_stieltjes_parts(h))
    s0 = extend_half_semiring()
    z0: real(0) <= 0 = linarith
    for t in real:
        m1: (t in {t for t in real if (real(0) < t) & (t <= 0)}) == ((real(0) < t) & (t <= 0)) = L.member_collect
        em: ~(t in Set[real]()) = L.member_empty
        if (real(0) < t) & (t <= 0):
            k: (real(0) < t) & (t <= 0)
            bad: False = linarith(L.conjD1(k), L.conjD2(k))
        ee: (t in {t for t in real if (real(0) < t) & (t <= 0)}) == (t in Set[real]()) = by(auto, m1, em, bad)
    eq: {t for t in real if (real(0) < t) & (t <= 0)} == Set[real]() = L.member_ext(ee)
    v0: stieltjes_value(F, {t for t in real if (real(0) < t) & (t <= 0)}) == F(0) - F(0) = extend_stieltjes_value(z0)
    v1: stieltjes_value(F, {t for t in real if (real(0) < t) & (t <= 0)}) == 0 = linarith(v0)
    ez: stieltjes_value(F, Set[real]()) == 0 = by(eq, v1)
    for A in realsets:
        if A in half_open_sets:
            hA: A in half_open_sets
            x1 = extend_half_elim(hA)
            a0, y1 = choose(x1)
            b0, z1 = choose(y1)
            ab: a0 <= b0 = L.conjD1(z1)
            ea: A == {t for t in real if (a0 < t) & (t <= b0)} = L.conjD2(z1)
            sv: stieltjes_value(F, {t for t in real if (a0 < t) & (t <= b0)}) == F(b0) - F(a0) = extend_stieltjes_value(ab)
            m2 = mono(a0, b0)
            fab: F(a0) <= F(b0) = by(m2, ab)
            nn0: 0 <= stieltjes_value(F, {t for t in real if (a0 < t) & (t <= b0)}) = linarith(sv, fab)
            nn: 0 <= stieltjes_value(F, A) = by(ea, nn0)
    for S in realsetseqs:
        if all(S(n) in half_open_sets for n in nat):
            hS: all(S(n) in half_open_sets for n in nat)
            if all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real):
                dj: all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real)
                if {w for w in real if any(w in S(n) for n in nat)} in half_open_sets:
                    hU: {w for w in real if any(w in S(n) for n in nat)} in half_open_sets
                    for n in nat:
                        sn: S(n) in half_open_sets = hS
                        q: any(any((a <= b) & (S(n) == {t for t in real if (a < t) & (t <= b)}) for b in real) for a in real) = extend_half_elim(sn)
                    qa: all(any(any((a <= b) & (S(n) == {t for t in real if (a < t) & (t <= b)}) for b in real) for a in real) for n in nat) = q
                    skl: any(all(any((l(n) <= b) & (S(n) == {t for t in real if (l(n) < t) & (t <= b)}) for b in real) for n in nat) for l in realseqs) = by(L.skolem_thm, qa)
                    l, hl = choose(skl)
                    skr: any(all((l(n) <= r(n)) & (S(n) == {t for t in real if (l(n) < t) & (t <= r(n))}) for n in nat) for r in realseqs) = by(L.skolem_thm, hl)
                    r, hr = choose(skr)
                    for n in nat:
                        k0 = hr(n)
                        lr: l(n) <= r(n) = L.conjD1(k0)
                        es: S(n) == {t for t in real if (l(n) < t) & (t <= r(n))} = L.conjD2(k0)
                        sv2: stieltjes_value(F, {t for t in real if (l(n) < t) & (t <= r(n))}) == F(r(n)) - F(l(n)) = extend_stieltjes_value(lr)
                        ps: stieltjes_value(F, S(n)) == F(r(n)) - F(l(n)) = by(es, sv2)
                    u1 = extend_half_elim(hU)
                    x, y1 = choose(u1)
                    y, z1 = choose(y1)
                    xy: x <= y = L.conjD1(z1)
                    eu: {w for w in real if any(w in S(n) for n in nat)} == {t for t in real if (x < t) & (t <= y)} = L.conjD2(z1)
                    for t in real:
                        cU: (t in {w for w in real if any(w in S(n) for n in nat)}) == any(t in S(n) for n in nat) = L.member_collect
                        cI: (t in {t for t in real if (x < t) & (t <= y)}) == ((x < t) & (t <= y)) = L.member_collect
                        eq1: (t in {w for w in real if any(w in S(n) for n in nat)}) == (t in {t for t in real if (x < t) & (t <= y)}) = by(auto, eu)
                        cv0: any(t in S(n) for n in nat) == ((x < t) & (t <= y)) = by(auto, cU, cI, eq1)
                    for n in nat:
                        for t in real:
                            cn: (t in {t for t in real if (l(n) < t) & (t <= r(n))}) == ((l(n) < t) & (t <= r(n))) = L.member_collect
                            es2: S(n) == {t for t in real if (l(n) < t) & (t <= r(n))} = es
                            mm: (t in S(n)) == ((l(n) < t) & (t <= r(n))) = by(auto, es2, cn)
                    for i in nat:
                        for j in nat:
                            for t in real:
                                if (l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))):
                                    q1: (l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j))))
                                    mi = mm(i, t)
                                    mj = mm(j, t)
                                    c1: (l(i) < t) & (t <= r(i)) = L.conjI(L.conjD1(q1), L.conjD1(L.conjD2(q1)))
                                    c2: (l(j) < t) & (t <= r(j)) = L.conjI(L.conjD1(L.conjD2(L.conjD2(q1))), L.conjD2(L.conjD2(L.conjD2(q1))))
                                    ti: t in S(i) = by(auto, mi, c1)
                                    tj: t in S(j) = by(auto, mj, c2)
                                    both = L.conjI(ti, tj)
                                    d0 = dj(i, j, t)
                                    ij: i == j = by(d0, both)
                    for n in nat:
                        if l(n) < r(n):
                            lt: l(n) < r(n)
                            m3 = mm(n, r(n))
                            c3: (l(n) < r(n)) & (r(n) <= r(n)) = by(auto, lt)
                            rin: r(n) in S(n) = by(auto, m3, c3)
                            ex: any(r(n) in S(k) for k in nat) = by(rin, witness=n)
                            cr = cv0(r(n))
                            rr: (x < r(n)) & (r(n) <= y) = by(auto, cr, ex)
                            if ~(x <= l(n)):
                                nx: ~(x <= l(n))
                                t1: (l(n) < min(x, r(n))) & (min(x, r(n)) <= r(n)) = linarith(nx, lt)
                                m4 = mm(n, min(x, r(n)))
                                tin: min(x, r(n)) in S(n) = by(auto, m4, t1)
                                ex2: any(min(x, r(n)) in S(k) for k in nat) = by(tin, witness=n)
                                cm = cv0(min(x, r(n)))
                                w1: (x < min(x, r(n))) & (min(x, r(n)) <= y) = by(auto, cm, ex2)
                                bad: False = linarith(L.conjD1(w1))
                            xl: x <= l(n) = by(auto, bad)
                            res: (x <= l(n)) & (r(n) <= y) = L.conjI(xl, L.conjD2(rr))
                        cont: implies(l(n) < r(n), (x <= l(n)) & (r(n) <= y)) = auto
                    le: all(l(n) <= r(n) for n in nat) = lr
                    for n in nat:
                        m5 = mono(l(n), r(n))
                        fl: F(l(n)) <= F(r(n)) = by(m5, le)
                        s1: psum(lambda i: stieltjes_value(F, S(i)), Suc(n)) == psum(lambda i: stieltjes_value(F, S(i)), n) + stieltjes_value(F, S(n)) = L.psum_def_2
                        p0: stieltjes_value(F, S(n)) == F(r(n)) - F(l(n)) = ps
                        inc: psum(lambda i: stieltjes_value(F, S(i)), n) <= psum(lambda i: stieltjes_value(F, S(i)), Suc(n)) = linarith(s1, p0, fl)
                    for n in nat:
                        for i in nat:
                            if i < n:
                                il: i < n
                                qq: stieltjes_value(F, S(i)) == F(r(i)) - F(l(i)) = ps
                        pc: psum(lambda i: stieltjes_value(F, S(i)), n) == psum(lambda i: F(r(i)) - F(l(i)), n) = L.psum_cong(qq)
                        for i in nat:
                            for j in nat:
                                for t in real:
                                    if (i < n) & ((j < n) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j)))))):
                                        q5: (i < n) & ((j < n) & ((l(i) < t) & ((t <= r(i)) & ((l(j) < t) & (t <= r(j))))))
                                        q6 = L.conjD2(L.conjD2(q5))
                                        d1 = ij(i, j, t)
                                        r5: i == j = by(d1, q6)
                        for i in nat:
                            if (i < n) & (l(i) < r(i)):
                                q7: (i < n) & (l(i) < r(i))
                                d2 = cont(i)
                                r6: (x <= l(i)) & (r(i) <= y) = by(d2, L.conjD2(q7))
                        cj = L.conjI(mono, L.conjI(xy, L.conjI(le, L.conjI(r6, r5))))
                        us = extend_int_sum(F=F, l=l, r=r, n=n, x=x, y=y)
                        up1: psum(lambda i: F(r(i)) - F(l(i)), n) <= F(y) - F(x) = by(us, cj)
                        up: psum(lambda i: stieltjes_value(F, S(i)), n) <= F(y) - F(x) = linarith(pc, up1)
                    ups: all(psum(lambda i: stieltjes_value(F, S(i)), n) <= F(y) - F(x) for n in nat) = up
                    incs: all(psum(lambda i: stieltjes_value(F, S(i)), n) <= psum(lambda i: stieltjes_value(F, S(i)), Suc(n)) for n in nat) = inc
                    lim = L.seq_lim_increasing(incs, ups)
                    s, hs = choose(lim)
                    sl: seq_lim(psum(lambda i: stieltjes_value(F, S(i))), s) = L.conjD1(hs)
                    sle: s <= F(y) - F(x) = L.conjD2(hs)
                    for n in nat:
                        for i in nat:
                            if i < n:
                                il2: i < n
                                qq2: stieltjes_value(F, S(i)) == F(r(i)) - F(l(i)) = ps
                        pc2: psum(lambda i: stieltjes_value(F, S(i)), n) == psum(lambda i: F(r(i)) - F(l(i)), n) = L.psum_cong(qq2)
                        ab2: psum(lambda i: stieltjes_value(F, S(i)), n) <= s = extend_lim_above(psum(lambda i: stieltjes_value(F, S(i))), s, n)
                        bds: psum(lambda i: F(r(i)) - F(l(i)), n) <= s = linarith(pc2, ab2)
                    bdsa: all(psum(lambda i: F(r(i)) - F(l(i)), n) <= s for n in nat) = bds
                    for t in real:
                        if (x < t) & (t <= y):
                            q8: (x < t) & (t <= y)
                            cv9 = cv0(t)
                            ex3: any(t in S(n) for n in nat) = by(auto, cv9, q8)
                            n, hn = choose(ex3)
                            mn = mm(n, t)
                            c9: (l(n) < t) & (t <= r(n)) = by(auto, mn, hn)
                            ex4: any((l(i) < t) & (t <= r(i)) for i in nat) = by(c9, witness=n)
                        cv10: implies((x < t) & (t <= y), any((l(i) < t) & (t <= r(i)) for i in nat)) = auto
                    cva: all(implies((x < t) & (t <= y), any((l(i) < t) & (t <= r(i)) for i in nat)) for t in real) = cv10
                    low: F(y) - F(x) <= s = extend_stieltjes_subadd(h, xy, le, cva, bdsa)
                    seq: s == F(y) - F(x) = linarith(low, sle)
                    uv: stieltjes_value(F, {t for t in real if (x < t) & (t <= y)}) == F(y) - F(x) = extend_stieltjes_value(xy)
                    uv2: stieltjes_value(F, {w for w in real if any(w in S(n) for n in nat)}) == F(y) - F(x) = by(eu, uv)
                    sv9: s == stieltjes_value(F, {w for w in real if any(w in S(n) for n in nat)}) = linarith(seq, uv2)
                    fin: seq_lim(psum(lambda i: stieltjes_value(F, S(i))), stieltjes_value(F, {w for w in real if any(w in S(n) for n in nat)})) = by(sv9, sl)
    d: is_premeasure(half_open_sets, stieltjes_value(F)) == (is_semiring(half_open_sets) & ((stieltjes_value(F, Set[real]()) == 0) & (all(implies(A in half_open_sets, 0 <= stieltjes_value(F, A)) for A in realsets) & all(implies(all(S(n) in half_open_sets for n in nat), implies(all(implies((w in S(i)) & (w in S(j)), i == j) for i in nat for j in nat for w in real), implies({w for w in real if any(w in S(n) for n in nat)} in half_open_sets, seq_lim(psum(lambda n: stieltjes_value(F, S(n))), stieltjes_value(F, {w for w in real if any(w in S(n) for n in nat)}))))) for S in realsetseqs)))) = L.is_premeasure_def
    nnA: all(implies(A in half_open_sets, 0 <= stieltjes_value(F, A)) for A in realsets) = nn
    cj2 = L.conjI(s0, L.conjI(ez, L.conjI(nnA, fin)))
    return by(d, cj2)

@theorem(theory='measure_extension')
def lebesgue_stieltjes_measure(F: Fn[real, real]):
    "The Lebesgue-Stieltjes measure: for an increasing right continuous F there is a measure that gives (x, y] the value F y - F x. Tao, Theorem 1.7.9."
    h = given(stieltjes_function(F))
    show(is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) & all(implies(x <= y, ({t for t in real if (x < t) & (t <= y)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x < t) & (t <= y)}) == F(y) - F(x))) for x in real for y in real))
    pm = stieltjes_premeasure(h)
    px = premeasure_extension(pm)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.conjD1(L.conjD2(px))
    q1: all(implies(B in half_open_sets, (B in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))(B) == stieltjes_value(F, B))) for B in realsets) = L.conjD1(px)
    for x in real:
        for y in real:
            if x <= y:
                xy: x <= y
                hm = extend_half_any(x, y)
                a1 = q1({t for t in real if (x < t) & (t <= y)})
                b1: ({t for t in real if (x < t) & (t <= y)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x < t) & (t <= y)}) == stieltjes_value(F, {t for t in real if (x < t) & (t <= y)})) = by(a1, hm)
                sv: stieltjes_value(F, {t for t in real if (x < t) & (t <= y)}) == F(y) - F(x) = extend_stieltjes_value(xy)
                v: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x < t) & (t <= y)}) == F(y) - F(x) = linarith(L.conjD2(b1), sv)
                r = L.conjI(L.conjD1(b1), v)
            res: implies(x <= y, ({t for t in real if (x < t) & (t <= y)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x < t) & (t <= y)}) == F(y) - F(x))) = auto
    ra: all(implies(x <= y, ({t for t in real if (x < t) & (t <= y)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x < t) & (t <= y)}) == F(y) - F(x))) for x in real for y in real) = res
    return L.conjI(mx, ra)


@theorem(theory='measure_extension')
def is_measure_within(D: Set[Set[a]], m: "'a set ⇒ real", S: Set[a]):
    "The measure of the part inside S is a measure, for any set S: what lies outside S is null."
    h = given(is_measure(D, m))
    show(is_measure(cut_sets(D, S), measure_within(m, S)))
    for A in sets:
        cm: (A in cut_sets(D, S)) == (A & S in D) = L.measure_cut_in
        vm: measure_within(m, S)(A) == m(A & S) = by(L.measure_within_def)
    for x in a:
        i1: (x in Set[a]() & S) == ((x in Set[a]()) & (x in S)) = L.member_inter_iff
        i2: ~(x in Set[a]()) = L.member_empty
        i3: (x in Set[a]() & S) == (x in Set[a]()) = by(auto, i1, i2)
    e0: Set[a]() & S == Set[a]() = L.member_ext(i3)
    me = L.measure_empty(h)
    me1 = L.conjD1(me)
    me2 = L.conjD2(me)
    p1: Set[a]() in cut_sets(D, S) = by(cm, e0, me1)
    p2: measure_within(m, S)(Set[a]()) == 0 = by(vm, e0, me2)
    for A in sets:
        if A in cut_sets(D, S):
            hA: A in cut_sets(D, S)
            hA2: A & S in D = by(cm(A), hA)
            n1: 0 <= m(A & S) = L.measure_nonneg(h, hA2)
            n2: 0 <= measure_within(m, S)(A) = by(vm, n1)
            for B in sets:
                if B in cut_sets(D, S):
                    hB: B in cut_sets(D, S)
                    hB2: B & S in D = by(cm(B), hB)
                    dd: diff(A & S, B & S) in D = L.measure_diff(h, hA2, hB2)
                    for x in a:
                        j1: (x in diff(A, B) & S) == ((x in diff(A, B)) & (x in S)) = L.member_inter_iff
                        j2: (x in diff(A, B)) == ((x in A) & ~(x in B)) = L.member_diff
                        j3: (x in diff(A & S, B & S)) == ((x in A & S) & ~(x in B & S)) = L.member_diff
                        j4: (x in A & S) == ((x in A) & (x in S)) = L.member_inter_iff
                        j5: (x in B & S) == ((x in B) & (x in S)) = L.member_inter_iff
                        j6: (x in diff(A, B) & S) == (x in diff(A & S, B & S)) = by(blast, j1, j2, j3, j4, j5)
                    j7: diff(A, B) & S == diff(A & S, B & S) = L.member_ext(j6)
                    j8: diff(A, B) in cut_sets(D, S) = by(cm, j7, dd)
    p3: all(implies(A in cut_sets(D, S), 0 <= measure_within(m, S)(A)) for A in sets) = auto(n2)
    p4: all(implies(A in cut_sets(D, S), implies(B in cut_sets(D, S), diff(A, B) in cut_sets(D, S))) for A in sets for B in sets) = auto(j8)
    for T in setseqs:
        if all(T(n) in cut_sets(D, S) for n in nat):
            t1: all(T(n) in cut_sets(D, S) for n in nat)
            if all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a):
                t2: all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a)
                if any(all(psum(lambda n: measure_within(m, S)(T(n)), k) <= b for k in nat) for b in real):
                    t3: any(all(psum(lambda n: measure_within(m, S)(T(n)), k) <= b for k in nat) for b in real)
                    b, hb = choose(t3)
                    U = Fn[nat, Set[a]](lambda n: T(n) & S)
                    for n in nat:
                        u1: U(n) in D = by(cm(T(n)), t1(n))
                        u2: measure_within(m, S)(T(n)) == m(U(n)) = by(vm)
                    u3: Fn[nat, real](lambda n: measure_within(m, S)(T(n))) == Fn[nat, real](lambda n: m(U(n))) = L.extension(u2)
                    u4: all(psum(lambda n: m(U(n)), k) <= b for k in nat) = by(u3, hb)
                    for i in nat:
                        for j in nat:
                            for w in a:
                                v1: (w in U(i)) == ((w in T(i)) & (w in S)) = L.member_inter_iff
                                v2: (w in U(j)) == ((w in T(j)) & (w in S)) = L.member_inter_iff
                                v3: implies((w in U(i)) & (w in U(j)), i == j) = by(blast, v1, v2, t2)
                    r = L.measure_count(h, u1, v3, u4)
                    r1 = L.conjD1(r)
                    r2 = L.conjD2(r)
                    for w in a:
                        x1: (w in {w for w in a if any(w in T(n) for n in nat)} & S) == ((w in {w for w in a if any(w in T(n) for n in nat)}) & (w in S)) = L.member_inter_iff
                        x2: (w in {w for w in a if any(w in T(n) for n in nat)}) == any(w in T(n) for n in nat) = L.member_collect
                        x3: (w in {w for w in a if any(w in U(n) for n in nat)}) == any(w in U(n) for n in nat) = L.member_collect
                        for n in nat:
                            x4: (w in U(n)) == ((w in T(n)) & (w in S)) = L.member_inter_iff
                        x5: (w in {w for w in a if any(w in T(n) for n in nat)} & S) == (w in {w for w in a if any(w in U(n) for n in nat)}) = by(blast, x1, x2, x3, x4)
                    x6: {w for w in a if any(w in T(n) for n in nat)} & S == {w for w in a if any(w in U(n) for n in nat)} = L.member_ext(x5)
                    y1: {w for w in a if any(w in T(n) for n in nat)} in cut_sets(D, S) = by(cm, x6, r1)
                    y2: measure_within(m, S)({w for w in a if any(w in T(n) for n in nat)}) == m({w for w in a if any(w in U(n) for n in nat)}) = by(vm, x6)
                    y3: seq_lim(psum(lambda n: measure_within(m, S)(T(n))), measure_within(m, S)({w for w in a if any(w in T(n) for n in nat)})) = by(u3, y2, r2)
                    y4 = L.conjI(y1, y3)
    p5: all(implies(all(T(n) in cut_sets(D, S) for n in nat), implies(all(implies((w in T(i)) & (w in T(j)), i == j) for i in nat for j in nat for w in a), implies(any(all(psum(lambda n: measure_within(m, S)(T(n)), k) <= b for k in nat) for b in real), ({w for w in a if any(w in T(n) for n in nat)} in cut_sets(D, S)) & seq_lim(psum(lambda n: measure_within(m, S)(T(n))), measure_within(m, S)({w for w in a if any(w in T(n) for n in nat)}))))) for T in setseqs) = auto(y4)
    return by(L.is_measure_def, L.conjI(p1, L.conjI(p2, L.conjI(p3, L.conjI(p4, p5)))))

@theorem(theory='measure_extension')
def extend_length_function():
    show(stieltjes_function(Fn[real, real](lambda u: u)))
    mono: all(implies(u <= v, u <= v) for u in real for v in real) = auto
    for x in real:
        for e in real:
            if real(0) < e:
                he: real(0) < e
                for y in real:
                    if x < y:
                        a1: x < y
                        if y < x + e:
                            a2: y < x + e
                            r: y < x + e = a2
                rc: all(implies(x < y, implies(y < x + e, y < x + e)) for y in real) = auto
                both = L.conjI(he, rc)
                ex: any((real(0) < d) & all(implies(x < y, implies(y < x + d, y < x + e)) for y in real) for d in real) = by(both, witness=e)
            im: implies(real(0) < e, any((real(0) < d) & all(implies(x < y, implies(y < x + d, y < x + e)) for y in real) for d in real)) = auto
    all2: all(implies(real(0) < e, any((real(0) < d) & all(implies(x < y, implies(y < x + d, y < x + e)) for y in real) for d in real)) for x in real for e in real) = im
    d: stieltjes_function(Fn[real, real](lambda u: u)) == (all(implies(u <= v, u <= v) for u in real for v in real) & all(implies(real(0) < e, any((real(0) < d) & all(implies(x < y, implies(y < x + d, y < x + e)) for y in real) for d in real)) for x in real for e in real)) = L.stieltjes_function_def
    cj = L.conjI(mono, all2)
    return by(d, cj)


@theorem(theory='measure_extension')
def extend_half_real(x: real, y: real):
    "A half-open interval has its length as real measure."
    le = given(x <= y)
    show(({t for t in real if (x < t) & (t <= y)} in real_measurable_sets) & (real_measure({t for t in real if (x < t) & (t <= y)}) == y - x))
    for t in real:
        m1: (t in {t for t in real if (x < t) & (t <= y)}) == ((x < t) & (t <= y)) = L.member_collect
        m2: (t in real_closed_interval(x, y)) == ((x <= t) & (t <= y)) = L.in_real_closed_interval
        md: (t in diff(real_closed_interval(x, y), insert(x, Set[real]()))) == ((t in real_closed_interval(x, y)) & ~(t in insert(x, Set[real]()))) = L.member_diff
        ms: (t in insert(x, Set[real]())) == ((t == x) | (t in Set[real]())) = L.member_insert
        em: ~(t in Set[real]()) = L.member_empty
        if (x < t) & (t <= y):
            k: (x < t) & (t <= y)
            k1: (x <= t) & (t <= y) = linarith(L.conjD1(k), L.conjD2(k))
            k2: ~(t == x) = linarith(L.conjD1(k))
            k3: ((x <= t) & (t <= y)) & ~(t == x) = L.conjI(k1, k2)
        if ((x <= t) & (t <= y)) & ~(t == x):
            j: ((x <= t) & (t <= y)) & ~(t == x)
            j1: x < t = linarith(L.conjD1(L.conjD1(j)), L.conjD2(j))
            j2: (x < t) & (t <= y) = L.conjI(j1, L.conjD2(L.conjD1(j)))
        ee: (t in {t for t in real if (x < t) & (t <= y)}) == (t in diff(real_closed_interval(x, y), insert(x, Set[real]()))) = by(auto, m1, m2, md, ms, em, k3, j2)
    eq: {t for t in real if (x < t) & (t <= y)} == diff(real_closed_interval(x, y), insert(x, Set[real]())) = L.member_ext(ee)
    hc: has_real_measure(real_closed_interval(x, y), max(y - x, 0)) = L.has_real_measure_real_interval1
    ng: real_negligible(insert(x, Set[real]())) = L.real_negligible_sing
    hd0 = L.has_real_measure_diff_real_negligible(hc, ng)
    mx: max(y - x, 0) == y - x = linarith(le)
    hd1: has_real_measure(diff(real_closed_interval(x, y), insert(x, Set[real]())), y - x) = by(mx, hd0)
    hd: has_real_measure({t for t in real if (x < t) & (t <= y)}, y - x) = by(eq, hd1)
    rm: real_measure({t for t in real if (x < t) & (t <= y)}) == y - x = L.real_measure_unique(hd)
    mb: real_measurable({t for t in real if (x < t) & (t <= y)}) == any(has_real_measure({t for t in real if (x < t) & (t <= y)}, m) for m in real) = L.real_measurable_def
    exm: any(has_real_measure({t for t in real if (x < t) & (t <= y)}, m) for m in real) = by(hd, witness=y - x)
    rb: real_measurable({t for t in real if (x < t) & (t <= y)}) = by(auto, mb, exm)
    mi: ({t for t in real if (x < t) & (t <= y)} in real_measurable_sets) == real_measurable({t for t in real if (x < t) & (t <= y)}) = L.measure_real_in
    ri: {t for t in real if (x < t) & (t <= y)} in real_measurable_sets = by(auto, mi, rb)
    return L.conjI(ri, rm)


@theorem(theory='measure_extension')
def extend_hull(R: Set[Set[a]], p: "'a set ⇒ real", A: Set[a]):
    "Every set of the extension lies in a set of the generated sigma algebra with the same value."
    h, hA = given(is_premeasure(R, p), A in extension_sets(R, p))
    show(any(all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), G in M) for M in setfams) & ((G in extension_sets(R, p)) & (all(implies(w in A, w in G) for w in a) & (outer_value(R, p, G) == outer_value(R, p, A)))) for G in sets))
    px = premeasure_extension(h)
    mx: is_measure(extension_sets(R, p), outer_value(R, p)) = L.conjD1(L.conjD2(px))
    q3: all(implies(all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), C in M) for M in setfams), C in caratheodory_sets(outer_sets(R, p), outer_value(R, p))) for C in sets) = L.conjD2(L.conjD2(px))
    ed: extension_sets(R, p) == outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = L.extension_sets_def
    mi: (A in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p))) == ((A in outer_sets(R, p)) & (A in caratheodory_sets(outer_sets(R, p), outer_value(R, p)))) = L.member_inter_iff
    ho: A in outer_sets(R, p) = by(auto, hA, mi, ed)
    half: 0 < real(1) / 2 = linarith
    for m in nat:
        ip: 0 < power(real(1) / 2, m) = L.real_pow_lt(half)
        ap = extend_outer_approx(h, ho, ip)
    q: all(any(all(V(n) in R for n in nat) & (all(implies(w in A, any(w in V(n) for n in nat)) for w in a) & all(psum(lambda n: p(V(n)), k) <= outer_value(R, p, A) + power(real(1) / 2, m) for k in nat)) for V in setseqs) for m in nat) = ap
    sk: any(all(all(S(m)(n) in R for n in nat) & (all(implies(w in A, any(w in S(m)(n) for n in nat)) for w in a) & all(psum(lambda n: p(S(m)(n)), k) <= outer_value(R, p, A) + power(real(1) / 2, m) for k in nat)) for m in nat) for S in setsqs) = by(L.skolem_thm, q)
    S, hS = choose(sk)

    def U(m: nat):
        return {w for w in a if any(w in S(m)(n) for n in nat)}

    def D(m: nat):
        return diff(U(0), U(m))

    for m in nat:
        a0 = hS(m)
        sr: all(S(m)(n) in R for n in nat) = L.conjD1(a0)
        cv: all(implies(w in A, any(w in S(m)(n) for n in nat)) for w in a) = L.conjD1(L.conjD2(a0))
        bd: all(psum(lambda n: p(S(m)(n)), k) <= outer_value(R, p, A) + power(real(1) / 2, m) for k in nat) = L.conjD2(L.conjD2(a0))
        for w in a:
            mc: (w in U(m)) == any(w in S(m)(n) for n in nat) = L.member_collect
            if w in A:
                wa: w in A
                c1 = cv(w)
                ex: any(w in S(m)(n) for n in nat) = by(c1, wa)
                r: w in U(m) = by(auto, mc, ex)
            au: implies(w in A, w in U(m)) = auto
    for w in a:
        for m in nat:
            md: (w in D(m)) == ((w in U(0)) & ~(w in U(m))) = L.member_diff
        me: (w in {w for w in a if any(w in D(m) for m in nat)}) == any(w in D(m) for m in nat) = L.member_collect
        mg: (w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) == ((w in U(0)) & ~(w in {w for w in a if any(w in D(m) for m in nat)})) = L.member_diff
        if w in A:
            wa: w in A
            k0 = au(0, w)
            u0: w in U(0) = by(k0, wa)
            if w in {w for w in a if any(w in D(m) for m in nat)}:
                we: w in {w for w in a if any(w in D(m) for m in nat)}
                e1: any(w in D(m) for m in nat) = by(auto, me, we)
                m, hm = choose(e1)
                k1 = au(m, w)
                um: w in U(m) = by(k1, wa)
                k2 = md(m)
                bad: False = by(auto, k2, hm, um)
            ne: ~(w in {w for w in a if any(w in D(m) for m in nat)}) = by(auto, bad)
            g1: w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) = by(auto, mg, u0, ne)
        sub: implies(w in A, w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) = auto
    for M in setfams:
        if sigma_algebra(M) & all(implies(B in R, B in M) for B in sets):
            hm: sigma_algebra(M) & all(implies(B in R, B in M) for B in sets)
            sg: sigma_algebra(M) = L.conjD1(hm)
            rm: all(implies(B in R, B in M) for B in sets) = L.conjD2(hm)
            sd = L.sigma_algebra_def(sg)
            un = L.conjD2(L.conjD2(sd))
            for m in nat:
                sr2: all(S(m)(n) in R for n in nat) = L.conjD1(hS(m))
                for n in nat:
                    a1: S(m)(n) in R = sr2
                    a2 = rm(S(m)(n))
                    sm: S(m)(n) in M = by(a2, a1)
                sms: all(S(m)(n) in M for n in nat) = sm
                k1 = un(S(m))
                um: U(m) in M = by(k1, sms)
            for m in nat:
                dm: D(m) in M = L.measure_sigma_diff(sg, um, um)
            dms: all(D(m) in M for m in nat) = dm
            k2 = un(lambda m: D(m))
            em: {w for w in a if any(w in D(m) for m in nat)} in M = by(k2, dms)
            u0m: U(0) in M = um
            gm: diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in M = L.measure_sigma_diff(sg, u0m, em)
        gen0: implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in M) = auto
    gen: all(implies(sigma_algebra(M) & all(implies(B in R, B in M) for B in sets), diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in M) for M in setfams) = gen0
    qg = q3(diff(U(0), {w for w in a if any(w in D(m) for m in nat)}))
    gc: diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in caratheodory_sets(outer_sets(R, p), outer_value(R, p)) = by(qg, gen)
    for w in a:
        mg2: (w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) == ((w in U(0)) & ~(w in {w for w in a if any(w in D(m) for m in nat)})) = L.member_diff
        mu: (w in U(0)) == any(w in S(0)(n) for n in nat) = L.member_collect
        if w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)}):
            wg: w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)})
            u00: w in U(0) = by(auto, mg2, wg)
            ex0: any(w in S(0)(n) for n in nat) = by(auto, mu, u00)
        g0c: implies(w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)}), any(w in S(0)(n) for n in nat)) = auto
    for m in nat:
        a0 = hS(m)
        sr3: all(S(m)(n) in R for n in nat) = L.conjD1(a0)
        bd3: all(psum(lambda n: p(S(m)(n)), k) <= outer_value(R, p, A) + power(real(1) / 2, m) for k in nat) = L.conjD2(L.conjD2(a0))
        for w in a:
            mg3: (w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) == ((w in U(0)) & ~(w in {w for w in a if any(w in D(m) for m in nat)})) = L.member_diff
            me3: (w in {w for w in a if any(w in D(m) for m in nat)}) == any(w in D(k) for k in nat) = L.member_collect
            md3: (w in D(m)) == ((w in U(0)) & ~(w in U(m))) = L.member_diff
            mum: (w in U(m)) == any(w in S(m)(n) for n in nat) = L.member_collect
            if w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)}):
                wg3: w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)})
                u03: w in U(0) = by(auto, mg3, wg3)
                if ~(w in U(m)):
                    nu: ~(w in U(m))
                    dd: w in D(m) = by(auto, md3, u03, nu)
                    ex5: any(w in D(k) for k in nat) = by(dd, witness=m)
                    bad5: False = by(auto, me3, mg3, wg3, ex5)
                um3: w in U(m) = by(auto, bad5)
                ex6: any(w in S(m)(n) for n in nat) = by(auto, mum, um3)
            gmc: implies(w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)}), any(w in S(m)(n) for n in nat)) = auto
        cvm: all(implies(w in diff(U(0), {w for w in a if any(w in D(m) for m in nat)}), any(w in S(m)(n) for n in nat)) for w in a) = gmc
        cl = extend_cover_le(h, sr3, cvm, bd3)
        go: diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in outer_sets(R, p) = L.conjD1(cl)
        gv: outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) <= outer_value(R, p, A) + power(real(1) / 2, m) = L.conjD2(cl)
    gout: diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in outer_sets(R, p) = go(0)
    mig: (diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in outer_sets(R, p) & caratheodory_sets(outer_sets(R, p), outer_value(R, p))) == ((diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in outer_sets(R, p)) & (diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in caratheodory_sets(outer_sets(R, p), outer_value(R, p)))) = L.member_inter_iff
    gx: diff(U(0), {w for w in a if any(w in D(m) for m in nat)}) in extension_sets(R, p) = by(auto, gout, gc, mig, ed)
    mono: outer_value(R, p, A) <= outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) = L.measure_mono(mx, hA, gx, sub)
    if ~(outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) <= outer_value(R, p, A)):
        no: ~(outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) <= outer_value(R, p, A))
        ep: 0 < outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) - outer_value(R, p, A) = linarith(no)
        lt1: real(1) / 2 < 1 = linarith
        ar = L.real_arch_pow_inv(ep, lt1)
        m, hm = choose(ar)
        g1: outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) <= outer_value(R, p, A) + power(real(1) / 2, m) = gv(m)
        bad9: False = linarith(g1, hm)
    le9: outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) <= outer_value(R, p, A) = by(auto, bad9)
    ev: outer_value(R, p, diff(U(0), {w for w in a if any(w in D(m) for m in nat)})) == outer_value(R, p, A) = linarith(le9, mono)
    c1 = L.conjI(gen, L.conjI(gx, L.conjI(sub, ev)))
    return by(c1, witness=diff(U(0), {w for w in a if any(w in D(m) for m in nat)}))

@theorem(theory='measure_extension')
def extend_length_agrees(B: Set[real]):
    "The real measure agrees with the length on the half-open intervals."
    h = given(B in half_open_sets)
    show((B in real_measurable_sets) & (real_measure(B) == stieltjes_value(Fn[real, real](lambda u: u))(B)))
    x1 = extend_half_elim(h)
    x, y1 = choose(x1)
    y, z1 = choose(y1)
    xy: x <= y = L.conjD1(z1)
    eb: B == {t for t in real if (x < t) & (t <= y)} = L.conjD2(z1)
    hr = extend_half_real(xy)
    r1: {t for t in real if (x < t) & (t <= y)} in real_measurable_sets = L.conjD1(hr)
    r2: real_measure({t for t in real if (x < t) & (t <= y)}) == y - x = L.conjD2(hr)
    sv: stieltjes_value(Fn[real, real](lambda u: u))({t for t in real if (x < t) & (t <= y)}) == y - x = extend_stieltjes_value(xy)
    a1: B in real_measurable_sets = by(eb, r1)
    a2: real_measure({t for t in real if (x < t) & (t <= y)}) == stieltjes_value(Fn[real, real](lambda u: u))({t for t in real if (x < t) & (t <= y)}) = linarith(r2, sv)
    a3: real_measure(B) == stieltjes_value(Fn[real, real](lambda u: u))(B) = by(eb, a2)
    return L.conjI(a1, a3)


@theorem(theory='measure_extension')
def lebesgue_stieltjes_length_generated(A: Set[real]):
    "For F x = x the extension and the real measure have the same Borel sets, with the same values."
    gen = given(all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), A in M) for M in realsetfams))
    show(((A in real_measurable_sets) == (A in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u))))) & implies(A in real_measurable_sets, real_measure(A) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(A)))
    pm = stieltjes_premeasure(extend_length_function())
    for B in realsets:
        if B in half_open_sets:
            hB: B in half_open_sets
            ag = extend_length_agrees(hB)
        ag0: implies(B in half_open_sets, (B in real_measurable_sets) & (real_measure(B) == stieltjes_value(Fn[real, real](lambda u: u))(B))) = auto
    ag1: all(implies(B in half_open_sets, (B in real_measurable_sets) & (real_measure(B) == stieltjes_value(Fn[real, real](lambda u: u))(B))) for B in realsets) = ag0

    def Vn(n: nat):
        return {t for t in real if (-of_nat(n) < t) & (t <= of_nat(n))}

    for n in nat:
        vm = extend_half_any(-of_nat(n), of_nat(n))
    vr: all(Vn(n) in half_open_sets for n in nat) = vm
    for w in real:
        a9: any(abs(w) + 1 <= of_nat(n) for n in nat) = L.real_arch_simple
        n, hn = choose(a9)
        mc: (w in Vn(n)) == ((-of_nat(n) < w) & (w <= of_nat(n))) = L.member_collect
        in1: (-of_nat(n) < w) & (w <= of_nat(n)) = linarith(hn)
        wv: w in Vn(n) = by(auto, mc, in1)
        ex: any(w in Vn(k) for k in nat) = by(wv, witness=n)
    cov: all(any(w in Vn(n) for n in nat) for w in real) = ex
    both = L.conjI(vr, cov)
    sf: any(all(V(n) in half_open_sets for n in nat) & all(any(w in V(n) for n in nat) for w in real) for V in realsetseqs) = by(both, witness=Vn)
    im: is_measure(real_measurable_sets, real_measure) = L.is_measure_real_measure
    u = premeasure_extension_unique(pm, im, ag1, sf, gen)
    return u

@theorem(theory='measure_extension')
def lebesgue_stieltjes_length(A: Set[real]):
    "For F x = x every set of the extension has that real measure. The other direction, that every set of finite real measure is one of the extension, needs a cover of null sets by intervals, which the imported gauge integral does not give. Tao, Theorem 1.7.9."
    hA = given(A in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u))))
    show((A in real_measurable_sets) & (real_measure(A) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(A)))
    pm = stieltjes_premeasure(extend_length_function())
    px = premeasure_extension(pm)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u))), outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))) = L.conjD1(L.conjD2(px))
    hu = extend_hull(pm, hA)
    G, hG = choose(hu)
    ggen: all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), G in M) for M in realsetfams) = L.conjD1(hG)
    gx: G in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u))) = L.conjD1(L.conjD2(hG))
    ag: all(implies(w in A, w in G) for w in real) = L.conjD1(L.conjD2(L.conjD2(hG)))
    gv: outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(G) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(A) = L.conjD2(L.conjD2(L.conjD2(hG)))
    nx: diff(G, A) in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u))) = L.measure_diff(mx, gx, hA)
    for w in real:
        md: (w in diff(G, A)) == ((w in G) & ~(w in A)) = L.member_diff
        if w in A:
            wa: w in A
            k0 = ag(w)
            wg: w in G = by(k0, wa)
        d1: ~((w in A) & (w in diff(G, A))) = by(auto, md)
        d2: (w in G) == ((w in A) | (w in diff(G, A))) = by(auto, md, wg)
    ad = L.measure_two(mx, hA, nx, d1, d2)
    sum0: outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(G) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(A) + outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(diff(G, A)) = L.conjD2(ad)
    nz: outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(diff(G, A)) == 0 = linarith(sum0, gv)
    hv = extend_hull(pm, nx)
    K, hK = choose(hv)
    kgen: all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), K in M) for M in realsetfams) = L.conjD1(hK)
    kx: K in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u))) = L.conjD1(L.conjD2(hK))
    nk: all(implies(w in diff(G, A), w in K) for w in real) = L.conjD1(L.conjD2(L.conjD2(hK)))
    kv: outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(K) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(diff(G, A)) = L.conjD2(L.conjD2(L.conjD2(hK)))
    ug = lebesgue_stieltjes_length_generated(ggen)
    uk = lebesgue_stieltjes_length_generated(kgen)
    eg: (G in real_measurable_sets) == (G in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))) = L.conjD1(ug)
    gr: G in real_measurable_sets = by(auto, eg, gx)
    gi = L.conjD2(ug)
    gm: real_measure(G) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(G) = by(gi, gr)
    ek: (K in real_measurable_sets) == (K in extension_sets(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))) = L.conjD1(uk)
    kr: K in real_measurable_sets = by(auto, ek, kx)
    ki = L.conjD2(uk)
    km: real_measure(K) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(K) = by(ki, kr)
    mk: (K in real_measurable_sets) == real_measurable(K) = L.measure_real_in
    mg: (G in real_measurable_sets) == real_measurable(G) = L.measure_real_in
    krm: real_measurable(K) = by(auto, mk, kr)
    grm: real_measurable(G) = by(auto, mg, gr)
    khm = L.measure_real_value(krm)
    ghm: has_real_measure(G, real_measure(G)) = L.measure_real_value(grm)
    k0z: real_measure(K) == 0 = linarith(km, kv, nz)
    khz: has_real_measure(K, 0) = by(k0z, khm)
    nq: has_real_measure(K, 0) == real_negligible(K) = L.real_negligible_measure_0
    kneg: real_negligible(K) = by(auto, nq, khz)
    ks: diff(G, A) <= K = L.subsetI(nk)
    rs = L.real_negligible_subset(kneg, ks)
    nneg: real_negligible(diff(G, A)) = rs
    hdd = L.has_real_measure_diff_real_negligible(ghm, nneg)
    for w in real:
        md2: (w in diff(G, A)) == ((w in G) & ~(w in A)) = L.member_diff
        md3: (w in diff(G, diff(G, A))) == ((w in G) & ~(w in diff(G, A))) = L.member_diff
        if w in A:
            wa2: w in A
            k4 = ag(w)
            wg2: w in G = by(k4, wa2)
        ee: (w in diff(G, diff(G, A))) == (w in A) = by(auto, md2, md3, wg2)
    eqa: diff(G, diff(G, A)) == A = L.member_ext(ee)
    ahm: has_real_measure(A, real_measure(G)) = by(eqa, hdd)
    am: real_measure(A) == real_measure(G) = L.real_measure_unique(ahm)
    mb: real_measurable(A) == any(has_real_measure(A, m) for m in real) = L.real_measurable_def
    exm: any(has_real_measure(A, m) for m in real) = by(ahm, witness=real_measure(G))
    arm: real_measurable(A) = by(auto, mb, exm)
    ma: (A in real_measurable_sets) == real_measurable(A) = L.measure_real_in
    ain: A in real_measurable_sets = by(auto, ma, arm)
    val: real_measure(A) == outer_value(half_open_sets, stieltjes_value(Fn[real, real](lambda u: u)))(A) = linarith(am, gm, gv)
    return L.conjI(ain, val)

@theorem(theory='measure_extension')
def extend_point_cover(t: real, x: real, n: nat):
    show(implies((x - 1 < t) & (t <= x - power(real(1) / 2, n)), any((x - power(real(1) / 2, k) < t) & (t <= x - power(real(1) / 2, k + 1)) for k in nat)))
    match n:
        case 0:
            if (x - 1 < t) & (t <= x - power(real(1) / 2, 0)):
                h: (x - 1 < t) & (t <= x - power(real(1) / 2, 0))
                p0: power(real(1) / 2, 0) == 1 = ring
                bad: False = linarith(L.conjD1(h), L.conjD2(h), p0)
                r: any((x - power(real(1) / 2, k) < t) & (t <= x - power(real(1) / 2, k + 1)) for k in nat) = by(auto, bad)
        case Suc(j):
            ih = extend_point_cover(t=t, x=x, n=j)
            sk: Suc(j) == j + 1 = linarith
            if (x - 1 < t) & (t <= x - power(real(1) / 2, Suc(j))):
                h: (x - 1 < t) & (t <= x - power(real(1) / 2, Suc(j)))
                if t <= x - power(real(1) / 2, j):
                    le: t <= x - power(real(1) / 2, j)
                    both = L.conjI(L.conjD1(h), le)
                    r1: any((x - power(real(1) / 2, k) < t) & (t <= x - power(real(1) / 2, k + 1)) for k in nat) = by(ih, both)
                else:
                    nle: ~(t <= x - power(real(1) / 2, j))
                    lt: x - power(real(1) / 2, j) < t = linarith(nle)
                    pe: power(real(1) / 2, Suc(j)) == power(real(1) / 2, j + 1) == power(real(1) / 2, j + 1) = by(sk, L.eq_refl)
                    up: t <= x - power(real(1) / 2, j + 1) = linarith(L.conjD2(h), pe)
                    q = L.conjI(lt, up)
                    r2: any((x - power(real(1) / 2, k) < t) & (t <= x - power(real(1) / 2, k + 1)) for k in nat) = by(q, witness=j)


@theorem(theory='measure_extension')
def extend_tele(v: Fn[nat, real], n: nat):
    show(psum(lambda k: v(k + 1) - v(k), n) == v(n) - v(0))
    match n:
        case 0:
            z: psum(lambda k: v(k + 1) - v(k), 0) == 0 = L.psum_def_1
            r: psum(lambda k: v(k + 1) - v(k), 0) == v(0) - v(0) = linarith(z)
        case Suc(j):
            ih = extend_tele(v=v, n=j)
            sk: Suc(j) == j + 1 = linarith
            s: psum(lambda k: v(k + 1) - v(k), Suc(j)) == psum(lambda k: v(k + 1) - v(k), j) + (v(j + 1) - v(j)) = L.psum_def_2
            e: v(Suc(j)) == v(j + 1) == v(j + 1) = by(sk, L.eq_refl)
            s2: psum(lambda k: v(k + 1) - v(k), j + 1) == psum(lambda k: v(k + 1) - v(k), Suc(j)) == psum(lambda k: v(k + 1) - v(k), Suc(j)) = by(sk, L.eq_refl)
            r: psum(lambda k: v(k + 1) - v(k), j + 1) == v(j + 1) - v(0) = linarith(ih, s, s2)


@theorem(theory='measure_extension')
def extend_stieltjes_point(F: Fn[real, real], x: real):
    "A point has the jump of F there: F x minus the limit of F from the left. Tao, Theorem 1.7.9."
    h = given(stieltjes_function(F))
    show((insert(x, Set[real]()) in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) == F(x) - sup({v for v in real if any((t < x) & (v == F(t)) for t in real)})))
    mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(extend_stieltjes_parts(h))
    pm = stieltjes_premeasure(h)
    om = is_outer_measure_outer_value(pm)
    lm = lebesgue_stieltjes_measure(h)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.conjD1(lm)
    hv: all(implies(c <= d, ({t for t in real if (c < t) & (t <= d)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (c < t) & (t <= d)}) == F(d) - F(c))) for c in real for d in real) = L.conjD2(lm)
    ed: extension_sets(half_open_sets, stieltjes_value(F)) == outer_sets(half_open_sets, stieltjes_value(F)) & caratheodory_sets(outer_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.extension_sets_def
    half: 0 < real(1) / 2 = linarith
    for n in nat:
        pp: 0 < power(real(1) / 2, n) = L.real_pow_lt(half)
        p1: power(real(1) / 2, n + 1) == power(real(1) / 2, n) * power(real(1) / 2, 1) = L.real_pow_add
        p2: power(real(1) / 2, 1) == real(1) / 2 = L.real_pow_1
        p3: power(real(1) / 2, n + 1) == power(real(1) / 2, n) * (real(1) / 2) = by(p2, p1)
    p0: power(real(1) / 2, 0) == 1 = ring

    def S(n: nat):
        return {t for t in real if (x - power(real(1) / 2, n) < t) & (t <= x - power(real(1) / 2, n + 1))}

    def B(n: nat):
        return {t for t in real if (x - 1 < t) & (t <= x - power(real(1) / 2, n))}

    for n in nat:
        sh = extend_half_any(x - power(real(1) / 2, n), x - power(real(1) / 2, n + 1))
        bh = extend_half_any(x - 1, x - power(real(1) / 2, n))
    sr: all(S(n) in half_open_sets for n in nat) = sh
    br: all(B(n) in half_open_sets for n in nat) = bh
    for n in nat:
        sb: S(n) in half_open_sets = sr
        bb: B(n) in half_open_sets = br
        cs = extend_outer_cuts(pm, bb)
    bc: all(B(n) in caratheodory_sets(outer_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) for n in nat) = cs
    for w in real:
        cU: (w in {w for w in real if any(w in B(n) for n in nat)}) == any(w in B(n) for n in nat) = L.member_collect
    bcu: {w for w in real if any(w in B(n) for n in nat)} in caratheodory_sets(outer_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = extend_car_countable(om, bc, cU)
    for t in real:
        cB: (t in {w for w in real if any(w in B(n) for n in nat)}) == any(t in B(n) for n in nat) = L.member_collect
        cQ: (t in {w for w in real if (x - 1 < w) & (w < x)}) == ((x - 1 < t) & (t < x)) = L.member_collect
        for n in nat:
            mb: (t in B(n)) == ((x - 1 < t) & (t <= x - power(real(1) / 2, n))) = L.member_collect
        if any(t in B(n) for n in nat):
            e1: any(t in B(n) for n in nat)
            n, hn = choose(e1)
            mm = mb(n)
            k1: (x - 1 < t) & (t <= x - power(real(1) / 2, n)) = by(auto, mm, hn)
            k2: 0 < power(real(1) / 2, n) = pp
            k3: (x - 1 < t) & (t < x) = linarith(L.conjD1(k1), L.conjD2(k1), k2)
        if (x - 1 < t) & (t < x):
            e2: (x - 1 < t) & (t < x)
            dp: 0 < x - t = linarith(L.conjD2(e2))
            hl1: real(1) / 2 < 1 = linarith
            ar = L.real_arch_pow_inv(dp, hl1)
            m, hm = choose(ar)
            k4: (x - 1 < t) & (t <= x - power(real(1) / 2, m)) = linarith(L.conjD1(e2), hm)
            mm2 = mb(m)
            k5: t in B(m) = by(auto, mm2, k4)
            e3: any(t in B(n) for n in nat) = by(k5, witness=m)
        ee: (t in {w for w in real if any(w in B(n) for n in nat)}) == (t in {w for w in real if (x - 1 < w) & (w < x)}) = by(auto, cB, cQ, k3, e3)
    eu: {w for w in real if any(w in B(n) for n in nat)} == {w for w in real if (x - 1 < w) & (w < x)} = L.member_ext(ee)
    qc: {w for w in real if (x - 1 < w) & (w < x)} in caratheodory_sets(outer_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = by(eu, bcu)
    for v in real:
        mv: (v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}) == any((t < x) & (v == F(t)) for t in real) = L.member_collect
        if v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}:
            vin: v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}
            e4: any((t < x) & (v == F(t)) for t in real) = by(auto, mv, vin)
            t, ht = choose(e4)
            tx: t <= x = linarith(L.conjD1(ht))
            m3 = mono(t, x)
            ft: F(t) <= F(x) = by(m3, tx)
            res: v <= F(x) = linarith(L.conjD2(ht), ft)
        bl: implies(v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}, v <= F(x)) = auto
    for t in real:
        mv2: (F(t) in {v for v in real if any((s < x) & (v == F(s)) for s in real)}) == any((s < x) & (F(t) == F(s)) for s in real) = L.member_collect
        if t < x:
            tl: t < x
            rf: F(t) == F(t) = auto
            c1 = L.conjI(tl, rf)
            e5: any((s < x) & (F(t) == F(s)) for s in real) = by(c1, witness=t)
            im1: F(t) in {v for v in real if any((s < x) & (v == F(s)) for s in real)} = by(auto, mv2, e5)
        mm3: implies(t < x, F(t) in {v for v in real if any((s < x) & (v == F(s)) for s in real)}) = auto
    x1: x - 1 < x = linarith
    in1 = mm3(x - 1)
    ex1: F(x - 1) in {v for v in real if any((t < x) & (v == F(t)) for t in real)} = by(in1, x1)
    if {v for v in real if any((t < x) & (v == F(t)) for t in real)} == Set[real]():
        es: {v for v in real if any((t < x) & (v == F(t)) for t in real)} == Set[real]()
        x5: F(x - 1) in Set[real]() = by(es, ex1)
        em: ~(F(x - 1) in Set[real]()) = L.member_empty
        bad2: False = by(auto, x5, em)
    ne2: ~({v for v in real if any((t < x) & (v == F(t)) for t in real)} == Set[real]()) = by(auto, bad2)
    for n in nat:
        p7: 0 < power(real(1) / 2, n) = pp
        lt: x - power(real(1) / 2, n) < x = linarith(p7)
        k6 = mm3(x - power(real(1) / 2, n))
        fin: F(x - power(real(1) / 2, n)) in {v for v in real if any((t < x) & (v == F(t)) for t in real)} = by(k6, lt)
        rr: F(x - power(real(1) / 2, n)) <= F(x - power(real(1) / 2, n)) = auto
        up: F(x - power(real(1) / 2, n)) <= sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) = L.real_le_sup(fin, rr, bl)
    for n in nat:
        p8: 0 < power(real(1) / 2, n) = pp
        p9: power(real(1) / 2, n + 1) == power(real(1) / 2, n) * (real(1) / 2) = p3
        le1: x - power(real(1) / 2, n) <= x - power(real(1) / 2, n + 1) = linarith(p9, p8)
        sv: stieltjes_value(F, S(n)) == F(x - power(real(1) / 2, n + 1)) - F(x - power(real(1) / 2, n)) = extend_stieltjes_value(le1)
    for n in nat:
        for i in nat:
            if i < n:
                il: i < n
                q: stieltjes_value(F, S(i)) == F(x - power(real(1) / 2, i + 1)) - F(x - power(real(1) / 2, i)) = sv
        pc: psum(lambda i: stieltjes_value(F, S(i)), n) == psum(lambda i: F(x - power(real(1) / 2, i + 1)) - F(x - power(real(1) / 2, i)), n) = L.psum_cong(q)
        tl: psum(lambda i: F(x - power(real(1) / 2, i + 1)) - F(x - power(real(1) / 2, i)), n) == F(x - power(real(1) / 2, n)) - F(x - power(real(1) / 2, 0)) = extend_tele(v=lambda i: F(x - power(real(1) / 2, i)), n=n)
        f0: F(x - power(real(1) / 2, 0)) == F(x - 1) == F(x - 1) = by(p0, L.eq_refl)
        u1: F(x - power(real(1) / 2, n)) <= sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) = up
        bd: psum(lambda i: stieltjes_value(F, S(i)), n) <= sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) - F(x - 1) = linarith(pc, tl, f0, u1)
    bds: all(psum(lambda i: stieltjes_value(F, S(i)), n) <= sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) - F(x - 1) for n in nat) = bd
    for t in real:
        cQ2: (t in {w for w in real if (x - 1 < w) & (w < x)}) == ((x - 1 < t) & (t < x)) = L.member_collect
        for n in nat:
            ms: (t in S(n)) == ((x - power(real(1) / 2, n) < t) & (t <= x - power(real(1) / 2, n + 1))) = L.member_collect
        if t in {w for w in real if (x - 1 < w) & (w < x)}:
            tq: t in {w for w in real if (x - 1 < w) & (w < x)}
            e6: (x - 1 < t) & (t < x) = by(auto, cQ2, tq)
            dp2: 0 < x - t = linarith(L.conjD2(e6))
            hl2: real(1) / 2 < 1 = linarith
            ar2 = L.real_arch_pow_inv(dp2, hl2)
            m, hm = choose(ar2)
            k7: (x - 1 < t) & (t <= x - power(real(1) / 2, m)) = linarith(L.conjD1(e6), hm)
            pc1 = extend_point_cover(t=t, x=x, n=m)
            k8: any((x - power(real(1) / 2, k) < t) & (t <= x - power(real(1) / 2, k + 1)) for k in nat) = by(pc1, k7)
            k, hk = choose(k8)
            mk = ms(k)
            k9: t in S(k) = by(auto, mk, hk)
            k10: any(t in S(n) for n in nat) = by(k9, witness=k)
        cv0: implies(t in {w for w in real if (x - 1 < w) & (w < x)}, any(t in S(n) for n in nat)) = auto
    cv: all(implies(t in {w for w in real if (x - 1 < w) & (w < x)}, any(t in S(n) for n in nat)) for t in real) = cv0
    cl = extend_cover_le(pm, sr, cv, bds)
    qo: {w for w in real if (x - 1 < w) & (w < x)} in outer_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(cl)
    qv: outer_value(half_open_sets, stieltjes_value(F))({w for w in real if (x - 1 < w) & (w < x)}) <= sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) - F(x - 1) = L.conjD2(cl)
    miq: ({w for w in real if (x - 1 < w) & (w < x)} in outer_sets(half_open_sets, stieltjes_value(F)) & caratheodory_sets(outer_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F)))) == (({w for w in real if (x - 1 < w) & (w < x)} in outer_sets(half_open_sets, stieltjes_value(F))) & ({w for w in real if (x - 1 < w) & (w < x)} in caratheodory_sets(outer_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))))) = L.member_inter_iff
    qx: {w for w in real if (x - 1 < w) & (w < x)} in extension_sets(half_open_sets, stieltjes_value(F)) = by(auto, qo, qc, miq, ed)
    xx1: x - 1 <= x = linarith
    w0 = hv(x - 1, x)
    w1: ({t for t in real if (x - 1 < t) & (t <= x)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x - 1 < t) & (t <= x)}) == F(x) - F(x - 1)) = by(w0, xx1)
    wx: {t for t in real if (x - 1 < t) & (t <= x)} in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(w1)
    wv: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x - 1 < t) & (t <= x)}) == F(x) - F(x - 1) = L.conjD2(w1)
    for t in real:
        mW: (t in {t for t in real if (x - 1 < t) & (t <= x)}) == ((x - 1 < t) & (t <= x)) = L.member_collect
        mQ: (t in {w for w in real if (x - 1 < w) & (w < x)}) == ((x - 1 < t) & (t < x)) = L.member_collect
        mI: (t in insert(x, Set[real]())) == ((t == x) | (t in Set[real]())) = L.member_insert
        em: ~(t in Set[real]()) = L.member_empty
        md: (t in diff({t for t in real if (x - 1 < t) & (t <= x)}, {w for w in real if (x - 1 < w) & (w < x)})) == ((t in {t for t in real if (x - 1 < t) & (t <= x)}) & ~(t in {w for w in real if (x - 1 < w) & (w < x)})) = L.member_diff
        if (x - 1 < t) & (t <= x):
            a1: (x - 1 < t) & (t <= x)
            if ~(t < x):
                nt: ~(t < x)
                te: t == x = linarith(nt, L.conjD2(a1))
            t9: (t < x) | (t == x) = by(auto, te)
        if t == x:
            tq2: t == x
            a2: (x - 1 < t) & ((t <= x) & ~(t < x)) = linarith(tq2)
        ee1: (t in insert(x, Set[real]())) == (t in diff({t for t in real if (x - 1 < t) & (t <= x)}, {w for w in real if (x - 1 < w) & (w < x)})) = by(auto, mW, mQ, mI, em, md, t9, a2)
        d1: ~((t in {w for w in real if (x - 1 < w) & (w < x)}) & (t in insert(x, Set[real]()))) = by(auto, mQ, mI, em)
        d2: (t in {t for t in real if (x - 1 < t) & (t <= x)}) == ((t in {w for w in real if (x - 1 < w) & (w < x)}) | (t in insert(x, Set[real]()))) = by(auto, mW, mQ, mI, em, t9, a2)
        sub1: implies(t in insert(x, Set[real]()), t <= x) = by(auto, mI, em)
    ie: insert(x, Set[real]()) == diff({t for t in real if (x - 1 < t) & (t <= x)}, {w for w in real if (x - 1 < w) & (w < x)}) = L.member_ext(ee1)
    pin: diff({t for t in real if (x - 1 < t) & (t <= x)}, {w for w in real if (x - 1 < w) & (w < x)}) in extension_sets(half_open_sets, stieltjes_value(F)) = L.measure_diff(mx, wx, qx)
    px: insert(x, Set[real]()) in extension_sets(half_open_sets, stieltjes_value(F)) = by(ie, pin)
    tw = L.measure_two(mx, qx, px, d1, d2)
    tv: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (x - 1 < t) & (t <= x)}) == outer_value(half_open_sets, stieltjes_value(F))({w for w in real if (x - 1 < w) & (w < x)}) + outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) = L.conjD2(tw)
    low: F(x) - sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) <= outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) = linarith(tv, wv, qv)
    for y in real:
        if y < x:
            yl: y < x
            yle: y <= x = linarith(yl)
            y0 = hv(y, x)
            y1: ({t for t in real if (y < t) & (t <= x)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (y < t) & (t <= x)}) == F(x) - F(y)) = by(y0, yle)
            for s in real:
                mI3: (s in insert(x, Set[real]())) == ((s == x) | (s in Set[real]())) = L.member_insert
                em3: ~(s in Set[real]()) = L.member_empty
                mY: (s in {t for t in real if (y < t) & (t <= x)}) == ((y < s) & (s <= x)) = L.member_collect
                if s in insert(x, Set[real]()):
                    si: s in insert(x, Set[real]())
                    se: s == x = by(auto, mI3, em3, si)
                    sy: (y < s) & (s <= x) = linarith(se, yl)
                    sm: s in {t for t in real if (y < t) & (t <= x)} = by(auto, mY, sy)
                sub2: implies(s in insert(x, Set[real]()), s in {t for t in real if (y < t) & (t <= x)}) = auto
            subs: all(implies(s in insert(x, Set[real]()), s in {t for t in real if (y < t) & (t <= x)}) for s in real) = sub2
            mo = L.measure_mono(mx, px, L.conjD1(y1), subs)
            r9: F(y) <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) = linarith(mo, L.conjD2(y1))
        ub9: implies(y < x, F(y) <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]()))) = auto
    for v in real:
        mv5: (v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}) == any((t < x) & (v == F(t)) for t in real) = L.member_collect
        if v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}:
            vin5: v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}
            e7: any((t < x) & (v == F(t)) for t in real) = by(auto, mv5, vin5)
            t, ht = choose(e7)
            u9 = ub9(t)
            ft9: F(t) <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) = by(u9, L.conjD1(ht))
            res9: v <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) = linarith(L.conjD2(ht), ft9)
        bl9: implies(v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}, v <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]()))) = auto
    ub10: all(implies(v in {v for v in real if any((t < x) & (v == F(t)) for t in real)}, v <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]()))) for v in real) = bl9
    lsl: sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) <= F(x) - outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) = L.real_sup_le(ne2, ub10)
    val: outer_value(half_open_sets, stieltjes_value(F))(insert(x, Set[real]())) == F(x) - sup({v for v in real if any((t < x) & (v == F(t)) for t in real)}) = linarith(low, lsl)
    return L.conjI(px, val)

@theorem(theory='measure_extension')
def lebesgue_stieltjes_closed_interval(F: Fn[real, real], a: real, b: real):
    "The closed interval [a, b] has measure F b minus the left limit of F at a. Tao, Theorem 1.7.9."
    h = given(stieltjes_function(F))
    hab = given(a <= b)
    show(({t for t in real if (a <= t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t <= b)}) == F(b) - sup({v for v in real if any((t < a) & (v == F(t)) for t in real)})))

    lm = lebesgue_stieltjes_measure(h)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.conjD1(lm)
    hv: all(implies(c <= d, ({t for t in real if (c < t) & (t <= d)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (c < t) & (t <= d)}) == F(d) - F(c))) for c in real for d in real) = L.conjD2(lm)
    w0 = hv(a, b)
    w1: ({t for t in real if (a < t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a)) = by(w0, hab)
    wx: {t for t in real if (a < t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(w1)
    pa = extend_stieltjes_point(h, x=a)
    px: insert(a, Set[real]()) in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(pa)
    pv: outer_value(half_open_sets, stieltjes_value(F))(insert(a, Set[real]())) == F(a) - sup({v for v in real if any((t < a) & (v == F(t)) for t in real)}) = L.conjD2(pa)
    for t in real:
        mC: (t in {t for t in real if (a <= t) & (t <= b)}) == ((a <= t) & (t <= b)) = L.member_collect
        mW: (t in {t for t in real if (a < t) & (t <= b)}) == ((a < t) & (t <= b)) = L.member_collect
        mI: (t in insert(a, Set[real]())) == ((t == a) | (t in Set[real]())) = L.member_insert
        em: ~(t in Set[real]()) = L.member_empty
        if t == a:
            ta: t == a
            k1: (a <= t) & ((t <= b) & ~(a < t)) = linarith(ta, hab)
        if (a <= t) & (t <= b):
            c1: (a <= t) & (t <= b)
            if ~(a < t):
                na: ~(a < t)
                te: t == a = linarith(na, L.conjD1(c1))
            k2: (t == a) | (a < t) = by(auto, te)
        if (a < t) & (t <= b):
            c2: (a < t) & (t <= b)
            k3: (a <= t) & (t <= b) = linarith(L.conjD1(c2), L.conjD2(c2))
        d1: ~((t in insert(a, Set[real]())) & (t in {t for t in real if (a < t) & (t <= b)})) = by(auto, mI, em, mW, k1)
        d2: (t in {t for t in real if (a <= t) & (t <= b)}) == ((t in insert(a, Set[real]())) | (t in {t for t in real if (a < t) & (t <= b)})) = by(auto, mC, mW, mI, em, k1, k2, k3)
    tw = L.measure_two(mx, px, wx, d1, d2)
    cx: {t for t in real if (a <= t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(tw)
    cv: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t <= b)}) == outer_value(half_open_sets, stieltjes_value(F))(insert(a, Set[real]())) + outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t <= b)}) = L.conjD2(tw)
    val: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t <= b)}) == F(b) - sup({v for v in real if any((t < a) & (v == F(t)) for t in real)}) = linarith(cv, pv, L.conjD2(w1))
    return L.conjI(cx, val)


@theorem(theory='measure_extension')
def lebesgue_stieltjes_open_interval(F: Fn[real, real], a: real, b: real):
    "The open interval (a, b) has measure the left limit of F at b minus F a. Tao, Theorem 1.7.9."
    h = given(stieltjes_function(F))
    hab = given(a < b)
    show(({t for t in real if (a < t) & (t < b)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t < b)}) == sup({v for v in real if any((t < b) & (v == F(t)) for t in real)}) - F(a)))

    lm = lebesgue_stieltjes_measure(h)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.conjD1(lm)
    hv: all(implies(c <= d, ({t for t in real if (c < t) & (t <= d)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (c < t) & (t <= d)}) == F(d) - F(c))) for c in real for d in real) = L.conjD2(lm)
    le: a <= b = linarith(hab)
    w0 = hv(a, b)
    w1: ({t for t in real if (a < t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a)) = by(w0, le)
    wx: {t for t in real if (a < t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(w1)
    pb = extend_stieltjes_point(h, x=b)
    px: insert(b, Set[real]()) in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(pb)
    pv: outer_value(half_open_sets, stieltjes_value(F))(insert(b, Set[real]())) == F(b) - sup({v for v in real if any((t < b) & (v == F(t)) for t in real)}) = L.conjD2(pb)
    ox0: diff({t for t in real if (a < t) & (t <= b)}, insert(b, Set[real]())) in extension_sets(half_open_sets, stieltjes_value(F)) = L.measure_diff(mx, wx, px)
    for t in real:
        mO: (t in {t for t in real if (a < t) & (t < b)}) == ((a < t) & (t < b)) = L.member_collect
        mW: (t in {t for t in real if (a < t) & (t <= b)}) == ((a < t) & (t <= b)) = L.member_collect
        mI: (t in insert(b, Set[real]())) == ((t == b) | (t in Set[real]())) = L.member_insert
        em: ~(t in Set[real]()) = L.member_empty
        md: (t in diff({t for t in real if (a < t) & (t <= b)}, insert(b, Set[real]()))) == ((t in {t for t in real if (a < t) & (t <= b)}) & ~(t in insert(b, Set[real]()))) = L.member_diff
        if t == b:
            tb: t == b
            k1: (a < t) & ((t <= b) & ~(t < b)) = linarith(tb, hab)
        if (a < t) & (t <= b):
            c2: (a < t) & (t <= b)
            if ~(t < b):
                nb: ~(t < b)
                te: t == b = linarith(nb, L.conjD2(c2))
            k2: (t == b) | (t < b) = by(auto, te)
        if (a < t) & (t < b):
            c3: (a < t) & (t < b)
            k3: (a < t) & ((t <= b) & ~(t == b)) = linarith(L.conjD1(c3), L.conjD2(c3))
        ee: (t in diff({t for t in real if (a < t) & (t <= b)}, insert(b, Set[real]()))) == (t in {t for t in real if (a < t) & (t < b)}) = by(auto, mO, mW, mI, em, md, k1, k2, k3)
        d1: ~((t in {t for t in real if (a < t) & (t < b)}) & (t in insert(b, Set[real]()))) = by(auto, mO, mI, em, k1)
        d2: (t in {t for t in real if (a < t) & (t <= b)}) == ((t in {t for t in real if (a < t) & (t < b)}) | (t in insert(b, Set[real]()))) = by(auto, mO, mW, mI, em, k1, k2, k3)
    eo: diff({t for t in real if (a < t) & (t <= b)}, insert(b, Set[real]())) == {t for t in real if (a < t) & (t < b)} = L.member_ext(ee)
    ox: {t for t in real if (a < t) & (t < b)} in extension_sets(half_open_sets, stieltjes_value(F)) = by(eo, ox0)
    tw = L.measure_two(mx, ox, px, d1, d2)
    cv: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t <= b)}) == outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t < b)}) + outer_value(half_open_sets, stieltjes_value(F))(insert(b, Set[real]())) = L.conjD2(tw)
    val: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a < t) & (t < b)}) == sup({v for v in real if any((t < b) & (v == F(t)) for t in real)}) - F(a) = linarith(cv, pv, L.conjD2(w1))
    return L.conjI(ox, val)


@theorem(theory='measure_extension')
def lebesgue_stieltjes_closed_open_interval(F: Fn[real, real], a: real, b: real):
    "The interval [a, b) has measure the left limit of F at b minus the left limit at a. Tao, Theorem 1.7.9."
    h = given(stieltjes_function(F))
    hab = given(a <= b)
    show(({t for t in real if (a <= t) & (t < b)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t < b)}) == sup({v for v in real if any((t < b) & (v == F(t)) for t in real)}) - sup({v for v in real if any((t < a) & (v == F(t)) for t in real)})))

    lm = lebesgue_stieltjes_measure(h)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.conjD1(lm)
    ci = lebesgue_stieltjes_closed_interval(h, hab)
    wx: {t for t in real if (a <= t) & (t <= b)} in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(ci)
    pb = extend_stieltjes_point(h, x=b)
    px: insert(b, Set[real]()) in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(pb)
    pv: outer_value(half_open_sets, stieltjes_value(F))(insert(b, Set[real]())) == F(b) - sup({v for v in real if any((t < b) & (v == F(t)) for t in real)}) = L.conjD2(pb)
    ox0: diff({t for t in real if (a <= t) & (t <= b)}, insert(b, Set[real]())) in extension_sets(half_open_sets, stieltjes_value(F)) = L.measure_diff(mx, wx, px)
    for t in real:
        mO: (t in {t for t in real if (a <= t) & (t < b)}) == ((a <= t) & (t < b)) = L.member_collect
        mW: (t in {t for t in real if (a <= t) & (t <= b)}) == ((a <= t) & (t <= b)) = L.member_collect
        mI: (t in insert(b, Set[real]())) == ((t == b) | (t in Set[real]())) = L.member_insert
        em: ~(t in Set[real]()) = L.member_empty
        md: (t in diff({t for t in real if (a <= t) & (t <= b)}, insert(b, Set[real]()))) == ((t in {t for t in real if (a <= t) & (t <= b)}) & ~(t in insert(b, Set[real]()))) = L.member_diff
        if t == b:
            tb: t == b
            k1: (a <= t) & ((t <= b) & ~(t < b)) = linarith(tb, hab)
        if (a <= t) & (t <= b):
            c2: (a <= t) & (t <= b)
            if ~(t < b):
                nb: ~(t < b)
                te: t == b = linarith(nb, L.conjD2(c2))
            k2: (t == b) | (t < b) = by(auto, te)
        if (a <= t) & (t < b):
            c3: (a <= t) & (t < b)
            k3: (a <= t) & ((t <= b) & ~(t == b)) = linarith(L.conjD1(c3), L.conjD2(c3))
        ee: (t in diff({t for t in real if (a <= t) & (t <= b)}, insert(b, Set[real]()))) == (t in {t for t in real if (a <= t) & (t < b)}) = by(auto, mO, mW, mI, em, md, k1, k2, k3)
        d1: ~((t in {t for t in real if (a <= t) & (t < b)}) & (t in insert(b, Set[real]()))) = by(auto, mO, mI, em, k1)
        d2: (t in {t for t in real if (a <= t) & (t <= b)}) == ((t in {t for t in real if (a <= t) & (t < b)}) | (t in insert(b, Set[real]()))) = by(auto, mO, mW, mI, em, k1, k2, k3)
    eo: diff({t for t in real if (a <= t) & (t <= b)}, insert(b, Set[real]())) == {t for t in real if (a <= t) & (t < b)} = L.member_ext(ee)
    ox: {t for t in real if (a <= t) & (t < b)} in extension_sets(half_open_sets, stieltjes_value(F)) = by(eo, ox0)
    tw = L.measure_two(mx, ox, px, d1, d2)
    cv: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t <= b)}) == outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t < b)}) + outer_value(half_open_sets, stieltjes_value(F))(insert(b, Set[real]())) = L.conjD2(tw)
    val: outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (a <= t) & (t < b)}) == sup({v for v in real if any((t < b) & (v == F(t)) for t in real)}) - sup({v for v in real if any((t < a) & (v == F(t)) for t in real)}) = linarith(cv, pv, L.conjD2(ci))
    return L.conjI(ox, val)

@theorem(theory='measure_extension')
def lebesgue_stieltjes_borel(F: Fn[real, real], A: Set[real]):
    "Every Borel set is measurable for the Lebesgue-Stieltjes measure. Tao, Exercise 1.7.10."
    h = given(stieltjes_function(F))
    hA = given(A in borel_reals)
    show(A in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))))
    lm = lebesgue_stieltjes_measure(h)
    mx: is_measure(extension_sets(half_open_sets, stieltjes_value(F)), outer_value(half_open_sets, stieltjes_value(F))) = L.conjD1(lm)
    hv: all(implies(c <= d, ({t for t in real if (c < t) & (t <= d)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (c < t) & (t <= d)}) == F(d) - F(c))) for c in real for d in real) = L.conjD2(lm)
    sa = L.sigma_algebra_measurable_sets(mx)
    se: sigma_algebra(measurable_sets(extension_sets(half_open_sets, stieltjes_value(F)))) = sa
    md: measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) == {E for E in realsets if all(implies(B in extension_sets(half_open_sets, stieltjes_value(F)), E & B in extension_sets(half_open_sets, stieltjes_value(F))) for B in realsets)} = L.measurable_sets_def
    sd = L.sigma_algebra_def(se)
    cu: all(implies(all(S(n) in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) for n in nat), {x for x in real if any(x in S(n) for n in nat)} in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F)))) for S in realsetseqs) = L.conjD2(L.conjD2(sd))
    for c in real:
        def T(n: nat):
            return {t for t in real if (c - of_nat(n) < t) & (t <= c)}

        for n in nat:
            nn: 0 <= of_nat(n) = linarith
            le: c - of_nat(n) <= c = linarith(nn)
            v0 = hv(c - of_nat(n), c)
            v1: ({t for t in real if (c - of_nat(n) < t) & (t <= c)} in extension_sets(half_open_sets, stieltjes_value(F))) & (outer_value(half_open_sets, stieltjes_value(F))({t for t in real if (c - of_nat(n) < t) & (t <= c)}) == F(c) - F(c - of_nat(n))) = by(v0, le)
            tm: T(n) in extension_sets(half_open_sets, stieltjes_value(F)) = L.conjD1(v1)
            for B in realsets:
                if B in extension_sets(half_open_sets, stieltjes_value(F)):
                    bm: B in extension_sets(half_open_sets, stieltjes_value(F))
                    ib = L.measure_inter(mx, tm, bm)
                    cut: T(n) & B in extension_sets(half_open_sets, stieltjes_value(F)) = ib
                c0: implies(B in extension_sets(half_open_sets, stieltjes_value(F)), T(n) & B in extension_sets(half_open_sets, stieltjes_value(F))) = auto
            cA: all(implies(B in extension_sets(half_open_sets, stieltjes_value(F)), T(n) & B in extension_sets(half_open_sets, stieltjes_value(F))) for B in realsets) = c0
            mc: (T(n) in {E for E in realsets if all(implies(B in extension_sets(half_open_sets, stieltjes_value(F)), E & B in extension_sets(half_open_sets, stieltjes_value(F))) for B in realsets)}) == all(implies(B in extension_sets(half_open_sets, stieltjes_value(F)), T(n) & B in extension_sets(half_open_sets, stieltjes_value(F))) for B in realsets) = L.member_collect
            tc: T(n) in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) = by(auto, md, mc, cA)
        tcs: all(T(n) in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) for n in nat) = tc
        ut0 = cu(T)
        ut: {x for x in real if any(x in T(n) for n in nat)} in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) = by(ut0, tcs)
        for x in real:
            cU: (x in {x for x in real if any(x in T(n) for n in nat)}) == any(x in T(n) for n in nat) = L.member_collect
            cH: (x in {w for w in real if w <= c}) == (x <= c) = L.member_collect
            for n in nat:
                mt: (x in T(n)) == ((c - of_nat(n) < x) & (x <= c)) = L.member_collect
            if any(x in T(n) for n in nat):
                e1: any(x in T(n) for n in nat)
                n, hn = choose(e1)
                m1 = mt(n)
                k1: (c - of_nat(n) < x) & (x <= c) = by(auto, m1, hn)
                k2: x <= c = L.conjD2(k1)
            if x <= c:
                xc: x <= c
                ar: any(c - x + 1 <= of_nat(n) for n in nat) = L.real_arch_simple
                n, hn2 = choose(ar)
                k3: (c - of_nat(n) < x) & (x <= c) = linarith(hn2, xc)
                m2 = mt(n)
                k4: x in T(n) = by(auto, m2, k3)
                e2: any(x in T(n) for n in nat) = by(k4, witness=n)
            ee: (x in {x for x in real if any(x in T(n) for n in nat)}) == (x in {w for w in real if w <= c}) = by(auto, cU, cH, k2, e2)
        eu: {x for x in real if any(x in T(n) for n in nat)} == {w for w in real if w <= c} = L.member_ext(ee)
        hl: {w for w in real if w <= c} in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) = by(eu, ut)
    hls: all({w for w in real if w <= c} in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) for c in real) = hl
    rd: random_var(measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))), lambda x: x) == all({w for w in real if w <= c} in measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))) for c in real) = L.random_var_def
    rv: random_var(measurable_sets(extension_sets(half_open_sets, stieltjes_value(F))), lambda x: x) = by(auto, rd, hls)
    bl = L.borel_least(se, rv, hA)
    return bl

@theorem(theory='measure_extension')
def extend_point_cover_right(t: real, x: real, n: nat):
    show(implies((x + power(real(1) / 2, n) < t) & (t <= x + 1), any((x + power(real(1) / 2, k + 1) < t) & (t <= x + power(real(1) / 2, k)) for k in nat)))
    match n:
        case 0:
            if (x + power(real(1) / 2, 0) < t) & (t <= x + 1):
                h: (x + power(real(1) / 2, 0) < t) & (t <= x + 1)
                p0: power(real(1) / 2, 0) == 1 = ring
                bad: False = linarith(L.conjD1(h), L.conjD2(h), p0)
                r: any((x + power(real(1) / 2, k + 1) < t) & (t <= x + power(real(1) / 2, k)) for k in nat) = by(auto, bad)
        case Suc(j):
            ih = extend_point_cover_right(t=t, x=x, n=j)
            sk: Suc(j) == j + 1 = linarith
            if (x + power(real(1) / 2, Suc(j)) < t) & (t <= x + 1):
                h: (x + power(real(1) / 2, Suc(j)) < t) & (t <= x + 1)
                if x + power(real(1) / 2, j) < t:
                    lt: x + power(real(1) / 2, j) < t
                    both = L.conjI(lt, L.conjD2(h))
                    r1: any((x + power(real(1) / 2, k + 1) < t) & (t <= x + power(real(1) / 2, k)) for k in nat) = by(ih, both)
                else:
                    nlt: ~(x + power(real(1) / 2, j) < t)
                    up: t <= x + power(real(1) / 2, j) = linarith(nlt)
                    pe: power(real(1) / 2, Suc(j)) == power(real(1) / 2, j + 1) == power(real(1) / 2, j + 1) = by(sk, L.eq_refl)
                    lo: x + power(real(1) / 2, j + 1) < t = linarith(L.conjD1(h), pe)
                    q = L.conjI(lo, up)
                    r2: any((x + power(real(1) / 2, k + 1) < t) & (t <= x + power(real(1) / 2, k)) for k in nat) = by(q, witness=j)


@theorem(theory='measure_extension')
def extend_cdf_split(D: Set[Set[real]], k: Fn[Set[real], real], a: real, b: real, c: real):
    hm = given(is_measure(D, k))
    hfin = given(all(implies(a <= b, {t for t in real if (a < t) & (t <= b)} in D) for a in real for b in real))
    hab = given(a <= b)
    hbc = given(b <= c)
    show(k({t for t in real if (a < t) & (t <= c)}) == k({t for t in real if (a < t) & (t <= b)}) + k({t for t in real if (b < t) & (t <= c)}))
    f1 = hfin(a, b)
    f2 = hfin(b, c)
    m1: {t for t in real if (a < t) & (t <= b)} in D = by(f1, hab)
    m2: {t for t in real if (b < t) & (t <= c)} in D = by(f2, hbc)
    for t in real:
        c1: (t in {t for t in real if (a < t) & (t <= b)}) == ((a < t) & (t <= b)) = L.member_collect
        c2: (t in {t for t in real if (b < t) & (t <= c)}) == ((b < t) & (t <= c)) = L.member_collect
        c3: (t in {t for t in real if (a < t) & (t <= c)}) == ((a < t) & (t <= c)) = L.member_collect
        if (a < t) & (t <= b):
            u1: (a < t) & (t <= b)
            k1: ((a < t) & (t <= c)) & ~(b < t) = linarith(L.conjD1(u1), L.conjD2(u1), hbc)
        if (b < t) & (t <= c):
            u2: (b < t) & (t <= c)
            k2: (a < t) & (t <= c) = linarith(L.conjD1(u2), L.conjD2(u2), hab)
        if (a < t) & (t <= c):
            u3: (a < t) & (t <= c)
            if ~(t <= b):
                nb: ~(t <= b)
                bl: b < t = linarith(nb)
            k3: (t <= b) | (b < t) = by(auto, bl)
        d1: ~((t in {t for t in real if (a < t) & (t <= b)}) & (t in {t for t in real if (b < t) & (t <= c)})) = by(auto, c1, c2, k1)
        d2: (t in {t for t in real if (a < t) & (t <= c)}) == ((t in {t for t in real if (a < t) & (t <= b)}) | (t in {t for t in real if (b < t) & (t <= c)})) = by(auto, c1, c2, c3, k1, k2, k3)
    tw = L.measure_two(hm, m1, m2, d1, d2)
    return L.conjD2(tw)


@theorem(theory='measure_extension')
def extend_cdf_increment(D: Set[Set[real]], k: Fn[Set[real], real], F: Fn[real, real], a: real, b: real):
    hm = given(is_measure(D, k))
    hfin = given(all(implies(a <= b, {t for t in real if (a < t) & (t <= b)} in D) for a in real for b in real))
    hF = given(all(F(u) == (k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})) for u in real))
    hab = given(a <= b)
    show(k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a))
    fa: F(a) == (k({t for t in real if (0 < t) & (t <= a)}) if 0 <= a else -k({t for t in real if (a < t) & (t <= 0)})) = hF
    fb: F(b) == (k({t for t in real if (0 < t) & (t <= b)}) if 0 <= b else -k({t for t in real if (b < t) & (t <= 0)})) = hF
    z: 0 <= 0 = linarith
    if 0 <= a:
        ha: 0 <= a
        hb: 0 <= b = linarith(ha, hab)
        ea: F(a) == k({t for t in real if (0 < t) & (t <= a)}) = by(fa, ha, L.if_P)
        eb: F(b) == k({t for t in real if (0 < t) & (t <= b)}) = by(fb, hb, L.if_P)
        s1 = extend_cdf_split(hm, hfin, ha, hab)
        r1: k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a) = linarith(s1, ea, eb)
    else:
        na: ~(0 <= a)
        a0: a <= 0 = linarith(na)
        ea2: F(a) == -k({t for t in real if (a < t) & (t <= 0)}) = by(fa, na, L.if_not_P)
        if 0 <= b:
            hb2: 0 <= b
            eb2: F(b) == k({t for t in real if (0 < t) & (t <= b)}) = by(fb, hb2, L.if_P)
            s2 = extend_cdf_split(hm, hfin, a0, hb2)
            r2: k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a) = linarith(s2, ea2, eb2)
        else:
            nb: ~(0 <= b)
            b0: b <= 0 = linarith(nb)
            eb3: F(b) == -k({t for t in real if (b < t) & (t <= 0)}) = by(fb, nb, L.if_not_P)
            s3 = extend_cdf_split(hm, hfin, hab, b0)
            r3: k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a) = linarith(s3, ea2, eb3)
        r4: k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a) = by(auto, r2, r3)
    return by(auto, r1, r4)


@theorem(theory='measure_extension')
def extend_cdf_stieltjes(D: Set[Set[real]], k: Fn[Set[real], real], F: Fn[real, real]):
    hm = given(is_measure(D, k))
    hfin = given(all(implies(a <= b, {t for t in real if (a < t) & (t <= b)} in D) for a in real for b in real))
    hF = given(all(F(u) == (k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})) for u in real))
    show(stieltjes_function(F))
    for a in real:
        for b in real:
            if a <= b:
                ab: a <= b
                inc = extend_cdf_increment(hm, hfin, hF, ab)
                f1 = hfin(a, b)
                m1: {t for t in real if (a < t) & (t <= b)} in D = by(f1, ab)
                nn = L.measure_nonneg(hm, m1)
                le: F(a) <= F(b) = linarith(inc, nn)
            mono0: implies(a <= b, F(a) <= F(b)) = auto
    mono: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = mono0
    for x in real:
        for e in real:
            if 0 < e:
                he: 0 < e
                half: 0 < (real(1) / 2) = linarith
                p0: power(real(1) / 2, 0) == 1 = ring
                for n in nat:
                    pp: 0 < power(real(1) / 2, n) = L.real_pow_lt(half)
                    p1: power(real(1) / 2, n + 1) == power(real(1) / 2, n) * power(real(1) / 2, 1) = L.real_pow_add
                    p2: power(real(1) / 2, 1) == (real(1) / 2) = L.real_pow_1
                    p3: power(real(1) / 2, n + 1) == power(real(1) / 2, n) * (real(1) / 2) = by(p2, p1)
                def Sq(n: nat):
                    return {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))}

                for n in nat:
                    w0: Sq(n) == Sq(n) = auto
                    w1: any(Y == Sq(n) for Y in realsets) = by(w0, witness=Sq(n))
                sk: any(all(Q(n) == Sq(n) for n in nat) for Q in realsetseqs) = by(L.skolem_thm, w1)
                Q, hQ = choose(sk)
                for n in nat:
                    h9: 0 < power(real(1) / 2, n) = pp
                    h10: power(real(1) / 2, n + 1) == power(real(1) / 2, n) * (real(1) / 2) = p3
                    le: x + power(real(1) / 2, n + 1) <= x + power(real(1) / 2, n) = linarith(h9, h10)
                    qe: Q(n) == {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))} = hQ
                    f2 = hfin(x + power(real(1) / 2, n + 1), x + power(real(1) / 2, n))
                    md: {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))} in D = by(f2, le)
                    qm: Q(n) in D = by(qe, md)
                    inc = extend_cdf_increment(hm, hfin, hF, le)
                    qv: k(Q(n)) == F(x + power(real(1) / 2, n)) - F(x + power(real(1) / 2, n + 1)) = by(qe, inc)
                qms: all(Q(n) in D for n in nat) = qm
                for i in nat:
                    for j in nat:
                        for t in real:
                            if (t in Q(i)) & (t in Q(j)):
                                both: (t in Q(i)) & (t in Q(j))
                                for n in nat:
                                    qe2: Q(n) == {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))} = hQ
                                    cm: (t in {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))}) == ((x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))) = L.member_collect
                                    mb: (t in Q(n)) == ((x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))) = by(qe2, cm)
                                bi: t in Q(i) = L.conjD1(both)
                                bj: t in Q(j) = L.conjD2(both)
                                mi = mb(i)
                                mj = mb(j)
                                ri: (x + power(real(1) / 2, i + 1) < t) & (t <= x + power(real(1) / 2, i)) = by(auto, mi, bi)
                                rj: (x + power(real(1) / 2, j + 1) < t) & (t <= x + power(real(1) / 2, j)) = by(auto, mj, bj)
                                h0: 0 <= (real(1) / 2) = linarith
                                h1: (real(1) / 2) <= 1 = linarith
                                if i < j:
                                    ij: i < j
                                    s1: i + 1 <= j = linarith(ij)
                                    an = L.real_pow_mono_inv(h0, h1, s1)
                                    bad1: False = linarith(an, L.conjD1(ri), L.conjD2(rj))
                                if j < i:
                                    ji: j < i
                                    s2: j + 1 <= i = linarith(ji)
                                    an2 = L.real_pow_mono_inv(h0, h1, s2)
                                    bad2: False = linarith(an2, L.conjD1(rj), L.conjD2(ri))
                                if ~(i < j) & ~(j < i):
                                    nn2: ~(i < j) & ~(j < i)
                                    q1: i == j = linarith(L.conjD1(nn2), L.conjD2(nn2))
                                eq: i == j = by(auto, bad1, bad2, q1)
                            d0: implies((t in Q(i)) & (t in Q(j)), i == j) = auto
                disj: all(implies((t in Q(i)) & (t in Q(j)), i == j) for i in nat for j in nat for t in real) = d0
                for n in nat:
                    for i in nat:
                        if i < n:
                            il: i < n
                            q3: k(Q(i)) == F(x + power(real(1) / 2, i)) - F(x + power(real(1) / 2, i + 1)) = qv
                            q4: k(Q(i)) == -F(x + power(real(1) / 2, i + 1)) - -F(x + power(real(1) / 2, i)) = linarith(q3)
                    pc: psum(lambda i: k(Q(i)), n) == psum(lambda i: -F(x + power(real(1) / 2, i + 1)) - -F(x + power(real(1) / 2, i)), n) = L.psum_cong(q4)
                    tl: psum(lambda i: -F(x + power(real(1) / 2, i + 1)) - -F(x + power(real(1) / 2, i)), n) == -F(x + power(real(1) / 2, n)) - -F(x + power(real(1) / 2, 0)) = extend_tele(v=lambda i: -F(x + power(real(1) / 2, i)), n=n)
                    f0: F(x + power(real(1) / 2, 0)) == F(x + 1) == F(x + 1) = by(p0, L.eq_refl)
                    sv: psum(lambda i: k(Q(i)), n) == F(x + 1) - F(x + power(real(1) / 2, n)) = linarith(pc, tl, f0)
                    h11: 0 < power(real(1) / 2, n) = pp
                    xl: x <= x + power(real(1) / 2, n) = linarith(h11)
                    mm = mono(x, x + power(real(1) / 2, n))
                    fm: F(x) <= F(x + power(real(1) / 2, n)) = by(mm, xl)
                    bd: psum(lambda i: k(Q(i)), n) <= F(x + 1) - F(x) = linarith(sv, fm)
                bds: all(psum(lambda i: k(Q(i)), n) <= F(x + 1) - F(x) for n in nat) = bd
                mc = L.measure_count(hm, qms, disj, bds)
                lim0 = L.conjD2(mc)
                for t in real:
                    cU: (t in {w for w in real if any(w in Q(n) for n in nat)}) == any(t in Q(n) for n in nat) = L.member_collect
                    cX: (t in {t for t in real if (x < t) & (t <= x + 1)}) == ((x < t) & (t <= x + 1)) = L.member_collect
                    for n in nat:
                        qe3: Q(n) == {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))} = hQ
                        cm3: (t in {t for t in real if (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))}) == ((x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))) = L.member_collect
                        mb3: (t in Q(n)) == ((x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n))) = by(qe3, cm3)
                    if any(t in Q(n) for n in nat):
                        e1: any(t in Q(n) for n in nat)
                        n, hn = choose(e1)
                        m3 = mb3(n)
                        r5: (x + power(real(1) / 2, n + 1) < t) & (t <= x + power(real(1) / 2, n)) = by(auto, m3, hn)
                        a1: 0 < power(real(1) / 2, n + 1) = pp
                        h0b: 0 <= (real(1) / 2) = linarith
                        h1b: (real(1) / 2) <= 1 = linarith
                        z0: 0 <= n = linarith
                        a2 = L.real_pow_mono_inv(h0b, h1b, z0)
                        k5: (x < t) & (t <= x + 1) = linarith(L.conjD1(r5), L.conjD2(r5), a1, a2, p0)
                    if (x < t) & (t <= x + 1):
                        e2: (x < t) & (t <= x + 1)
                        dp: 0 < t - x = linarith(L.conjD1(e2))
                        hl1: (real(1) / 2) < 1 = linarith
                        ar = L.real_arch_pow_inv(dp, hl1)
                        m, hm2 = choose(ar)
                        lt: x + power(real(1) / 2, m) < t = linarith(hm2)
                        both2 = L.conjI(lt, L.conjD2(e2))
                        pc1 = extend_point_cover_right(t=t, x=x, n=m)
                        k8: any((x + power(real(1) / 2, j + 1) < t) & (t <= x + power(real(1) / 2, j)) for j in nat) = by(pc1, both2)
                        j, hj = choose(k8)
                        mj2 = mb3(j)
                        k9: t in Q(j) = by(auto, mj2, hj)
                        e3: any(t in Q(n) for n in nat) = by(k9, witness=j)
                    ee: (t in {w for w in real if any(w in Q(n) for n in nat)}) == (t in {t for t in real if (x < t) & (t <= x + 1)}) = by(auto, cU, cX, k5, e3)
                eu: {w for w in real if any(w in Q(n) for n in nat)} == {t for t in real if (x < t) & (t <= x + 1)} = L.member_ext(ee)
                x1: x <= x + 1 = linarith
                tot = extend_cdf_increment(hm, hfin, hF, x1)
                uv: k({w for w in real if any(w in Q(n) for n in nat)}) == F(x + 1) - F(x) = by(eu, tot)
                lim: seq_lim(psum(lambda i: k(Q(i))), F(x + 1) - F(x)) = by(uv, lim0)
                sd: seq_lim(psum(lambda i: k(Q(i))), F(x + 1) - F(x)) == all(implies(0 < r, any(all(implies(N <= n, abs(psum(lambda i: k(Q(i)), n) - (F(x + 1) - F(x))) < r) for n in nat) for N in nat)) for r in real) = L.seq_lim_def
                ev: all(implies(0 < r, any(all(implies(N <= n, abs(psum(lambda i: k(Q(i)), n) - (F(x + 1) - F(x))) < r) for n in nat) for N in nat)) for r in real) = by(auto, sd, lim)
                ex: any(all(implies(N <= n, abs(psum(lambda i: k(Q(i)), n) - (F(x + 1) - F(x))) < e) for n in nat) for N in nat) = by(ev, he)
                N, hN = choose(ex)
                NN: N <= N = linarith
                an3: abs(psum(lambda i: k(Q(i)), N) - (F(x + 1) - F(x))) < e = by(hN, NN)
                svN = sv(N)
                lt3: (abs(psum(lambda i: k(Q(i)), N) - (F(x + 1) - F(x))) < e) == ((-e < psum(lambda i: k(Q(i)), N) - (F(x + 1) - F(x))) & (psum(lambda i: k(Q(i)), N) - (F(x + 1) - F(x)) < e)) = L.real_abs_lt
                nb3: (-e < psum(lambda i: k(Q(i)), N) - (F(x + 1) - F(x))) & (psum(lambda i: k(Q(i)), N) - (F(x + 1) - F(x)) < e) = by(auto, lt3, an3)
                close: F(x + power(real(1) / 2, N)) < F(x) + e = linarith(L.conjD1(nb3), svN)
                dpos: 0 < power(real(1) / 2, N) = pp
                for y in real:
                    if (x < y) & (y < x + power(real(1) / 2, N)):
                        yy: (x < y) & (y < x + power(real(1) / 2, N))
                        yl: y <= x + power(real(1) / 2, N) = linarith(L.conjD2(yy))
                        my = mono(y, x + power(real(1) / 2, N))
                        fy: F(y) <= F(x + power(real(1) / 2, N)) = by(my, yl)
                        res: F(y) < F(x) + e = linarith(fy, close)
                    yi: implies(x < y, implies(y < x + power(real(1) / 2, N), F(y) < F(x) + e)) = by(auto, res)
                yall: all(implies(x < y, implies(y < x + power(real(1) / 2, N), F(y) < F(x) + e)) for y in real) = yi
                both3 = L.conjI(dpos, yall)
                dex: any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real) = by(both3, witness=power(real(1) / 2, N))
            rc0: implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) = auto
    rc: all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real) = rc0
    sf: stieltjes_function(F) == (all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real)) = L.stieltjes_function_def
    both4 = L.conjI(mono, rc)
    fin: stieltjes_function(F) = by(auto, sf, both4)
    return fin


@theorem(theory='measure_extension')
def lebesgue_stieltjes_converse(D: Set[Set[real]], k: Fn[Set[real], real]):
    "A measure on the reals that is finite on bounded intervals is the Lebesgue-Stieltjes measure of an increasing right continuous function: they agree on the half open intervals and on every Borel set. Tao, Theorem 1.7.9."
    hm = given(is_measure(D, k))
    hfin = given(all(implies(a <= b, {t for t in real if (a < t) & (t <= b)} in D) for a in real for b in real))
    show(any(stieltjes_function(F) & (all(implies(a <= b, k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a)) for a in real for b in real) & all(implies(all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), A in M) for M in realsetfams), ((A in D) == (A in extension_sets(half_open_sets, stieltjes_value(F)))) & implies(A in D, k(A) == outer_value(half_open_sets, stieltjes_value(F))(A))) for A in realsets)) for F in realfuns))
    for u in real:
        v0: (k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})) == (k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})) = auto
        v1: any(z == (k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})) for z in real) = by(v0, witness=(k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})))
    sk: any(all(F(u) == (k({t for t in real if (0 < t) & (t <= u)}) if 0 <= u else -k({t for t in real if (u < t) & (t <= 0)})) for u in real) for F in realfuns) = by(L.skolem_thm, v1)
    F, hF = choose(sk)
    h = extend_cdf_stieltjes(hm, hfin, hF)
    for a in real:
        for b in real:
            if a <= b:
                ab: a <= b
                inc0 = extend_cdf_increment(hm, hfin, hF, ab)
            inc1: implies(a <= b, k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a)) = auto
    incs: all(implies(a <= b, k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a)) for a in real for b in real) = inc1
    pm = stieltjes_premeasure(h)
    for B in realsets:
        if B in half_open_sets:
            hB: B in half_open_sets
            el = extend_half_elim(hB)
            a, ha = choose(el)
            b, hb = choose(ha)
            ab2: a <= b = L.conjD1(hb)
            be: B == {t for t in real if (a < t) & (t <= b)} = L.conjD2(hb)
            f3 = hfin(a, b)
            m3: {t for t in real if (a < t) & (t <= b)} in D = by(f3, ab2)
            sv3: stieltjes_value(F, {t for t in real if (a < t) & (t <= b)}) == F(b) - F(a) = extend_stieltjes_value(ab2)
            i3 = incs(a, b)
            kv: k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a) = by(i3, ab2)
            r6: k({t for t in real if (a < t) & (t <= b)}) == stieltjes_value(F, {t for t in real if (a < t) & (t <= b)}) = linarith(sv3, kv)
            c6 = L.conjI(m3, r6)
            ag9: (B in D) & (k(B) == stieltjes_value(F)(B)) = by(be, c6)
        ag0: implies(B in half_open_sets, (B in D) & (k(B) == stieltjes_value(F)(B))) = auto
    ag1: all(implies(B in half_open_sets, (B in D) & (k(B) == stieltjes_value(F)(B))) for B in realsets) = ag0

    def Vn(n: nat):
        return {t for t in real if (-of_nat(n) < t) & (t <= of_nat(n))}

    for n in nat:
        vm = extend_half_any(-of_nat(n), of_nat(n))
    vr: all(Vn(n) in half_open_sets for n in nat) = vm
    for w in real:
        a9: any(abs(w) + 1 <= of_nat(n) for n in nat) = L.real_arch_simple
        n, hn = choose(a9)
        mc9: (w in Vn(n)) == ((-of_nat(n) < w) & (w <= of_nat(n))) = L.member_collect
        in1: (-of_nat(n) < w) & (w <= of_nat(n)) = linarith(hn)
        wv: w in Vn(n) = by(auto, mc9, in1)
        ex9: any(w in Vn(j) for j in nat) = by(wv, witness=n)
    cov: all(any(w in Vn(n) for n in nat) for w in real) = ex9
    both5 = L.conjI(vr, cov)
    sf9: any(all(V(n) in half_open_sets for n in nat) & all(any(w in V(n) for n in nat) for w in real) for V in realsetseqs) = by(both5, witness=Vn)
    for A in realsets:
        if all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), A in M) for M in realsetfams):
            gen: all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), A in M) for M in realsetfams)
            u9 = premeasure_extension_unique(pm, hm, ag1, sf9, gen)
        g0: implies(all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), A in M) for M in realsetfams), ((A in D) == (A in extension_sets(half_open_sets, stieltjes_value(F)))) & implies(A in D, k(A) == outer_value(half_open_sets, stieltjes_value(F))(A))) = auto
    gens: all(implies(all(implies(sigma_algebra(M) & all(implies(B in half_open_sets, B in M) for B in realsets), A in M) for M in realsetfams), ((A in D) == (A in extension_sets(half_open_sets, stieltjes_value(F)))) & implies(A in D, k(A) == outer_value(half_open_sets, stieltjes_value(F))(A))) for A in realsets) = g0
    all9 = L.conjI(h, L.conjI(incs, gens))
    return by(all9, witness=F)

@theorem(theory='measure_extension')
def extend_stieltjes_shift(F: Fn[real, real], G: Fn[real, real], c: real):
    h = given(stieltjes_function(F))
    hs = given(all(G(x) == F(x) + c for x in real))
    show(stieltjes_function(G))
    sf: stieltjes_function(F) == (all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real)) = L.stieltjes_function_def
    pa: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) & all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real) = by(auto, sf, h)
    mo: all(implies(u <= v, F(u) <= F(v)) for u in real for v in real) = L.conjD1(pa)
    rc: all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real)) for x in real for e in real) = L.conjD2(pa)
    for u in real:
        for v in real:
            if u <= v:
                uv: u <= v
                m = mo(u, v)
                fm: F(u) <= F(v) = by(m, uv)
                gu: G(u) == F(u) + c = hs
                gv: G(v) == F(v) + c = hs
                r: G(u) <= G(v) = linarith(fm, gu, gv)
            g0: implies(u <= v, G(u) <= G(v)) = auto
    gmo: all(implies(u <= v, G(u) <= G(v)) for u in real for v in real) = g0
    for x in real:
        for e in real:
            if 0 < e:
                he: 0 < e
                q = rc(x, e)
                ex: any((0 < d) & all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) for d in real) = by(q, he)
                d, hd = choose(ex)
                dp: 0 < d = L.conjD1(hd)
                al: all(implies(x < y, implies(y < x + d, F(y) < F(x) + e)) for y in real) = L.conjD2(hd)
                for y in real:
                    if (x < y) & (y < x + d):
                        yy: (x < y) & (y < x + d)
                        z = al(y)
                        y1: x < y = L.conjD1(yy)
                        y2: y < x + d = L.conjD2(yy)
                        fy: F(y) < F(x) + e = by(z, y1, y2)
                        gy: G(y) == F(y) + c = hs
                        gx: G(x) == F(x) + c = hs
                        res: G(y) < G(x) + e = linarith(fy, gy, gx)
                    yi: implies(x < y, implies(y < x + d, G(y) < G(x) + e)) = by(auto, res)
                yall: all(implies(x < y, implies(y < x + d, G(y) < G(x) + e)) for y in real) = yi
                both = L.conjI(dp, yall)
                dex: any((0 < dd) & all(implies(x < y, implies(y < x + dd, G(y) < G(x) + e)) for y in real) for dd in real) = by(both, witness=d)
            rc0: implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, G(y) < G(x) + e)) for y in real) for d in real)) = auto
    grc: all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, G(y) < G(x) + e)) for y in real) for d in real)) for x in real for e in real) = rc0
    sg: stieltjes_function(G) == (all(implies(u <= v, G(u) <= G(v)) for u in real for v in real) & all(implies(0 < e, any((0 < d) & all(implies(x < y, implies(y < x + d, G(y) < G(x) + e)) for y in real) for d in real)) for x in real for e in real)) = L.stieltjes_function_def
    both2 = L.conjI(gmo, grc)
    fin: stieltjes_function(G) = by(auto, sg, both2)
    return fin

@theorem(theory='measure_extension')
def lebesgue_stieltjes_distribution(D: Set[Set[real]], k: Fn[Set[real], real], G: Fn[real, real]):
    "The distribution function of a probability on the reals is increasing and right continuous, and its increments are the probabilities of the half open intervals. Tao, Theorem 1.7.9."
    hm = given(is_measure(D, k))
    hu = given({w for w in real if true} in D)
    h1 = given(k({w for w in real if true}) == 1)
    hl = given(all({t for t in real if t <= c} in D for c in real))
    hG = given(all(G(c) == k({t for t in real if t <= c}) for c in real))
    show(stieltjes_function(G) & all(implies(a <= b, k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a)) for a in real for b in real))
    for a in real:
        for b in real:
            if a <= b:
                ab: a <= b
                m1: {t for t in real if t <= a} in D = hl
                m2: {t for t in real if t <= b} in D = hl
                md = L.measure_diff(hm, m2, m1)
                for t in real:
                    c1: (t in {t for t in real if t <= a}) == (t <= a) = L.member_collect
                    c2: (t in {t for t in real if t <= b}) == (t <= b) = L.member_collect
                    c3: (t in {t for t in real if (a < t) & (t <= b)}) == ((a < t) & (t <= b)) = L.member_collect
                    cd: (t in diff({t for t in real if t <= b}, {t for t in real if t <= a})) == ((t in {t for t in real if t <= b}) & ~(t in {t for t in real if t <= a})) = L.member_diff
                    if t <= a:
                        u1: t <= a
                        k1: (t <= b) & ~(a < t) = linarith(u1, ab)
                    if (a < t) & (t <= b):
                        u2: (a < t) & (t <= b)
                        k2: (t <= b) & ~(t <= a) = linarith(L.conjD1(u2), L.conjD2(u2))
                    if (t <= b) & ~(t <= a):
                        u3: (t <= b) & ~(t <= a)
                        k3: (a < t) & (t <= b) = linarith(L.conjD1(u3), L.conjD2(u3))
                    e1: (t in diff({t for t in real if t <= b}, {t for t in real if t <= a})) == (t in {t for t in real if (a < t) & (t <= b)}) = by(auto, cd, c1, c2, c3, k2, k3)
                    d1: ~((t in {t for t in real if t <= a}) & (t in {t for t in real if (a < t) & (t <= b)})) = by(auto, c1, c3, k1)
                    d2: (t in {t for t in real if t <= b}) == ((t in {t for t in real if t <= a}) | (t in {t for t in real if (a < t) & (t <= b)})) = by(auto, c1, c2, c3, k1, k2, k3)
                eq: diff({t for t in real if t <= b}, {t for t in real if t <= a}) == {t for t in real if (a < t) & (t <= b)} = L.member_ext(e1)
                mh: {t for t in real if (a < t) & (t <= b)} in D = by(eq, md)
                tw = L.measure_two(hm, m1, mh, d1, d2)
                va: k({t for t in real if t <= b}) == k({t for t in real if t <= a}) + k({t for t in real if (a < t) & (t <= b)}) = L.conjD2(tw)
                ga: G(a) == k({t for t in real if t <= a}) = hG
                gb: G(b) == k({t for t in real if t <= b}) = hG
                inc: k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a) = linarith(va, ga, gb)
                both = L.conjI(mh, inc)
            g0: implies(a <= b, ({t for t in real if (a < t) & (t <= b)} in D) & (k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a))) = auto
    all0: all(implies(a <= b, ({t for t in real if (a < t) & (t <= b)} in D) & (k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a))) for a in real for b in real) = g0
    for a in real:
        for b in real:
            if a <= b:
                ab2: a <= b
                q = all0(a, b)
                q2: ({t for t in real if (a < t) & (t <= b)} in D) & (k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a)) = by(q, ab2)
                q3: {t for t in real if (a < t) & (t <= b)} in D = L.conjD1(q2)
                q4: k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a) = L.conjD2(q2)
    hfin: all(implies(a <= b, {t for t in real if (a < t) & (t <= b)} in D) for a in real for b in real) = q3
    incs: all(implies(a <= b, k({t for t in real if (a < t) & (t <= b)}) == G(b) - G(a)) for a in real for b in real) = q4
    cv = lebesgue_stieltjes_converse(hm, hfin)
    F, hF = choose(cv)
    sfF: stieltjes_function(F) = L.conjD1(hF)
    incF: all(implies(a <= b, k({t for t in real if (a < t) & (t <= b)}) == F(b) - F(a)) for a in real for b in real) = L.conjD1(L.conjD2(hF))
    for x in real:
        if 0 <= x:
            p1: 0 <= x
            a1 = incs(0, x)
            a2 = incF(0, x)
            b1: k({t for t in real if (0 < t) & (t <= x)}) == G(x) - G(0) = by(a1, p1)
            b2: k({t for t in real if (0 < t) & (t <= x)}) == F(x) - F(0) = by(a2, p1)
            r1: G(x) == F(x) + (G(0) - F(0)) = linarith(b1, b2)
        else:
            np: ~(0 <= x)
            p2: x <= 0 = linarith(np)
            a3 = incs(x, 0)
            a4 = incF(x, 0)
            b3: k({t for t in real if (x < t) & (t <= 0)}) == G(0) - G(x) = by(a3, p2)
            b4: k({t for t in real if (x < t) & (t <= 0)}) == F(0) - F(x) = by(a4, p2)
            r2: G(x) == F(x) + (G(0) - F(0)) = linarith(b3, b4)
        sh0: G(x) == F(x) + (G(0) - F(0)) = by(auto, r1, r2)
    shift: all(G(x) == F(x) + (G(0) - F(0)) for x in real) = sh0
    pf = extend_stieltjes_shift(sfF, shift)
    return L.conjI(pf, incs)


# The statements of the theorems above, each stored after the one before it.
NEW = [
    ('measure_within', {'name': 'extend_outer_empty',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real"},
      'prop': 'is_outer_measure H u ⟶ ∅ ∈ H ∧ u ∅ = 0'}),
    ('extend_outer_empty', {'name': 'extend_outer_nonneg',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_outer_measure H u ⟶ A ∈ H ⟶ 0 ≤ u A'}),
    ('extend_outer_nonneg', {'name': 'extend_outer_sub',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'A': "'a set", 'B': "'a set"},
      'prop': 'is_outer_measure H u ⟶ (∀w. w ∈ A ⟶ w ∈ B) ⟶ B ∈ H ⟶ A ∈ H ∧ u A ≤ u B'}),
    ('extend_outer_sub', {'name': 'extend_outer_count',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'C': "'a set", 'b': 'real'},
      'prop': 'is_outer_measure H u ⟶ (∀n. S n ∈ H) ⟶ (∀k. psum (λn. u (S n)) k ≤ b) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ S n)) ⟶ C ∈ H ∧ u C ≤ b'}),
    ('extend_outer_count', {'name': 'extend_outer_two',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': 'is_outer_measure H u ⟶ A ∈ H ⟶ B ∈ H ⟶ (∀w. w ∈ C ⟷ w ∈ A ∨ w ∈ B) ⟶ C ∈ H ∧ u C ≤ u A + u B'}),
    ('extend_outer_two', {'name': 'extend_car_member',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set"},
      'prop': 'E ∈ caratheodory_sets H u ⟷ (∀A. A ∈ H ⟶ u A = u (A ∩ E) + u (diff A E))'}),
    ('extend_car_member', {'name': 'extend_car_cut',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set", 'A': "'a set"},
      'prop': 'E ∈ caratheodory_sets H u ⟶ A ∈ H ⟶ u A = u (A ∩ E) + u (diff A E)'}),
    ('extend_car_cut', {'name': 'extend_car_pieces',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set", 'A': "'a set"},
      'prop': 'is_outer_measure H u ⟶ A ∈ H ⟶ (A ∩ E ∈ H ∧ diff A E ∈ H) ∧ u A ≤ u (A ∩ E) + u (diff A E)'}),
    ('extend_car_pieces', {'name': 'extend_car_intro',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set"},
      'prop': 'is_outer_measure H u ⟶ (∀A. A ∈ H ⟶ u (A ∩ E) + u (diff A E) ≤ u A) ⟶ E ∈ caratheodory_sets H u'}),
    ('extend_car_intro', {'name': 'extend_car_compl',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set", 'F': "'a set"},
      'prop': 'is_outer_measure H u ⟶ E ∈ caratheodory_sets H u ⟶ (∀w. w ∈ F ⟷ ¬(w ∈ E)) ⟶ F ∈ caratheodory_sets H u'}),
    ('extend_car_compl', {'name': 'extend_car_union',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set", 'F': "'a set", 'G': "'a set"},
      'prop': 'is_outer_measure H u ⟶ E ∈ caratheodory_sets H u ⟶ F ∈ caratheodory_sets H u ⟶ (∀w. w ∈ G ⟷ w ∈ E ∨ w ∈ F) ⟶ G ∈ caratheodory_sets H u'}),
    ('extend_car_union', {'name': 'extend_car_univ',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real"},
      'prop': 'is_outer_measure H u ⟶ univ ∈ caratheodory_sets H u'}),
    ('extend_car_univ', {'name': 'extend_car_empty',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real"},
      'prop': 'is_outer_measure H u ⟶ ∅ ∈ caratheodory_sets H u'}),
    ('extend_car_empty', {'name': 'extend_car_inter',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set", 'F': "'a set", 'G': "'a set"},
      'prop': 'is_outer_measure H u ⟶ E ∈ caratheodory_sets H u ⟶ F ∈ caratheodory_sets H u ⟶ (∀w. w ∈ G ⟷ w ∈ E ∧ w ∈ F) ⟶ G ∈ caratheodory_sets H u'}),
    ('extend_car_inter', {'name': 'extend_car_diff',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'E': "'a set", 'F': "'a set", 'G': "'a set"},
      'prop': 'is_outer_measure H u ⟶ E ∈ caratheodory_sets H u ⟶ F ∈ caratheodory_sets H u ⟶ (∀w. w ∈ G ⟷ w ∈ E ∧ ¬(w ∈ F)) ⟶ G ∈ caratheodory_sets H u'}),
    ('extend_car_diff', {'name': 'extend_car_finite',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': 'is_outer_measure H u ⟶ (∀k. S k ∈ caratheodory_sets H u) ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ⟶ {w. ∃k. k < n ∧ w ∈ S k} ∈ caratheodory_sets H u ∧ (∀A. A ∈ H ⟶ u (A ∩ {w. ∃k. k < n ∧ w ∈ S k}) = psum (λk. u (A ∩ S k)) n)'}),
    ('extend_car_finite', {'name': 'extend_car_below',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': 'is_outer_measure H u ⟶ (∀k. S k ∈ caratheodory_sets H u) ⟶ {w. ∃k. k < n ∧ w ∈ S k} ∈ caratheodory_sets H u'}),
    ('extend_car_below', {'name': 'extend_car_disjoint',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'C': "'a set"},
      'prop': 'is_outer_measure H u ⟶ (∀k. S k ∈ caratheodory_sets H u) ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ S n)) ⟶ C ∈ caratheodory_sets H u'}),
    ('extend_car_disjoint', {'name': 'extend_car_countable',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'C': "'a set"},
      'prop': 'is_outer_measure H u ⟶ (∀k. S k ∈ caratheodory_sets H u) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ S n)) ⟶ C ∈ caratheodory_sets H u'}),
    ('extend_car_countable', {'name': 'extend_car_complete',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_outer_measure H u ⟶ A ∈ H ⟶ u A = 0 ⟶ A ∈ caratheodory_sets H u'}),
    ('extend_car_complete', {'name': 'extend_car_sigma',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real"},
      'prop': 'is_outer_measure H u ⟶ sigma_algebra (caratheodory_sets H u)'}),
    ('extend_car_sigma', {'name': 'extend_lim_increasing',
      'ty': 'thm',
      'vars': {'v': 'nat ⇒ real', 'b': 'real'},
      'prop': '(∀n. v n ≤ v (Suc n)) ⟶ (∀n. v n ≤ b) ⟶ (∀c. (∀n. v n ≤ c) ⟶ b ≤ c) ⟶ seq_lim v b'}),
    ('extend_lim_increasing', {'name': 'caratheodory_measure',
      'ty': 'thm',
      'vars': {'H': "'a set set", 'u': "'a set ⇒ real"},
      'prop': 'is_outer_measure H u ⟶ (sigma_algebra (caratheodory_sets H u) ∧ measure_on (caratheodory_sets H u) (H ∩ caratheodory_sets H u) u) ∧ (∀A. A ∈ H ∧ u A = 0 ⟶ A ∈ caratheodory_sets H u)'}),
    ('caratheodory_measure', {'name': 'extend_walk_step',
      'ty': 'thm',
      'vars': {'n': 'nat'},
      'prop': 'pair_fst (extend_walk (Suc n)) + pair_snd (extend_walk (Suc n)) = pair_fst (extend_walk n) + pair_snd (extend_walk n) ∧ pair_snd (extend_walk (Suc n)) = pair_snd (extend_walk n) + 1 ∨ pair_fst (extend_walk (Suc n)) + pair_snd (extend_walk (Suc n)) = pair_fst (extend_walk n) + pair_snd (extend_walk n) + 1 ∧ pair_snd (extend_walk (Suc n)) = 0'}),
    ('extend_walk_step', {'name': 'extend_walk_less',
      'ty': 'thm',
      'vars': {'n': 'nat', 'k': 'nat'},
      'prop': 'pair_fst (extend_walk n) + pair_snd (extend_walk n) < pair_fst (extend_walk (Suc (n + k))) + pair_snd (extend_walk (Suc (n + k))) ∨ pair_fst (extend_walk n) + pair_snd (extend_walk n) = pair_fst (extend_walk (Suc (n + k))) + pair_snd (extend_walk (Suc (n + k))) ∧ pair_snd (extend_walk n) < pair_snd (extend_walk (Suc (n + k)))'}),
    ('extend_walk_less', {'name': 'extend_walk_apart',
      'ty': 'thm',
      'vars': {'i': 'nat', 'j': 'nat'},
      'prop': 'i < j ⟶ pair_fst (extend_walk i) = pair_fst (extend_walk j) ⟶ pair_snd (extend_walk i) = pair_snd (extend_walk j) ⟶ false'}),
    ('extend_walk_apart', {'name': 'extend_walk_inj',
      'ty': 'thm',
      'vars': {'m': 'nat', 'n': 'nat'},
      'prop': 'pair_fst (extend_walk m) = pair_fst (extend_walk n) ⟶ pair_snd (extend_walk m) = pair_snd (extend_walk n) ⟶ m = n'}),
    ('extend_walk_inj', {'name': 'extend_walk_row',
      'ty': 'thm',
      'vars': {'s': 'nat', 'j': 'nat'},
      'prop': '(∃n. pair_fst (extend_walk n) = s ∧ pair_snd (extend_walk n) = 0) ⟶ j ≤ s ⟶ (∃n. pair_fst (extend_walk n) = s - j ∧ pair_snd (extend_walk n) = j)'}),
    ('extend_walk_row', {'name': 'extend_walk_start',
      'ty': 'thm',
      'vars': {'s': 'nat'},
      'prop': '∃n. pair_fst (extend_walk n) = s ∧ pair_snd (extend_walk n) = 0'}),
    ('extend_walk_start', {'name': 'extend_walk_surj',
      'ty': 'thm',
      'vars': {'s': 'nat', 'j': 'nat'},
      'prop': 'j ≤ s ⟶ (∃n. pair_fst (extend_walk n) = s - j ∧ pair_snd (extend_walk n) = j)'}),
    ('extend_walk_surj', {'name': 'extend_psum_point',
      'ty': 'thm',
      'vars': {'c': 'real', 'q': 'nat', 'n': 'nat'},
      'prop': 'psum (λj. if j = q then c else 0) n = (if q < n then c else 0)'}),
    ('extend_psum_point', {'name': 'extend_index_bound',
      'ty': 'thm',
      'vars': {'f': 'nat ⇒ nat', 'g': 'nat ⇒ nat', 'n': 'nat'},
      'prop': '∃M. ∀k. k < n ⟶ f k < M ∧ g k < M'}),
    ('extend_index_bound', {'name': 'extend_double_step',
      'ty': 'thm',
      'vars': {'f': 'nat ⇒ nat', 'g': 'nat ⇒ nat', 'v': 'nat ⇒ nat ⇒ real', 'N': 'nat', 'M': 'nat'},
      'prop': '(∀m. ∀n. f m = f n ∧ g m = g n ⟶ m = n) ⟶ (∀k. k < N ⟶ f k < M ∧ g k < M) ⟶ psum (λn. v (f n) (g n)) N = psum (λi. psum (λj. if ∃n. n < N ∧ f n = i ∧ g n = j then v i j else 0) M) M'}),
    ('extend_double_step', {'name': 'extend_double_le',
      'ty': 'thm',
      'vars': {'v': 'nat ⇒ nat ⇒ real', 'r': 'nat ⇒ real', 'B': 'real', 'N': 'nat'},
      'prop': '(∀i. ∀j. 0 ≤ v i j) ⟶ (∀i. ∀k. psum (λj. v i j) k ≤ r i) ⟶ (∀k. psum (λi. r i) k ≤ B) ⟶ psum (λn. v (pair_fst (extend_walk n)) (pair_snd (extend_walk n))) N ≤ B'}),
    ('extend_double_le', {'name': 'extend_semi_parts',
      'ty': 'thm',
      'vars': {'R': "'a set set"},
      'prop': 'is_semiring R ⟶ ∅ ∈ R ∧ (∀A. ∀B. A ∈ R ∧ B ∈ R ⟶ A ∩ B ∈ R)'}),
    ('extend_semi_parts', {'name': 'extend_fdu_intro',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'T': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': '(∀i. T i ∈ R) ⟶ (∀i. ∀j. ∀w. w ∈ T i ∧ w ∈ T j ⟶ i = j) ⟶ (∀i. n ≤ i ⟶ T i = ∅) ⟶ (∀w. w ∈ A ⟷ (∃i. w ∈ T i)) ⟶ extend_fdu R A'}),
    ('extend_fdu_intro', {'name': 'extend_fdu_elim',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set"},
      'prop': 'extend_fdu R A ⟶ (∃T. ∃n::nat. (∀i. T i ∈ R) ∧ (∀i. ∀j. ∀w. w ∈ T i ∧ w ∈ T j ⟶ i = j) ∧ (∀i. n ≤ i ⟶ T i = ∅) ∧ (∀w. w ∈ A ⟷ (∃i. w ∈ T i)))'}),
    ('extend_fdu_elim', {'name': 'extend_fdu_empty',
      'ty': 'thm',
      'vars': {'R': "'a set set"},
      'prop': 'is_semiring R ⟶ extend_fdu R ∅'}),
    ('extend_fdu_empty', {'name': 'extend_fdu_single',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set"},
      'prop': 'is_semiring R ⟶ A ∈ R ⟶ extend_fdu R A'}),
    ('extend_fdu_single', {'name': 'extend_fdu_union',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': 'extend_fdu R A ⟶ extend_fdu R B ⟶ (∀w. ¬(w ∈ A ∧ w ∈ B)) ⟶ (∀w. w ∈ C ⟷ w ∈ A ∨ w ∈ B) ⟶ extend_fdu R C'}),
    ('extend_fdu_union', {'name': 'extend_fdu_unionn',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'E': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': 'is_semiring R ⟶ (∀k. extend_fdu R (E k)) ⟶ (∀i. ∀j. ∀w. w ∈ E i ∧ w ∈ E j ⟶ i = j) ⟶ extend_fdu R ({w. ∃k. k < n ∧ w ∈ E k})'}),
    ('extend_fdu_unionn', {'name': 'extend_fdu_inter_set',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': 'is_semiring R ⟶ extend_fdu R A ⟶ B ∈ R ⟶ (∀w. w ∈ C ⟷ w ∈ A ∧ w ∈ B) ⟶ extend_fdu R C'}),
    ('extend_fdu_inter_set', {'name': 'extend_fdu_inter',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': 'is_semiring R ⟶ extend_fdu R A ⟶ extend_fdu R B ⟶ (∀w. w ∈ C ⟷ w ∈ A ∧ w ∈ B) ⟶ extend_fdu R C'}),
    ('extend_fdu_inter', {'name': 'extend_fdu_diff_pair',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': 'is_semiring R ⟶ A ∈ R ⟶ B ∈ R ⟶ (∀w. w ∈ C ⟷ w ∈ A ∧ ¬(w ∈ B)) ⟶ extend_fdu R C'}),
    ('extend_fdu_diff_pair', {'name': 'extend_fdu_diff_set',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'B': "'a set", 'C': "'a set"},
      'prop': 'is_semiring R ⟶ extend_fdu R A ⟶ B ∈ R ⟶ (∀w. w ∈ C ⟷ w ∈ A ∧ ¬(w ∈ B)) ⟶ extend_fdu R C'}),
    ('extend_fdu_diff_set', {'name': 'extend_fdu_minus',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'S': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': 'is_semiring R ⟶ extend_fdu R A ⟶ (∀k. S k ∈ R) ⟶ extend_fdu R ({w. w ∈ A ∧ ¬(∃k. k < n ∧ w ∈ S k)})'}),
    ('extend_fdu_minus', {'name': 'extend_fdu_cover',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'S': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': 'is_semiring R ⟶ (∀k. S k ∈ R) ⟶ extend_fdu R ({w. ∃k. k < n ∧ w ∈ S k})'}),
    ('extend_fdu_cover', {'name': 'extend_pre_parts',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real"},
      'prop': 'is_premeasure R p ⟶ is_semiring R ∧ p ∅ = 0 ∧ (∀A. A ∈ R ⟶ 0 ≤ p A)'}),
    ('extend_pre_parts', {'name': 'extend_psum_stable',
      'ty': 'thm',
      'vars': {'v': 'nat ⇒ real', 'm': 'nat', 'k': 'nat'},
      'prop': '(∀i. m ≤ i ⟶ v i = 0) ⟶ psum v (m + k) = psum v m'}),
    ('extend_psum_stable', {'name': 'extend_pre_finite',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'U': "'a set", 'm': 'nat'},
      'prop': 'is_premeasure R p ⟶ (∀k. S k ∈ R) ⟶ (∀i. ∀j. ∀w. w ∈ S i ∧ w ∈ S j ⟶ i = j) ⟶ (∀i. m ≤ i ⟶ S i = ∅) ⟶ U ∈ R ⟶ (∀w. w ∈ U ⟷ (∃i. w ∈ S i)) ⟶ p U = psum (λk. p (S k)) m'}),
    ('extend_pre_finite', {'name': 'extend_pre_sub',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'T': "nat ⇒ 'a set", 'n': 'nat', 'k': 'nat'},
      'prop': 'is_premeasure R p ⟶ A ∈ R ⟶ (∀i. T i ∈ R) ⟶ (∀i. ∀j. ∀w. w ∈ T i ∧ w ∈ T j ⟶ i = j) ⟶ (∀i. n ≤ i ⟶ T i = ∅) ⟶ (∀i. ∀w. w ∈ T i ⟶ w ∈ A) ⟶ psum (λi. p (T i)) k ≤ p A'}),
    ('extend_pre_sub', {'name': 'extend_pre_mono',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'B': "'a set"},
      'prop': 'is_premeasure R p ⟶ A ∈ R ⟶ B ∈ R ⟶ (∀w. w ∈ A ⟶ w ∈ B) ⟶ p A ≤ p B'}),
    ('extend_pre_mono', {'name': 'extend_pre_layer',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'A': "'a set", 'S': "nat ⇒ 'a set", 'n': 'nat'},
      'prop': 'is_semiring R ⟶ A ∈ R ⟶ (∀k. S k ∈ R) ⟶ (∃T. (∀i::nat. T i ∈ R) ∧ (∀i. ∀j. ∀w. w ∈ T i ∧ w ∈ T j ⟶ i = j) ∧ (∃m. ∀i. m ≤ i ⟶ T i = ∅) ∧ (∀w. (∃i. w ∈ T i) ⟷ w ∈ A ∧ w ∈ S n ∧ ¬(∃k. k < n ∧ w ∈ S k)))'}),
    ('extend_pre_layer', {'name': 'extend_pre_subadd',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'S': "nat ⇒ 'a set", 'b': 'real'},
      'prop': 'is_premeasure R p ⟶ A ∈ R ⟶ (∀k. S k ∈ R) ⟶ (∀w. w ∈ A ⟶ (∃n. w ∈ S n)) ⟶ (∀k. psum (λi. p (S i)) k ≤ b) ⟶ p A ≤ b'}),
    ('extend_pre_subadd', {'name': 'extend_lim_above',
      'ty': 'thm',
      'vars': {'v': 'nat ⇒ real', 'l': 'real', 'n': 'nat'},
      'prop': '(∀k. v k ≤ v (Suc k)) ⟶ seq_lim v l ⟶ v n ≤ l'}),
    ('extend_lim_above', {'name': 'extend_cover_member',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 's': 'real'},
      'prop': 'cover_sum R p A s ⟷ (∃S. (∀n. S n ∈ R) ∧ (∀w. w ∈ A ⟶ (∃n. w ∈ S n)) ∧ seq_lim (psum (λn. p (S n))) s)'}),
    ('extend_cover_member', {'name': 'extend_outer_sets_member',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'A ∈ outer_sets R p ⟷ (∃s. cover_sum R p A s)'}),
    ('extend_outer_sets_member', {'name': 'extend_cover_bounds',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 's': 'real'},
      'prop': 'is_premeasure R p ⟶ cover_sum R p A s ⟶ (∃S. (∀n. S n ∈ R) ∧ (∀w. w ∈ A ⟶ (∃n. w ∈ S n)) ∧ (∀k. psum (λn. p (S n)) k ≤ s)) ∧ 0 ≤ s'}),
    ('extend_cover_bounds', {'name': 'extend_cover_le',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'S': "nat ⇒ 'a set", 'b': 'real'},
      'prop': 'is_premeasure R p ⟶ (∀n. S n ∈ R) ⟶ (∀w. w ∈ A ⟶ (∃n. w ∈ S n)) ⟶ (∀k. psum (λn. p (S n)) k ≤ b) ⟶ A ∈ outer_sets R p ∧ outer_value R p A ≤ b'}),
    ('extend_cover_le', {'name': 'extend_outer_ge',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'c': 'real'},
      'prop': 'A ∈ outer_sets R p ⟶ (∀s. cover_sum R p A s ⟶ c ≤ s) ⟶ c ≤ outer_value R p A'}),
    ('extend_outer_ge', {'name': 'extend_outer_approx',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'e': 'real'},
      'prop': 'is_premeasure R p ⟶ A ∈ outer_sets R p ⟶ 0 < e ⟶ (∃S. (∀n. S n ∈ R) ∧ (∀w. w ∈ A ⟶ (∃n. w ∈ S n)) ∧ (∀k. psum (λn. p (S n)) k ≤ outer_value R p A + e))'}),
    ('extend_outer_approx', {'name': 'extend_outer_countable',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'S': "nat ⇒ 'a set", 'C': "'a set", 'b': 'real'},
      'prop': 'is_premeasure R p ⟶ (∀n. S n ∈ outer_sets R p) ⟶ (∀k. psum (λn. outer_value R p (S n)) k ≤ b) ⟶ (∀w. w ∈ C ⟷ (∃n. w ∈ S n)) ⟶ C ∈ outer_sets R p ∧ outer_value R p C ≤ b'}),
    ('extend_outer_countable', {'name': 'is_outer_measure_outer_value',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real"},
      'prop': 'is_premeasure R p ⟶ is_outer_measure (outer_sets R p) (outer_value R p)'}),
    ('is_outer_measure_outer_value', {'name': 'extend_outer_agrees',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_premeasure R p ⟶ A ∈ R ⟶ A ∈ outer_sets R p ∧ outer_value R p A = p A'}),
    ('extend_outer_agrees', {'name': 'extend_psum_cons',
      'ty': 'thm',
      'vars': {'x': 'real', 'v': 'nat ⇒ real', 'n': 'nat'},
      'prop': 'psum (λi. if i = 0 then x else v (i - 1)) (Suc n) = x + psum v n'}),
    ('extend_psum_cons', {'name': 'extend_pre_split',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set", 'B': "'a set", 'C': "'a set", 'T': "nat ⇒ 'a set", 'n': 'nat', 'k': 'nat'},
      'prop': 'is_premeasure R p ⟶ B ∈ R ⟶ C ∈ R ⟶ (∀i. T i ∈ R) ⟶ (∀i. ∀j. ∀w. w ∈ T i ∧ w ∈ T j ⟶ i = j) ⟶ (∀i. n ≤ i ⟶ T i = ∅) ⟶ (∀i. ∀w. w ∈ T i ⟶ w ∈ B ∧ ¬(w ∈ C)) ⟶ (∀w. w ∈ A ⟷ w ∈ B ∧ w ∈ C) ⟶ p A + psum (λi. p (T i)) k ≤ p B'}),
    ('extend_pre_split', {'name': 'extend_outer_pieces',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'B': "'a set", 'A': "'a set"},
      'prop': 'is_semiring R ⟶ B ∈ R ⟶ A ∈ R ⟶ (∃T. (∀i::nat. T i ∈ R) ∧ (∀i. ∀j. ∀w. w ∈ T i ∧ w ∈ T j ⟶ i = j) ∧ (∃m. ∀i. m ≤ i ⟶ T i = ∅) ∧ (∀w. (∃i. w ∈ T i) ⟷ w ∈ B ∧ ¬(w ∈ A)))'}),
    ('extend_outer_pieces', {'name': 'extend_outer_cuts',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_premeasure R p ⟶ A ∈ R ⟶ A ∈ caratheodory_sets (outer_sets R p) (outer_value R p)'}),
    ('extend_outer_cuts', {'name': 'premeasure_extension',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real"},
      'prop': 'is_premeasure R p ⟶ (∀A. A ∈ R ⟶ A ∈ extension_sets R p ∧ outer_value R p A = p A) ∧ is_measure (extension_sets R p) (outer_value R p) ∧ (∀A. (∀M. sigma_algebra M ∧ (∀B. B ∈ R ⟶ B ∈ M) ⟶ A ∈ M) ⟶ A ∈ caratheodory_sets (outer_sets R p) (outer_value R p))'}),
    ('premeasure_extension', {'name': 'extend_new_exists',
      'ty': 'thm',
      'vars': {'S': "nat ⇒ 'a set", 'w': "'a", 'n': 'nat'},
      'prop': '(∃k. k < n ∧ w ∈ S k) ⟶ (∃m. w ∈ diff (S m) ({x. ∃k. k < m ∧ x ∈ S k}))'}),
    ('extend_new_exists', {'name': 'extend_meas_semiring',
      'ty': 'thm',
      'vars': {'E': "'a set set", 'k': "'a set ⇒ real"},
      'prop': 'is_measure E k ⟶ is_semiring E'}),
    ('extend_meas_semiring', {'name': 'extend_meas_premeasure',
      'ty': 'thm',
      'vars': {'E': "'a set set", 'k': "'a set ⇒ real"},
      'prop': 'is_measure E k ⟶ is_premeasure E k'}),
    ('extend_meas_premeasure', {'name': 'extend_meas_fdu',
      'ty': 'thm',
      'vars': {'E': "'a set set", 'k': "'a set ⇒ real", 'F': "'a set set", 'l': "'a set ⇒ real", 'R': "'a set set", 'X': "'a set"},
      'prop': 'is_measure E k ⟶ is_measure F l ⟶ (∀A. A ∈ R ⟶ A ∈ E ∧ A ∈ F ∧ k A = l A) ⟶ extend_fdu R X ⟶ X ∈ E ∧ X ∈ F ∧ k X = l X'}),
    ('extend_meas_fdu', {'name': 'extend_meas_agree_union',
      'ty': 'thm',
      'vars': {'E': "'a set set", 'k': "'a set ⇒ real", 'F': "'a set set", 'l': "'a set ⇒ real", 'R': "'a set set", 'S': "nat ⇒ 'a set", 'b': 'real'},
      'prop': 'is_semiring R ⟶ is_measure E k ⟶ is_measure F l ⟶ (∀A. A ∈ R ⟶ A ∈ E ∧ A ∈ F ∧ k A = l A) ⟶ (∀n. S n ∈ R) ⟶ (∀m. psum (λi. k (S i)) m ≤ b) ⟶ {w. ∃n. w ∈ S n} ∈ E ∧ {w. ∃n. w ∈ S n} ∈ F ∧ k ({w. ∃n. w ∈ S n}) = l ({w. ∃n. w ∈ S n})'}),
    ('extend_meas_agree_union', {'name': 'extend_unique_le',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'E': "'a set set", 'k': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_premeasure R p ⟶ is_measure E k ⟶ (∀B. B ∈ R ⟶ B ∈ E ∧ k B = p B) ⟶ A ∈ E ⟶ A ∈ outer_sets R p ⟶ k A ≤ outer_value R p A'}),
    ('extend_unique_le', {'name': 'premeasure_extension_agree',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'E': "'a set set", 'k': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_premeasure R p ⟶ is_measure E k ⟶ (∀B. B ∈ R ⟶ B ∈ E ∧ k B = p B) ⟶ A ∈ E ⟶ A ∈ extension_sets R p ⟶ k A = outer_value R p A'}),
    ('premeasure_extension_agree', {'name': 'premeasure_extension_unique',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'E': "'a set set", 'k': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_premeasure R p ⟶ is_measure E k ⟶ (∀B. B ∈ R ⟶ B ∈ E ∧ k B = p B) ⟶ (∃V. (∀n::nat. V n ∈ R) ∧ (∀w. ∃n. w ∈ V n)) ⟶ (∀M. sigma_algebra M ∧ (∀B. B ∈ R ⟶ B ∈ M) ⟶ A ∈ M) ⟶ (A ∈ E ⟷ A ∈ extension_sets R p) ∧ (A ∈ E ⟶ k A = outer_value R p A)'}),
    ('premeasure_extension_unique', {'name': 'extend_half_any',
      'ty': 'thm',
      'vars': {'x': 'real', 'y': 'real'},
      'prop': '{t. x < t ∧ t ≤ y} ∈ half_open_sets'}),
    ('extend_half_any', {'name': 'extend_half_elim',
      'ty': 'thm',
      'vars': {'A': 'real set'},
      'prop': 'A ∈ half_open_sets ⟶ (∃c. ∃d. c ≤ d ∧ A = {t. c < t ∧ t ≤ d})'}),
    ('extend_half_elim', {'name': 'extend_half_same',
      'ty': 'thm',
      'vars': {'a0': 'real', 'b0': 'real', 'c0': 'real', 'd0': 'real'},
      'prop': 'a0 < b0 ⟶ c0 ≤ d0 ⟶ {t. a0 < t ∧ t ≤ b0} = {t. c0 < t ∧ t ≤ d0} ⟶ a0 = c0 ∧ b0 = d0'}),
    ('extend_half_same', {'name': 'extend_stieltjes_value',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'x': 'real', 'y': 'real'},
      'prop': 'x ≤ y ⟶ stieltjes_value F ({t. x < t ∧ t ≤ y}) = F y - F x'}),
    ('extend_stieltjes_value', {'name': 'extend_half_inter',
      'ty': 'thm',
      'vars': {'a0': 'real', 'b0': 'real', 'c0': 'real', 'd0': 'real'},
      'prop': '{t. a0 < t ∧ t ≤ b0} ∩ {t. c0 < t ∧ t ≤ d0} = {t. max a0 c0 < t ∧ t ≤ min b0 d0}'}),
    ('extend_half_inter', {'name': 'extend_half_semiring',
      'ty': 'thm',
      'vars': {},
      'prop': 'is_semiring half_open_sets'}),
    ('extend_half_semiring', {'name': 'extend_geom',
      'ty': 'thm',
      'vars': {'n': 'nat'},
      'prop': 'psum (λi. (1 / 2) ^ (i + 1)) n = 1 - (1 / 2) ^ n'}),
    ('extend_geom', {'name': 'extend_int_sum',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'l': 'nat ⇒ real', 'r': 'nat ⇒ real', 'n': 'nat', 'x': 'real', 'y': 'real'},
      'prop': '(∀u. ∀v. u ≤ v ⟶ F u ≤ F v) ∧ x ≤ y ∧ (∀i. l i ≤ r i) ∧ (∀i. i < n ∧ l i < r i ⟶ x ≤ l i ∧ r i ≤ y) ∧ (∀i. ∀j. ∀t. i < n ∧ j < n ∧ l i < t ∧ t ≤ r i ∧ l j < t ∧ t ≤ r j ⟶ i = j) ⟶ psum (λi. F (r i) - F (l i)) n ≤ F y - F x'}),
    ('extend_int_sum', {'name': 'extend_psum_len',
      'ty': 'thm',
      'vars': {'v': 'nat ⇒ real', 'n': 'nat', 'k': 'nat'},
      'prop': '(∀i. 0 ≤ v i) ⟶ psum v n ≤ psum v (n + k)'}),
    ('extend_psum_len', {'name': 'extend_int_cover',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'l': 'nat ⇒ real', 'r': 'nat ⇒ real', 'x': 'real', 'y': 'real', 'B': 'real'},
      'prop': '(∀u. ∀v. u ≤ v ⟶ F u ≤ F v) ⟶ x ≤ y ⟶ (∀i. l i ≤ r i) ⟶ (∀t. x ≤ t ∧ t ≤ y ⟶ (∃i. l i < t ∧ t < r i)) ⟶ (∀n. psum (λi. F (r i) - F (l i)) n ≤ B) ⟶ F y - F x ≤ B'}),
    ('extend_int_cover', {'name': 'extend_stieltjes_parts',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real'},
      'prop': 'stieltjes_function F ⟶ (∀u. ∀v. u ≤ v ⟶ F u ≤ F v) ∧ (∀x. ∀e. 0 < e ⟶ (∃d. 0 < d ∧ (∀y. x < y ∧ y < x + d ⟶ F y < F x + e)))'}),
    ('extend_stieltjes_parts', {'name': 'extend_stieltjes_subadd',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'l': 'nat ⇒ real', 'r': 'nat ⇒ real', 'x': 'real', 'y': 'real', 'B': 'real'},
      'prop': 'stieltjes_function F ⟶ x ≤ y ⟶ (∀i. l i ≤ r i) ⟶ (∀t. x < t ∧ t ≤ y ⟶ (∃i. l i < t ∧ t ≤ r i)) ⟶ (∀n. psum (λi. F (r i) - F (l i)) n ≤ B) ⟶ F y - F x ≤ B'}),
    ('extend_stieltjes_subadd', {'name': 'stieltjes_premeasure',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real'},
      'prop': 'stieltjes_function F ⟶ is_premeasure half_open_sets (stieltjes_value F)'}),
    ('stieltjes_premeasure', {'name': 'lebesgue_stieltjes_measure',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real'},
      'prop': 'stieltjes_function F ⟶ is_measure (extension_sets half_open_sets (stieltjes_value F)) (outer_value half_open_sets (stieltjes_value F)) ∧ (∀x. ∀y. x ≤ y ⟶ {t. x < t ∧ t ≤ y} ∈ extension_sets half_open_sets (stieltjes_value F) ∧ outer_value half_open_sets (stieltjes_value F) ({t. x < t ∧ t ≤ y}) = F y - F x)'}),
    ('lebesgue_stieltjes_measure', {'name': 'is_measure_within',
      'ty': 'thm',
      'vars': {'D': "'a set set", 'm': "'a set ⇒ real", 'S': "'a set"},
      'prop': 'is_measure D m ⟶ is_measure (cut_sets D S) (measure_within m S)'}),
    ('is_measure_within', {'name': 'extend_length_function',
      'ty': 'thm',
      'vars': {},
      'prop': 'stieltjes_function (λu. u)'}),
    ('extend_length_function', {'name': 'extend_half_real',
      'ty': 'thm',
      'vars': {'x': 'real', 'y': 'real'},
      'prop': 'x ≤ y ⟶ {t. x < t ∧ t ≤ y} ∈ real_measurable_sets ∧ real_measure ({t. x < t ∧ t ≤ y}) = y - x'}),
    ('extend_half_real', {'name': 'extend_hull',
      'ty': 'thm',
      'vars': {'R': "'a set set", 'p': "'a set ⇒ real", 'A': "'a set"},
      'prop': 'is_premeasure R p ⟶ A ∈ extension_sets R p ⟶ (∃G. (∀M. sigma_algebra M ∧ (∀B. B ∈ R ⟶ B ∈ M) ⟶ G ∈ M) ∧ G ∈ extension_sets R p ∧ (∀w. w ∈ A ⟶ w ∈ G) ∧ outer_value R p G = outer_value R p A)'}),
    ('extend_hull', {'name': 'extend_length_agrees',
      'ty': 'thm',
      'vars': {'B': 'real set'},
      'prop': 'B ∈ half_open_sets ⟶ B ∈ real_measurable_sets ∧ real_measure B = stieltjes_value (λu. u) B'}),
    ('extend_length_agrees', {'name': 'lebesgue_stieltjes_length_generated',
      'ty': 'thm',
      'vars': {'A': 'real set'},
      'prop': '(∀M. sigma_algebra M ∧ (∀B. B ∈ half_open_sets ⟶ B ∈ M) ⟶ A ∈ M) ⟶ (A ∈ real_measurable_sets ⟷ A ∈ extension_sets half_open_sets (stieltjes_value (λu. u))) ∧ (A ∈ real_measurable_sets ⟶ real_measure A = outer_value half_open_sets (stieltjes_value (λu. u)) A)'}),
    ('lebesgue_stieltjes_length_generated', {'name': 'lebesgue_stieltjes_length',
      'ty': 'thm',
      'vars': {'A': 'real set'},
      'prop': 'A ∈ extension_sets half_open_sets (stieltjes_value (λu. u)) ⟶ A ∈ real_measurable_sets ∧ real_measure A = outer_value half_open_sets (stieltjes_value (λu. u)) A'}),
    ('lebesgue_stieltjes_length', {'name': 'extend_point_cover',
      'ty': 'thm',
      'vars': {'t': 'real', 'x': 'real', 'n': 'nat'},
      'prop': 'x - 1 < t ∧ t ≤ x - (1 / 2) ^ n ⟶ (∃k::nat. x - (1 / 2) ^ k < t ∧ t ≤ x - (1 / 2) ^ (k + 1))'}),
    ('extend_point_cover', {'name': 'extend_tele',
      'ty': 'thm',
      'vars': {'v': 'nat ⇒ real', 'n': 'nat'},
      'prop': 'psum (λk. v (k + 1) - v k) n = v n - v 0'}),
    ('extend_tele', {'name': 'extend_stieltjes_point',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'x': 'real'},
      'prop': 'stieltjes_function F ⟶ {x} ∈ extension_sets half_open_sets (stieltjes_value F) ∧ outer_value half_open_sets (stieltjes_value F) ({x}) = F x - sup ({v. ∃t. t < x ∧ v = F t})'}),
    ('extend_stieltjes_point', {'name': 'lebesgue_stieltjes_closed_interval',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'a': 'real', 'b': 'real'},
      'prop': 'stieltjes_function F ⟶ a ≤ b ⟶ {t. a ≤ t ∧ t ≤ b} ∈ extension_sets half_open_sets (stieltjes_value F) ∧ outer_value half_open_sets (stieltjes_value F) ({t. a ≤ t ∧ t ≤ b}) = F b - sup ({v. ∃t. t < a ∧ v = F t})'}),
    ('lebesgue_stieltjes_closed_interval', {'name': 'lebesgue_stieltjes_open_interval',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'a': 'real', 'b': 'real'},
      'prop': 'stieltjes_function F ⟶ a < b ⟶ {t. a < t ∧ t < b} ∈ extension_sets half_open_sets (stieltjes_value F) ∧ outer_value half_open_sets (stieltjes_value F) ({t. a < t ∧ t < b}) = sup ({v. ∃t. t < b ∧ v = F t}) - F a'}),
    ('lebesgue_stieltjes_open_interval', {'name': 'lebesgue_stieltjes_closed_open_interval',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'a': 'real', 'b': 'real'},
      'prop': 'stieltjes_function F ⟶ a ≤ b ⟶ {t. a ≤ t ∧ t < b} ∈ extension_sets half_open_sets (stieltjes_value F) ∧ outer_value half_open_sets (stieltjes_value F) ({t. a ≤ t ∧ t < b}) = sup ({v. ∃t. t < b ∧ v = F t}) - sup ({v. ∃t. t < a ∧ v = F t})'}),
    ('lebesgue_stieltjes_closed_open_interval', {'name': 'lebesgue_stieltjes_borel',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'A': 'real set'},
      'prop': 'stieltjes_function F ⟶ A ∈ borel_reals ⟶ A ∈ measurable_sets (extension_sets half_open_sets (stieltjes_value F))'}),
    ('lebesgue_stieltjes_borel', {'name': 'extend_point_cover_right',
      'ty': 'thm',
      'vars': {'t': 'real', 'x': 'real', 'n': 'nat'},
      'prop': 'x + (1 / 2) ^ n < t ∧ t ≤ x + 1 ⟶ (∃k::nat. x + (1 / 2) ^ (k + 1) < t ∧ t ≤ x + (1 / 2) ^ k)'}),
    ('extend_point_cover_right', {'name': 'extend_cdf_split',
      'ty': 'thm',
      'vars': {'D': 'real set set', 'k': 'real set ⇒ real', 'a': 'real', 'b': 'real', 'c': 'real'},
      'prop': 'is_measure D k ⟶ (∀a1. ∀b1. a1 ≤ b1 ⟶ {t. a1 < t ∧ t ≤ b1} ∈ D) ⟶ a ≤ b ⟶ b ≤ c ⟶ k ({t. a < t ∧ t ≤ c}) = k ({t. a < t ∧ t ≤ b}) + k ({t. b < t ∧ t ≤ c})'}),
    ('extend_cdf_split', {'name': 'extend_cdf_increment',
      'ty': 'thm',
      'vars': {'D': 'real set set', 'k': 'real set ⇒ real', 'F': 'real ⇒ real', 'a': 'real', 'b': 'real'},
      'prop': 'is_measure D k ⟶ (∀a1. ∀b1. a1 ≤ b1 ⟶ {t. a1 < t ∧ t ≤ b1} ∈ D) ⟶ (∀u. F u = (if 0 ≤ u then k ({t. 0 < t ∧ t ≤ u}) else -(k ({t. u < t ∧ t ≤ 0})))) ⟶ a ≤ b ⟶ k ({t. a < t ∧ t ≤ b}) = F b - F a'}),
    ('extend_cdf_increment', {'name': 'extend_cdf_stieltjes',
      'ty': 'thm',
      'vars': {'D': 'real set set', 'k': 'real set ⇒ real', 'F': 'real ⇒ real'},
      'prop': 'is_measure D k ⟶ (∀a. ∀b. a ≤ b ⟶ {t. a < t ∧ t ≤ b} ∈ D) ⟶ (∀u. F u = (if 0 ≤ u then k ({t. 0 < t ∧ t ≤ u}) else -(k ({t. u < t ∧ t ≤ 0})))) ⟶ stieltjes_function F'}),
    ('extend_cdf_stieltjes', {'name': 'lebesgue_stieltjes_converse',
      'ty': 'thm',
      'vars': {'D': 'real set set', 'k': 'real set ⇒ real'},
      'prop': 'is_measure D k ⟶ (∀a. ∀b. a ≤ b ⟶ {t. a < t ∧ t ≤ b} ∈ D) ⟶ (∃F. stieltjes_function F ∧ (∀a. ∀b. a ≤ b ⟶ k ({t. a < t ∧ t ≤ b}) = F b - F a) ∧ (∀A. (∀M. sigma_algebra M ∧ (∀B. B ∈ half_open_sets ⟶ B ∈ M) ⟶ A ∈ M) ⟶ (A ∈ D ⟷ A ∈ extension_sets half_open_sets (stieltjes_value F)) ∧ (A ∈ D ⟶ k A = outer_value half_open_sets (stieltjes_value F) A)))'}),
    ('lebesgue_stieltjes_converse', {'name': 'extend_stieltjes_shift',
      'ty': 'thm',
      'vars': {'F': 'real ⇒ real', 'G': 'real ⇒ real', 'c': 'real'},
      'prop': 'stieltjes_function F ⟶ (∀x. G x = F x + c) ⟶ stieltjes_function G'}),
    ('extend_stieltjes_shift', {'name': 'lebesgue_stieltjes_distribution',
      'ty': 'thm',
      'vars': {'D': 'real set set', 'k': 'real set ⇒ real', 'G': 'real ⇒ real'},
      'prop': 'is_measure D k ⟶ {w. true} ∈ D ⟶ k ({w. true}) = 1 ⟶ (∀c. {t. t ≤ c} ∈ D) ⟶ (∀c. G c = k ({t. t ≤ c})) ⟶ stieltjes_function G ∧ (∀a. ∀b. a ≤ b ⟶ k ({t. a < t ∧ t ≤ b}) = G b - G a)'}),
]
