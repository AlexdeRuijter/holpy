# ruff: noqa
"""Proofs of ``martingale_limits``: Redig, Martingales in Discrete Time, sections 8 and 9.

Everything is for a probability ``P`` on ``M``."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof.library import real_inverse
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
SET = TConst('set', TVar('a'))
register_domain('msets')(lambda _c, _e: Domain(SET))
register_domain('mfuns')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('mcoeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('msetseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('mclasses')(lambda _c, _e: Domain(TConst('set', SET)))
register_domain('mprocs')(lambda _c, _e: Domain(TFun(NatType, TFun(TVar('a'), RealType))))


# ---------------------------------------------------------------- the past of a sequence

@theorem(theory='martingale_limits')
def mlim_cylinder(Y: Fn[nat, a, real], A: Fn[nat, Set[a]], n: nat):
    h = given(all(implies(i < n, event_of(Y(i), A(i))) for i in nat))
    show({w for w in a if all(implies(i < n, w in A(i)) for i in nat)} in mlim_cylinders(Y, n))
    for w in a:
        m: (w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) = L.member_collect
    ex: all(implies(i < n, event_of(Y(i), A(i))) for i in nat) and all((w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in A(i)) for i in nat) for w in a) = by(auto, h, m)
    e: any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs) = by(ex, witness=A)
    c: ({w for w in a if all(implies(i < n, w in A(i)) for i in nat)} in {S for S in msets if any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs)}) == any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in {w for w in a if all(implies(i < n, w in A(i)) for i in nat)}) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs) = L.member_collect
    d: mlim_cylinders(Y, n) == {S for S in msets if any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs)} = L.mlim_cylinders_def
    return by(d, c, e)


@theorem(theory='martingale_limits')
def mlim_cylinders_member(Y: Fn[nat, a, real], S: Set[a], n: nat):
    "What a cylinder set is."
    h = given(S in mlim_cylinders(Y, n))
    show(any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs))
    c: (S in {T for T in msets if any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in T) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs)}) == any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs) = L.member_collect
    d: mlim_cylinders(Y, n) == {T for T in msets if any(all(implies(i < n, event_of(Y(i), B(i))) for i in nat) and all((w in T) == all(implies(i < n, w in B(i)) for i in nat) for w in a) for B in msetseqs)} = L.mlim_cylinders_def
    return by(d, c, h)


@theorem(theory='martingale_limits')
def mlim_event_in(M: Set[Set[a]], X: Fn[a, real], A: Set[a]):
    "An event of a variable of M is in M."
    s, rx, e = given(sigma_algebra(M), random_var(M, X), event_of(X, A))
    show(A in M)
    d: all(implies(sigma_algebra(C), implies(random_var(C, X), A in C)) for C in mclasses) = by(L.event_of_def, e)
    return by(d, s, rx)


@theorem(theory='martingale_limits')
def mlim_cylinder_in(M: Set[Set[a]], Y: Fn[nat, a, real], S: Set[a], n: nat):
    "A cylinder set is an event."
    s, ry, h = given(sigma_algebra(M), all(random_var(M, Y(i)) for i in nat), S in mlim_cylinders(Y, n))
    show(S in M)
    B, hB = choose(L.mlim_cylinders_member(h))
    ev: all(implies(i < n, event_of(Y(i), B(i))) for i in nat) = L.conjD1(hB)
    iff_: all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) = L.conjD2(hB)
    for i in nat:
        if i < n:
            o: i < n
            e1: event_of(Y(i), B(i)) = by(ev, o)
            ri: random_var(M, Y(i)) = ry
            bm: B(i) in M = L.mlim_event_in(s, ri, e1)
            bw: {w for w in a if w in B(i)} in M = L.event_member(bm)
            for w in a:
                j: (w in B(i)) == implies(i < n, w in B(i)) = auto
            r: {w for w in a if implies(i < n, w in B(i))} in M = L.event_same(bw, j)
        else:
            o: ~(i < n)
            cn: {w for w in a if True} in M = L.event_const(s)
            for w in a:
                j2: True == implies(i < n, w in B(i)) = auto
            r: {w for w in a if implies(i < n, w in B(i))} in M = L.event_same(cn, j2)
        r: {w for w in a if implies(i < n, w in B(i))} in M = auto
    al: {w for w in a if all(implies(i < n, w in B(i)) for i in nat)} in M = L.event_all(s, r)
    for w in a:
        k1: (w in {w for w in a if all(implies(i < n, w in B(i)) for i in nat)}) == all(implies(i < n, w in B(i)) for i in nat) = L.member_collect
        k2: (w in S) == all(implies(i < n, w in B(i)) for i in nat) = iff_
        k3: (w in {w for w in a if all(implies(i < n, w in B(i)) for i in nat)}) == (w in S) = by(auto, k1, k2)
    return L.event_eq(al, k3)


@theorem(theory='martingale_limits')
def mlim_cylinders_step(Y: Fn[nat, a, real], S: Set[a], n: nat):
    "A cylinder set of length n is one of length n + 1."
    h = given(S in mlim_cylinders(Y, n))
    show(S in mlim_cylinders(Y, Suc(n)))
    B, hB = choose(L.mlim_cylinders_member(h))
    ev: all(implies(i < n, event_of(Y(i), B(i))) for i in nat) = L.conjD1(hB)
    iff_: all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) = L.conjD2(hB)
    for w in a:
        u1: (w in {w for w in a if True}) == True = L.member_collect
        ut: w in {w for w in a if True} = by(auto, u1)
    for i in nat:
        if i < Suc(n):
            l: i < Suc(n)
            if i < n:
                o: i < n
                v: (B(i) if i < n else {w for w in a if True}) == B(i) = L.if_P(o)
                e1: event_of(Y(i), B(i)) = by(ev, o)
                r: event_of(Y(i), B(i) if i < n else {w for w in a if True}) = by(v, e1)
            else:
                o: ~(i < n)
                v: (B(i) if i < n else {w for w in a if True}) == {w for w in a if True} = L.if_not_P(o)
                z: any(all((w in {w for w in a if True}) == (Y(i, w) <= c) for w in a) for c in real) or all(w in {w for w in a if True} for w in a) = by(auto, ut)
                e1: event_of(Y(i), {w for w in a if True}) = L.event_of_base(z)
                r: event_of(Y(i), B(i) if i < n else {w for w in a if True}) = by(v, e1)
            r: event_of(Y(i), B(i) if i < n else {w for w in a if True}) = auto
        ev2: implies(i < Suc(n), event_of(Y(i), B(i) if i < n else {w for w in a if True})) = auto
    for w in a:
        iw: (w in S) == all(implies(i < n, w in B(i)) for i in nat) = iff_
        utw: w in {w for w in a if True} = ut
        if w in S:
            y: w in S
            al: all(implies(i < n, w in B(i)) for i in nat) = by(iw, y)
            for i in nat:
                if i < n:
                    o: i < n
                    v: (B(i) if i < n else {w for w in a if True}) == B(i) = L.if_P(o)
                    z: w in B(i) = by(al, o)
                    q: w in (B(i) if i < n else {w for w in a if True}) = by(v, z)
                else:
                    o: ~(i < n)
                    v: (B(i) if i < n else {w for w in a if True}) == {w for w in a if True} = L.if_not_P(o)
                    q: w in (B(i) if i < n else {w for w in a if True}) = by(v, utw)
                q2: implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) = auto
        if all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat):
            y: all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat)
            for i in nat:
                if i < n:
                    o: i < n
                    o2: i < Suc(n) = linarith(o)
                    v: (B(i) if i < n else {w for w in a if True}) == B(i) = L.if_P(o)
                    z: w in (B(i) if i < n else {w for w in a if True}) = by(y, o2)
                    z2: w in B(i) = by(v, z)
                z3: implies(i < n, w in B(i)) = auto
            back: w in S = by(iw, z3)
        both: (w in S) == all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat) = L.iffI
    cy: {w for w in a if all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat)} in mlim_cylinders(Y, Suc(n)) = L.mlim_cylinder(ev2, Y=Y, A=lambda i: B(i) if i < n else {w for w in a if True}, n=Suc(n))
    for w in a:
        m: (w in {w for w in a if all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat)}) == all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat) = L.member_collect
        same: (w in {w for w in a if all(implies(i < Suc(n), w in (B(i) if i < n else {w for w in a if True})) for i in nat)}) == (w in S) = by(m, both(w))
    return L.event_eq(cy, same)


@theorem(theory='martingale_limits')
def mlim_past_sigma(Y: Fn[nat, a, real], n: nat):
    show(sigma_algebra(mlim_past(Y, n)))
    g: sigma_algebra(generated(mlim_cylinders(Y, n))) = L.generated_sigma
    d: mlim_past(Y, n) == generated(mlim_cylinders(Y, n)) = L.mlim_past_def
    return by(d, g)


@theorem(theory='martingale_limits')
def mlim_past_member(Y: Fn[nat, a, real], S: Set[a], n: nat):
    h = given(S in mlim_cylinders(Y, n))
    show(S in mlim_past(Y, n))
    g: S in generated(mlim_cylinders(Y, n)) = L.generated_member(h)
    d: mlim_past(Y, n) == generated(mlim_cylinders(Y, n)) = L.mlim_past_def
    return by(d, g)


@theorem(theory='martingale_limits')
def mlim_past_least(Y: Fn[nat, a, real], F: Set[Set[a]], S: Set[a], n: nat):
    "The past lies in every sigma algebra that holds the cylinder sets."
    s, c, h = given(sigma_algebra(F), all(implies(B in mlim_cylinders(Y, n), B in F) for B in msets), S in mlim_past(Y, n))
    show(S in F)
    d: mlim_past(Y, n) == generated(mlim_cylinders(Y, n)) = L.mlim_past_def
    g: S in generated(mlim_cylinders(Y, n)) = by(d, h)
    return L.generated_least(s, c, g)


@theorem(theory='martingale_limits')
def mlim_past_in(M: Set[Set[a]], Y: Fn[nat, a, real], S: Set[a], n: nat):
    s, ry, h = given(sigma_algebra(M), all(random_var(M, Y(i)) for i in nat), S in mlim_past(Y, n))
    show(S in M)
    for B in msets:
        if B in mlim_cylinders(Y, n):
            hb: B in mlim_cylinders(Y, n)
            r: B in M = L.mlim_cylinder_in(s, ry, hb)
        c: implies(B in mlim_cylinders(Y, n), B in M) = auto
    return L.mlim_past_least(s, c, h)


@theorem(theory='martingale_limits')
def mlim_past_up(Y: Fn[nat, a, real], S: Set[a], n: nat):
    h = given(S in mlim_past(Y, n))
    show(S in mlim_past(Y, Suc(n)))
    s: sigma_algebra(mlim_past(Y, Suc(n))) = L.mlim_past_sigma
    for B in msets:
        if B in mlim_cylinders(Y, n):
            hb: B in mlim_cylinders(Y, n)
            r: B in mlim_past(Y, Suc(n)) = L.mlim_past_member(L.mlim_cylinders_step(hb))
        c: implies(B in mlim_cylinders(Y, n), B in mlim_past(Y, Suc(n))) = auto
    return L.mlim_past_least(s, c, h)


@theorem(theory='martingale_limits')
def mlim_past_rv(Y: Fn[nat, a, real], k: nat, n: nat):
    "The first n variables are variables of the past at time n."
    l = given(k < n)
    show(random_var(mlim_past(Y, n), Y(k)))
    for w in a:
        u1: (w in {w for w in a if True}) == True = L.member_collect
        ut: w in {w for w in a if True} = by(auto, u1)
    for c in real:
        for w in a:
            m1: (w in {w for w in a if Y(k, w) <= c}) == (Y(k, w) <= c) = L.member_collect
        for i in nat:
            if i == k:
                e: i == k
                v: ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) == {w for w in a if Y(k, w) <= c} = L.if_P(e)
                for w in a:
                    mw: (w in {w for w in a if Y(k, w) <= c}) == (Y(k, w) <= c) = m1
                    j: (w in {w for w in a if Y(k, w) <= c}) == (Y(i, w) <= c) = by(auto, mw, e)
                z1: any(all((w in {w for w in a if Y(k, w) <= c}) == (Y(i, w) <= d) for w in a) for d in real) = by(j, witness=c)
                z: any(all((w in {w for w in a if Y(k, w) <= c}) == (Y(i, w) <= d) for w in a) for d in real) or all(w in {w for w in a if Y(k, w) <= c} for w in a) = by(auto, z1)
                r0: event_of(Y(i), {w for w in a if Y(k, w) <= c}) = L.event_of_base(z)
                r: event_of(Y(i), {w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) = by(v, r0)
            else:
                e: ~(i == k)
                v: ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) == {w for w in a if True} = L.if_not_P(e)
                z: any(all((w in {w for w in a if True}) == (Y(i, w) <= d) for w in a) for d in real) or all(w in {w for w in a if True} for w in a) = by(auto, ut)
                r0: event_of(Y(i), {w for w in a if True}) = L.event_of_base(z)
                r: event_of(Y(i), {w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) = by(v, r0)
            ev: implies(i < n, event_of(Y(i), {w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) = auto
        cy: {w for w in a if all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat)} in mlim_cylinders(Y, n) = L.mlim_cylinder(ev, Y=Y, A=lambda i: {w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}, n=n)
        for w in a:
            mw2: (w in {w for w in a if Y(k, w) <= c}) == (Y(k, w) <= c) = m1
            utw: w in {w for w in a if True} = ut
            if Y(k, w) <= c:
                y: Y(k, w) <= c
                y1: w in {w for w in a if Y(k, w) <= c} = by(mw2, y)
                for i in nat:
                    if i == k:
                        e: i == k
                        v: ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) == {w for w in a if Y(k, w) <= c} = L.if_P(e)
                        q: w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) = by(v, y1)
                    else:
                        e: ~(i == k)
                        v: ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) == {w for w in a if True} = L.if_not_P(e)
                        q: w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True}) = by(v, utw)
                    fw: implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) = auto
            if all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat):
                y: all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat)
                y2: w in ({w for w in a if Y(k, w) <= c} if k == k else {w for w in a if True}) = by(y, l)
                rk: k == k = L.eq_refl
                v: ({w for w in a if Y(k, w) <= c} if k == k else {w for w in a if True}) == {w for w in a if Y(k, w) <= c} = L.if_P(rk)
                y3: w in {w for w in a if Y(k, w) <= c} = by(v, y2)
                bw: Y(k, w) <= c = by(mw2, y3)
            m2: (w in {w for w in a if all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat)}) == all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat) = L.member_collect
            f: all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat) == (Y(k, w) <= c) = L.iffI
            same: (w in {w for w in a if all(implies(i < n, w in ({w for w in a if Y(k, w) <= c} if i == k else {w for w in a if True})) for i in nat)}) == (w in {w for w in a if Y(k, w) <= c}) = by(m2, f, mw2)
        cy2: {w for w in a if Y(k, w) <= c} in mlim_cylinders(Y, n) = L.event_eq(cy, same)
        fin: {w for w in a if Y(k, w) <= c} in mlim_past(Y, n) = L.mlim_past_member(cy2)
    d = L.random_var_def(mlim_past(Y, n), Y(k))
    return by(d, fin)


@theorem(theory='martingale_limits')
def mlim_filtration(M: Set[Set[a]], Y: Fn[nat, a, real]):
    "The sigma algebras of the past form a filtration."
    s, ry = given(sigma_algebra(M), all(random_var(M, Y(i)) for i in nat))
    show(filtration(M, mlim_past(Y)))
    for n in nat:
        f1: sigma_algebra(mlim_past(Y, n)) = L.mlim_past_sigma
    for n in nat:
        for A in msets:
            if A in mlim_past(Y, n):
                h: A in mlim_past(Y, n)
                am: A in M = L.mlim_past_in(s, ry, h)
            f2: implies(A in mlim_past(Y, n), A in M) = auto
            if A in mlim_past(Y, n):
                h: A in mlim_past(Y, n)
                up: A in mlim_past(Y, Suc(n)) = L.mlim_past_up(h)
            f3: implies(A in mlim_past(Y, n), A in mlim_past(Y, Suc(n))) = auto
    d = L.filtration_def(M, mlim_past(Y))
    return by(auto, d, s, f1, f2, f3)


# ---------------------------------------------------------------- independence


@theorem(theory='martingale_limits')
def mlim_indep_class(M: Set[Set[a]], P: Fn[Set[a], real], G: Set[Set[a]], E: Set[a], A: Set[a]):
    "Independence of an event passes from a class closed under intersection to the sigma algebra it generates."
    hp, em, g0, gi, gk, gen = given(prob_space(M, P), E in M, Set[a].univ in G,
        all(all(implies(S in G and T in G, {w for w in a if w in S and w in T} in G) for T in msets) for S in msets),
        all(implies(S in G, S in M and P({w for w in a if w in S and w in E}) == P(S) * P(E)) for S in msets),
        all(implies(sigma_algebra(C), implies(all(implies(S in G, S in C) for S in msets), A in C)) for C in mclasses))
    show(A in M and P({w for w in a if w in A and w in E}) == P(A) * P(E))
    sg = L.prob_space_sigma(hp)
    w0: {w for w in a if w in E} in M = L.event_member(em)

    def KK(S: Set[a]):
        return S in M and P({w for w in a if w in S and w in E}) == P(S) * P(E)

    for S in msets:
        km: (S in {S for S in msets if KK(S)}) == KK(S) = L.member_collect
        if S in G:
            h0: S in G
            k1: KK(S) = by(gk, h0)
            k2: S in {S for S in msets if KK(S)} = by(km, k1)
        gs: implies(S in G, S in {S for S in msets if KK(S)}) = auto
    f0: {w for w in a if False} in M = L.event_const(sg)
    for w in a:
        m1: (w in {w for w in a if False}) == False = L.member_collect
        n1: ~(w in {w for w in a if False}) = by(auto, m1)
    for w in a:
        m1: (w in {w for w in a if False}) == False = L.member_collect
        m2: (w in {w for w in a if w in {w for w in a if False} and w in E}) == (w in {w for w in a if False} and w in E) = L.member_collect
        n2: ~(w in {w for w in a if w in {w for w in a if False} and w in E}) = by(auto, m1, m2)
    z1: P({w for w in a if False}) == 0 = L.prob_none(hp, n1)
    z2: P({w for w in a if w in {w for w in a if False} and w in E}) == 0 = L.prob_none(hp, n2)
    z3: P({w for w in a if False}) * P(E) == 0 * P(E) == 0 = by(z1, ring)
    z4: P({w for w in a if w in {w for w in a if False} and w in E}) == P({w for w in a if False}) * P(E) = linarith(z2, z3)
    kk0 = L.conjI(f0, z4)
    kz: {w for w in a if False} in {S for S in msets if KK(S)} = by(auto, km({w for w in a if False}), kk0)
    for S in msets:
        if S in {S for S in msets if KK(S)}:
            s0: S in {S for S in msets if KK(S)}
            s1: KK(S) = by(auto, km(S), s0)
            s2 = L.conjD1(s1)
            s3 = L.conjD2(s1)
            n1: {w for w in a if ~(w in S)} in M = L.event_not(sg, L.event_member(s2))
            q1: P({w for w in a if ~(w in S)}) == 1 - P(S) = L.prob_compl(hp, s2)
            q2: P(E) == P({w for w in a if w in E and w in S}) + P({w for w in a if w in E and ~(w in S)}) = L.prob_split(hp, em, s2)
            for w in a:
                m1: (w in {w for w in a if w in E and w in S}) == (w in E and w in S) = L.member_collect
                m2: (w in {w for w in a if w in S and w in E}) == (w in S and w in E) = L.member_collect
                i1: (w in {w for w in a if w in E and w in S}) == (w in {w for w in a if w in S and w in E}) = by(auto, m1, m2)
            q3: P({w for w in a if w in E and w in S}) == P({w for w in a if w in S and w in E}) = L.prob_same(i1)
            for w in a:
                m1: (w in {w for w in a if w in E and ~(w in S)}) == (w in E and ~(w in S)) = L.member_collect
                m2: (w in {w for w in a if ~(w in S)}) == ~(w in S) = L.member_collect
                m3: (w in {w for w in a if w in {w for w in a if ~(w in S)} and w in E}) == (w in {w for w in a if ~(w in S)} and w in E) = L.member_collect
                i2: (w in {w for w in a if w in E and ~(w in S)}) == (w in {w for w in a if w in {w for w in a if ~(w in S)} and w in E}) = by(auto, m1, m2, m3)
            q4: P({w for w in a if w in E and ~(w in S)}) == P({w for w in a if w in {w for w in a if ~(w in S)} and w in E}) = L.prob_same(i2)
            q5: P({w for w in a if ~(w in S)}) * P(E) == (1 - P(S)) * P(E) == P(E) - P(S) * P(E) = by(q1, ring)
            q6: P({w for w in a if w in {w for w in a if ~(w in S)} and w in E}) == P({w for w in a if ~(w in S)}) * P(E) = linarith(q2, q3, q4, q5, s3)
            k = L.conjI(n1, q6)
            kn: {w for w in a if ~(w in S)} in {S for S in msets if KK(S)} = by(auto, km({w for w in a if ~(w in S)}), k)
        kc: implies(S in {S for S in msets if KK(S)}, {w for w in a if ~(w in S)} in {S for S in msets if KK(S)}) = auto
    for S in msetseqs:
        if all(S(n) in {S for S in msets if KK(S)} for n in nat) and all(all(all(implies(w in S(m) and w in S(n), m == n) for w in a) for n in nat) for m in nat):
            u0: all(S(n) in {S for S in msets if KK(S)} for n in nat) and all(all(all(implies(w in S(m) and w in S(n), m == n) for w in a) for n in nat) for m in nat)
            u1 = L.conjD1(u0)
            u2 = L.conjD2(u0)
            for n in nat:
                s0: S(n) in {S for S in msets if KK(S)} = u1
                s1: KK(S(n)) = by(auto, km(S(n)), s0)
                s2: S(n) in M = L.conjD1(s1)
            for n in nat:
                s0: S(n) in {S for S in msets if KK(S)} = u1
                s1: KK(S(n)) = by(auto, km(S(n)), s0)
                s3: P({w for w in a if w in S(n) and w in E}) == P(S(n)) * P(E) = L.conjD2(s1)
            for n in nat:
                sn: S(n) in M = s2
                s4: {w for w in a if w in S(n) and w in E} in M = L.event_and(sg, L.event_member(sn), w0)
            for n in nat:
                sn: S(n) in M = s2
                s5: {w for w in a if w in S(n)} in M = L.event_member(sn)
            um: {w for w in a if any(w in S(n) for n in nat)} in M = L.event_ex(sg, s5)
            for m in nat:
                for n in nat:
                    for w in a:
                        if w in S(m):
                            y1: w in S(m)
                            if w in S(n):
                                y2: w in S(n)
                                y3 = L.conjI(y1, y2)
                                d1: m == n = by(u2, y3)
                        d1: implies(w in S(m), implies(w in S(n), m == n)) = auto
            for m in nat:
                for n in nat:
                    for w in a:
                        m1: (w in {w for w in a if w in S(m) and w in E}) == (w in S(m) and w in E) = L.member_collect
                        m2: (w in {w for w in a if w in S(n) and w in E}) == (w in S(n) and w in E) = L.member_collect
                        if w in {w for w in a if w in S(m) and w in E}:
                            y1: w in {w for w in a if w in S(m) and w in E}
                            if w in {w for w in a if w in S(n) and w in E}:
                                y2: w in {w for w in a if w in S(n) and w in E}
                                y3: w in S(m) and w in S(n) = by(auto, m1, m2, y1, y2)
                                d2: m == n = by(u2, y3)
                        d2: implies(w in {w for w in a if w in S(m) and w in E}, implies(w in {w for w in a if w in S(n) and w in E}, m == n)) = auto
            for w in a:
                c1: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
            for w in a:
                c2: (w in {w for w in a if any(w in S(n) for n in nat)}) == any(w in S(n) for n in nat) = L.member_collect
                c3: (w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E}) == (w in {w for w in a if any(w in S(n) for n in nat)} and w in E) = L.member_collect
                for n in nat:
                    c4: (w in {w for w in a if w in S(n) and w in E}) == (w in S(n) and w in E) = L.member_collect
                if w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E}:
                    y: w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E}
                    y1: any(w in S(n) for n in nat) = by(auto, c2, c3, y)
                    y2: w in E = by(auto, c3, y)
                    n, y3 = choose(y1)
                    y4: w in {w for w in a if w in S(n) and w in E} = by(auto, c4(n), y3, y2)
                    y5: any(w in {w for w in a if w in S(n) and w in E} for n in nat) = by(y4, witness=n)
                if any(w in {w for w in a if w in S(n) and w in E} for n in nat):
                    y: any(w in {w for w in a if w in S(n) and w in E} for n in nat)
                    n, y1 = choose(y)
                    y2: w in S(n) = by(auto, c4(n), y1)
                    y3: w in E = by(auto, c4(n), y1)
                    y4: any(w in S(n) for n in nat) = by(y2, witness=n)
                    y6: w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E} = by(auto, c2, c3, y3, y4)
                c5: (w in {w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E}) == any(w in {w for w in a if w in S(n) and w in E} for n in nat) = L.iffI
            l1: seq_lim(psum(lambda n: P(S(n))), P({w for w in a if any(w in S(n) for n in nat)})) = L.prob_countable(hp, s2, d1, c1)
            l2: seq_lim(psum(lambda n: P({w for w in a if w in S(n) and w in E})), P({w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E})) = L.prob_countable(hp, s4, d2, c5)
            l3: seq_lim(lambda k: P(E) * psum(lambda n: P(S(n)), k), P(E) * P({w for w in a if any(w in S(n) for n in nat)})) = L.seq_lim_scale(l1)
            for k in nat:
                for n in nat:
                    if n < k:
                        s6: P({w for w in a if w in S(n) and w in E}) == P(S(n)) * P(E) = s3
                        s7: P(S(n)) * P(E) == P(E) * P(S(n)) = ring
                        s8: P(E) * P(S(n)) == P({w for w in a if w in S(n) and w in E}) = linarith(s6, s7)
                e1: psum(lambda n: P(E) * P(S(n)), k) == P(E) * psum(lambda n: P(S(n)), k) = L.psum_scale
                e2: psum(lambda n: P(E) * P(S(n)), k) == psum(lambda n: P({w for w in a if w in S(n) and w in E}), k) = L.psum_cong(s8)
                e3: P(E) * psum(lambda n: P(S(n)), k) == psum(lambda n: P({w for w in a if w in S(n) and w in E}), k) = linarith(e1, e2)
            l4: seq_lim(psum(lambda n: P({w for w in a if w in S(n) and w in E})), P(E) * P({w for w in a if any(w in S(n) for n in nat)})) = L.seq_lim_same(l3, e3)
            e4: P({w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E}) == P(E) * P({w for w in a if any(w in S(n) for n in nat)}) = L.seq_lim_unique(l2, l4)
            e5: P(E) * P({w for w in a if any(w in S(n) for n in nat)}) == P({w for w in a if any(w in S(n) for n in nat)}) * P(E) = ring
            e6: P({w for w in a if w in {w for w in a if any(w in S(n) for n in nat)} and w in E}) == P({w for w in a if any(w in S(n) for n in nat)}) * P(E) = linarith(e4, e5)
            k = L.conjI(um, e6)
            ku: {w for w in a if any(w in S(n) for n in nat)} in {S for S in msets if KK(S)} = by(auto, km({w for w in a if any(w in S(n) for n in nat)}), k)
        kd: implies(all(S(n) in {S for S in msets if KK(S)} for n in nat) and all(all(all(implies(w in S(m) and w in S(n), m == n) for w in a) for n in nat) for m in nat), {w for w in a if any(w in S(n) for n in nat)} in {S for S in msets if KK(S)}) = auto
    fin: A in {S for S in msets if KK(S)} = L.pi_lambda_sets(g0, gi, gs, kz, kc, kd, gen)
    k = km(A)
    return by(auto, k, fin)


@theorem(theory='martingale_limits')
def mlim_event_inter(X: Fn[a, real], A: Set[a], B: Set[a]):
    "Events of one variable are closed under intersection."
    ha, hb = given(event_of(X, A), event_of(X, B))
    show(event_of(X, {w for w in a if w in A and w in B}))
    da: all(implies(sigma_algebra(C), implies(random_var(C, X), A in C)) for C in mclasses) = by(L.event_of_def, ha)
    db: all(implies(sigma_algebra(C), implies(random_var(C, X), B in C)) for C in mclasses) = by(L.event_of_def, hb)
    for C in mclasses:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if random_var(C, X):
                r: random_var(C, X)
                am: A in C = by(da, s, r)
                bm: B in C = by(db, s, r)
                m: {w for w in a if w in A and w in B} in C = L.event_and(s, L.event_member(am), L.event_member(bm))
            c1: implies(random_var(C, X), {w for w in a if w in A and w in B} in C) = auto
        c2: implies(sigma_algebra(C), implies(random_var(C, X), {w for w in a if w in A and w in B} in C)) = auto
    d = L.event_of_def(X, {w for w in a if w in A and w in B})
    return by(d, c2)


@theorem(theory='martingale_limits')
def mlim_cylinders_inter(Y: Fn[nat, a, real], S: Set[a], T: Set[a], n: nat):
    "Cylinder sets are closed under intersection."
    hs, ht = given(S in mlim_cylinders(Y, n), T in mlim_cylinders(Y, n))
    show({w for w in a if w in S and w in T} in mlim_cylinders(Y, n))
    B, hB = choose(L.mlim_cylinders_member(hs))
    C, hC = choose(L.mlim_cylinders_member(ht))
    ev1: all(implies(i < n, event_of(Y(i), B(i))) for i in nat) = L.conjD1(hB)
    iff1: all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) = L.conjD2(hB)
    ev2: all(implies(i < n, event_of(Y(i), C(i))) for i in nat) = L.conjD1(hC)
    iff2: all((w in T) == all(implies(i < n, w in C(i)) for i in nat) for w in a) = L.conjD2(hC)
    for i in nat:
        if i < n:
            o: i < n
            a1: event_of(Y(i), B(i)) = by(ev1, o)
            a2: event_of(Y(i), C(i)) = by(ev2, o)
            r: event_of(Y(i), {w for w in a if w in B(i) and w in C(i)}) = L.mlim_event_inter(a1, a2)
        ev3: implies(i < n, event_of(Y(i), {w for w in a if w in B(i) and w in C(i)})) = auto
    cy: {w for w in a if all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat)} in mlim_cylinders(Y, n) = L.mlim_cylinder(ev3, Y=Y, A=lambda i: {w for w in a if w in B(i) and w in C(i)}, n=n)
    for w in a:
        m: (w in {w for w in a if all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat)}) == all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat) = L.member_collect
        m2: (w in {w for w in a if w in S and w in T}) == (w in S and w in T) = L.member_collect
        k1: (w in S) == all(implies(i < n, w in B(i)) for i in nat) = iff1
        k2: (w in T) == all(implies(i < n, w in C(i)) for i in nat) = iff2
        for i in nat:
            mm: (w in {w for w in a if w in B(i) and w in C(i)}) == (w in B(i) and w in C(i)) = L.member_collect
        if all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat):
            y: all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat)
            for i in nat:
                if i < n:
                    o: i < n
                    y1: w in {w for w in a if w in B(i) and w in C(i)} = by(y, o)
                    y2: w in B(i) and w in C(i) = by(mm(i), y1)
                p0: implies(i < n, w in B(i) and w in C(i)) = auto
                p1: implies(i < n, w in B(i)) = by(auto, p0)
                p2: implies(i < n, w in C(i)) = by(auto, p0)
            s1: w in S = by(k1, p1)
            t1: w in T = by(k2, p2)
            both: w in S and w in T = L.conjI(s1, t1)
        if w in S and w in T:
            yy: w in S and w in T
            ys: w in S = L.conjD1(yy)
            yt: w in T = L.conjD2(yy)
            b1: all(implies(i < n, w in B(i)) for i in nat) = by(k1, ys)
            c1: all(implies(i < n, w in C(i)) for i in nat) = by(k2, yt)
            for i in nat:
                if i < n:
                    o: i < n
                    y1: w in B(i) = by(b1, o)
                    y2: w in C(i) = by(c1, o)
                    y12: w in B(i) and w in C(i) = L.conjI(y1, y2)
                    y3: w in {w for w in a if w in B(i) and w in C(i)} = by(mm(i), y12)
                q: implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) = auto
        f: all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat) == (w in S and w in T) = L.iffI
        same: (w in {w for w in a if all(implies(i < n, w in {w for w in a if w in B(i) and w in C(i)}) for i in nat)}) == (w in {w for w in a if w in S and w in T}) = by(m, f, m2)
    return L.event_eq(cy, same)


@theorem(theory='martingale_limits')
def mlim_cylinders_univ(Y: Fn[nat, a, real], n: nat):
    show(Set[a].univ in mlim_cylinders(Y, n))
    for w in a:
        u1: (w in {w for w in a if True}) == True = L.member_collect
        ut: w in {w for w in a if True} = by(auto, u1)
    for i in nat:
        z: any(all((w in {w for w in a if True}) == (Y(i, w) <= c) for w in a) for c in real) or all(w in {w for w in a if True} for w in a) = by(auto, ut)
        e1: event_of(Y(i), {w for w in a if True}) = L.event_of_base(z)
        ev: implies(i < n, event_of(Y(i), {w for w in a if True})) = auto
    cy: {w for w in a if all(implies(i < n, w in {w for w in a if True}) for i in nat)} in mlim_cylinders(Y, n) = L.mlim_cylinder(ev, Y=Y, A=lambda i: {w for w in a if True}, n=n)
    for w in a:
        m: (w in {w for w in a if all(implies(i < n, w in {w for w in a if True}) for i in nat)}) == all(implies(i < n, w in {w for w in a if True}) for i in nat) = L.member_collect
        utw: w in {w for w in a if True} = ut
        for i in nat:
            q: implies(i < n, w in {w for w in a if True}) = by(auto, utw)
        iu: w in Set[a].univ = L.member_univ
        same: (w in {w for w in a if all(implies(i < n, w in {w for w in a if True}) for i in nat)}) == (w in Set[a].univ) = by(auto, m, q, iu)
    return L.event_eq(cy, same)


@theorem(theory='martingale_limits')
def mlim_indep_parts(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real]):
    "What independence gives: the probability space and the variables."
    h = given(indep(M, P, Y))
    show(prob_space(M, P) and all(random_var(M, Y(i)) for i in nat))
    d = L.indep_def(h)
    p: prob_space(M, P) = L.conjD1(d)
    r: all(random_var(M, Y(i)) for i in nat) = L.conjD1(L.conjD2(d))
    return L.conjI(p, r)


@theorem(theory='martingale_limits')
def mlim_past_indep(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], A: Set[a], E: Set[a], n: nat):
    "The past at time n is independent of the variable of time n."
    x, ha, he = given(indep(M, P, Y), A in mlim_past(Y, n), event_of(Y(n), E))
    show(A in M and P({w for w in a if w in A and w in E}) == P(A) * P(E))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg = L.prob_space_sigma(hp)
    rn: random_var(M, Y(n)) = ry
    em: E in M = L.mlim_event_in(sg, rn, he)
    g0: Set[a].univ in mlim_cylinders(Y, n) = L.mlim_cylinders_univ
    for S in msets:
        for T in msets:
            if S in mlim_cylinders(Y, n) and T in mlim_cylinders(Y, n):
                st: S in mlim_cylinders(Y, n) and T in mlim_cylinders(Y, n)
                r: {w for w in a if w in S and w in T} in mlim_cylinders(Y, n) = L.mlim_cylinders_inter(L.conjD1(st), L.conjD2(st))
            gi: implies(S in mlim_cylinders(Y, n) and T in mlim_cylinders(Y, n), {w for w in a if w in S and w in T} in mlim_cylinders(Y, n)) = auto
    for S in msets:
        if S in mlim_cylinders(Y, n):
            hs: S in mlim_cylinders(Y, n)
            B, hB = choose(L.mlim_cylinders_member(hs))
            ev: all(implies(i < n, event_of(Y(i), B(i))) for i in nat) = L.conjD1(hB)
            iff_: all((w in S) == all(implies(i < n, w in B(i)) for i in nat) for w in a) = L.conjD2(hB)
            sm: S in M = L.mlim_cylinder_in(sg, ry, hs)
            def D(i: nat):
                return B(i) if i < n else (E if i == n else {w for w in a if True})
            for w in a:
                u1: (w in {w for w in a if True}) == True = L.member_collect
                ut: w in {w for w in a if True} = by(auto, u1)
            for i in nat:
                if i < Suc(n):
                    l: i < Suc(n)
                    if i < n:
                        o: i < n
                        v: D(i) == B(i) = L.if_P(o)
                        e1: event_of(Y(i), B(i)) = by(ev, o)
                        r: event_of(Y(i), D(i)) = by(v, e1)
                    else:
                        o: ~(i < n)
                        v1: D(i) == (E if i == n else {w for w in a if True}) = L.if_not_P(o)
                        e: i == n = linarith(l, o)
                        v2: (E if i == n else {w for w in a if True}) == E = L.if_P(e)
                        v: D(i) == E = by(v1, v2)
                        e1: event_of(Y(i), E) = by(he, e)
                        r: event_of(Y(i), D(i)) = by(v, e1)
                    r: event_of(Y(i), D(i)) = auto
                ev2: implies(i < Suc(n), event_of(Y(i), D(i))) = auto
            q: P({w for w in a if all(implies(i < Suc(n), w in D(i)) for i in nat)}) == pprod(lambda i: P(D(i)), Suc(n)) = L.indep_generated(x, ev2, A=D, n=Suc(n))
            q0: P({w for w in a if all(implies(i < n, w in B(i)) for i in nat)}) == pprod(lambda i: P(B(i)), n) = L.indep_generated(x, ev, A=B, n=n)
            z: pprod(lambda i: P(D(i)), Suc(n)) == pprod(lambda i: P(D(i)), n) * P(D(n)) = L.pprod_def_2
            for i in nat:
                if i < n:
                    o: i < n
                    v: D(i) == B(i) = L.if_P(o)
                    t: P(D(i)) == P(B(i)) == P(B(i)) = by(v, L.eq_refl)
            c: pprod(lambda i: P(D(i)), n) == pprod(lambda i: P(B(i)), n) = L.pprod_cong(t)
            nn: ~(n < n) = linarith
            en: n == n = L.eq_refl
            w1: D(n) == (E if n == n else {w for w in a if True}) = L.if_not_P(nn)
            w2: (E if n == n else {w for w in a if True}) == E = L.if_P(en)
            dn: D(n) == E = by(w1, w2)
            for w in a:
                m1: (w in {w for w in a if all(implies(i < n, w in B(i)) for i in nat)}) == all(implies(i < n, w in B(i)) for i in nat) = L.member_collect
                k1: (w in S) == all(implies(i < n, w in B(i)) for i in nat) = iff_
                same: (w in {w for w in a if all(implies(i < n, w in B(i)) for i in nat)}) == (w in S) = by(m1, k1)
            ps: P({w for w in a if all(implies(i < n, w in B(i)) for i in nat)}) == P(S) = L.prob_same(same)
            for w in a:
                m1: (w in {w for w in a if all(implies(i < Suc(n), w in D(i)) for i in nat)}) == all(implies(i < Suc(n), w in D(i)) for i in nat) = L.member_collect
                m2: (w in {w for w in a if w in S and w in E}) == (w in S and w in E) = L.member_collect
                k1: (w in S) == all(implies(i < n, w in B(i)) for i in nat) = iff_
                utw: w in {w for w in a if True} = ut
                if all(implies(i < Suc(n), w in D(i)) for i in nat):
                    y: all(implies(i < Suc(n), w in D(i)) for i in nat)
                    for i in nat:
                        if i < n:
                            o: i < n
                            o2: i < Suc(n) = linarith(o)
                            v: D(i) == B(i) = L.if_P(o)
                            y1: w in D(i) = by(y, o2)
                            y2: w in B(i) = by(v, y1)
                        p1: implies(i < n, w in B(i)) = auto
                    s1: w in S = by(k1, p1)
                    ln: n < Suc(n) = linarith
                    e1: w in D(n) = by(y, ln)
                    e2: w in E = by(dn, e1)
                    both: w in S and w in E = L.conjI(s1, e2)
                if w in S and w in E:
                    yy: w in S and w in E
                    ys: w in S = L.conjD1(yy)
                    ye: w in E = L.conjD2(yy)
                    b1: all(implies(i < n, w in B(i)) for i in nat) = by(k1, ys)
                    for i in nat:
                        if i < Suc(n):
                            l: i < Suc(n)
                            if i < n:
                                o: i < n
                                v: D(i) == B(i) = L.if_P(o)
                                y1: w in B(i) = by(b1, o)
                                r: w in D(i) = by(v, y1)
                            else:
                                o: ~(i < n)
                                e: i == n = linarith(l, o)
                                dnn: w in D(n) = by(dn, ye)
                                r: w in D(i) = by(dnn, e)
                            r: w in D(i) = auto
                        t2: implies(i < Suc(n), w in D(i)) = auto
                f: all(implies(i < Suc(n), w in D(i)) for i in nat) == (w in S and w in E) = L.iffI
                same2: (w in {w for w in a if all(implies(i < Suc(n), w in D(i)) for i in nat)}) == (w in {w for w in a if w in S and w in E}) = by(m1, f, m2)
            pse: P({w for w in a if all(implies(i < Suc(n), w in D(i)) for i in nat)}) == P({w for w in a if w in S and w in E}) = L.prob_same(same2)
            pdn: P(D(n)) == P(E) == P(E) = by(dn, L.eq_refl)
            fin: P({w for w in a if w in S and w in E}) == P(S) * P(E) = by(pse, q, z, c, q0, ps, pdn)
            both2: S in M and P({w for w in a if w in S and w in E}) == P(S) * P(E) = L.conjI(sm, fin)
        gk: implies(S in mlim_cylinders(Y, n), S in M and P({w for w in a if w in S and w in E}) == P(S) * P(E)) = auto
    for C in mclasses:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if all(implies(S in mlim_cylinders(Y, n), S in C) for S in msets):
                sc: all(implies(S in mlim_cylinders(Y, n), S in C) for S in msets)
                r: A in C = L.mlim_past_least(s, sc, ha)
            r2: implies(all(implies(S in mlim_cylinders(Y, n), S in C) for S in msets), A in C) = auto
        gen: implies(sigma_algebra(C), implies(all(implies(S in mlim_cylinders(Y, n), S in C) for S in msets), A in C)) = auto
    return L.mlim_indep_class(hp, em, g0, gi, gk, gen)


# ---------------------------------------------------------------- the random walk


@theorem(theory='martingale_limits')
def mlim_rv_psum(F: Set[Set[a]], X: Fn[nat, a, real], n: nat):
    "A sum of finitely many variables is a variable."
    s, rx = given(sigma_algebra(F), all(implies(i < n, random_var(F, X(i))) for i in nat))
    show(random_var(F, lambda w: psum(lambda i: X(i, w), n)))
    match n:
        case 0:
            r0: random_var(F, lambda w: real(0)) = L.rv_const(s)
            for w in a:
                z: real(0) == psum(lambda i: X(i, w), 0) = by(L.psum_def_1)
            r: random_var(F, lambda w: psum(lambda i: X(i, w), 0)) = L.rv_same(r0, z)
        case Suc(k):
            for i in nat:
                if i < k:
                    o: i < k
                    o2: i < Suc(k) = linarith(o)
                    ri: random_var(F, X(i)) = by(rx, o2)
                below: implies(i < k, random_var(F, X(i))) = auto
            ih: random_var(F, lambda w: psum(lambda i: X(i, w), k)) = mlim_rv_psum(F, X, k)
            lk: k < Suc(k) = linarith
            rk: random_var(F, X(k)) = by(rx, lk)
            r1: random_var(F, lambda w: psum(lambda i: X(i, w), k) + X(k, w)) = L.rv_add(s, ih, rk)
            for w in a:
                z: psum(lambda i: X(i, w), k) + X(k, w) == psum(lambda i: X(i, w), Suc(k)) = by(L.psum_def_2)
            r: random_var(F, lambda w: psum(lambda i: X(i, w), Suc(k))) = L.rv_same(r1, z)


@theorem(theory='martingale_limits')
def mlim_term(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[a, real], mu: real, c: real):
    "A centred and scaled variable has mean zero."
    h = given(has_expect(M, P, Y, mu))
    show(has_expect(M, P, lambda w: c * (Y(w) - mu), real(0)))
    sp = L.expect_space(h)
    k: has_expect(M, P, lambda w: mu, mu) = L.expect_const(sp)
    d: has_expect(M, P, lambda w: Y(w) - mu, mu - mu) = L.expect_sub(h, k)
    sc: has_expect(M, P, lambda w: c * (Y(w) - mu), c * (mu - mu)) = L.expect_scale(d)
    z: c * (mu - mu) == 0 = by(ring)
    for w in a:
        e: c * (Y(w) - mu) == c * (Y(w) - mu) = L.eq_refl
    return L.expect_same(sc, e, z)


@theorem(theory='martingale_limits')
def mlim_term_event(Y: Fn[a, real], mu: real, c: real, d: real):
    "The centred and scaled variable generates only events of the variable."
    show(event_of(Y, {w for w in a if c * (Y(w) - mu) <= d}))
    for C in mclasses:
        if sigma_algebra(C):
            s: sigma_algebra(C)
            if random_var(C, Y):
                r: random_var(C, Y)
                k: random_var(C, lambda w: mu) = L.rv_const(s)
                df: random_var(C, lambda w: Y(w) - mu) = L.rv_sub(s, r, k)
                sc: random_var(C, lambda w: c * (Y(w) - mu)) = L.rv_scale(s, df)
                m: {w for w in a if c * (Y(w) - mu) <= d} in C = L.rv_le(sc)
            c1: implies(random_var(C, Y), {w for w in a if c * (Y(w) - mu) <= d} in C) = auto
        c2: implies(sigma_algebra(C), implies(random_var(C, Y), {w for w in a if c * (Y(w) - mu) <= d} in C)) = auto
    df2 = L.event_of_def(Y, {w for w in a if c * (Y(w) - mu) <= d})
    return by(df2, c2)


@theorem(theory='martingale_limits')
def mlim_increment(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], mu: real, c: real, n: nat):
    "A new centred variable has conditional expectation zero given the past."
    x, h = given(indep(M, P, Y), has_expect(M, P, Y(n), mu))
    show(has_cond_expect(M, M, P, mlim_past(Y, n), lambda w: c * (Y(n, w) - mu), lambda w: real(0)))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg = L.prob_space_sigma(hp)
    t: has_expect(M, P, lambda w: c * (Y(n, w) - mu), real(0)) = L.mlim_term(h)
    s: sigma_algebra(mlim_past(Y, n)) = L.mlim_past_sigma
    for A in msets:
        if A in mlim_past(Y, n):
            ha: A in mlim_past(Y, n)
            am: A in M = L.mlim_past_in(sg, ry, ha)
        sub: implies(A in mlim_past(Y, n), A in M) = auto
    for A in msets:
        for d in real:
            if A in mlim_past(Y, n):
                ha: A in mlim_past(Y, n)
                ev: event_of(Y(n), {w for w in a if c * (Y(n, w) - mu) <= d}) = L.mlim_term_event
                k: A in M and P({w for w in a if w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}}) == P(A) * P({w for w in a if c * (Y(n, w) - mu) <= d}) = L.mlim_past_indep(x, ha, ev)
                k2: P({w for w in a if w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}}) == P(A) * P({w for w in a if c * (Y(n, w) - mu) <= d}) = L.conjD2(k)
                for w in a:
                    m1: (w in A & {w for w in a if c * (Y(n, w) - mu) <= d}) == (w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}) = L.member_inter_iff
                    m2: (w in {w for w in a if w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}}) == (w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}) = L.member_collect
                    m: (w in {w for w in a if w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}}) == (w in A & {w for w in a if c * (Y(n, w) - mu) <= d}) = by(m1, m2)
                ps: P({w for w in a if w in A and w in {w for w in a if c * (Y(n, w) - mu) <= d}}) == P(A & {w for w in a if c * (Y(n, w) - mu) <= d}) = L.prob_same(m)
                q: P(A & {w for w in a if c * (Y(n, w) - mu) <= d}) == P(A) * P({w for w in a if c * (Y(n, w) - mu) <= d}) = by(ps, k2)
            ind: implies(A in mlim_past(Y, n), P(A & {w for w in a if c * (Y(n, w) - mu) <= d}) == P(A) * P({w for w in a if c * (Y(n, w) - mu) <= d})) = auto
    return L.cond_expect_indep(t, s, sub, ind)


@theorem(theory='martingale_limits')
def mlim_walk_martingale(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], mu: real, c: Fn[nat, real]):
    "Sums of independent centred variables, with any weights, are a martingale for their past."
    x, h = given(indep(M, P, Y), all(has_expect(M, P, Y(i), mu) for i in nat))
    show(martingale(M, P, mlim_past(Y), lambda n, w: psum(lambda i: c(i) * (Y(i, w) - mu), n)))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg = L.prob_space_sigma(hp)
    f: filtration(M, mlim_past(Y)) = L.mlim_filtration(sg, ry)
    for n in nat:
        s: sigma_algebra(mlim_past(Y, n)) = L.mlim_past_sigma
        for i in nat:
            if i < n:
                l: i < n
                r1: random_var(mlim_past(Y, n), Y(i)) = L.mlim_past_rv(l)
                k: random_var(mlim_past(Y, n), lambda w: mu) = L.rv_const(s)
                df: random_var(mlim_past(Y, n), lambda w: Y(i, w) - mu) = L.rv_sub(s, r1, k)
                sc: random_var(mlim_past(Y, n), lambda w: c(i) * (Y(i, w) - mu)) = L.rv_scale(s, df)
            terms: implies(i < n, random_var(mlim_past(Y, n), lambda w: c(i) * (Y(i, w) - mu))) = auto
        rv: random_var(mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) = L.mlim_rv_psum(s, terms)
    for n in nat:
        for i in nat:
            hi: has_expect(M, P, Y(i), mu) = h
            ti: has_expect(M, P, lambda w: c(i) * (Y(i, w) - mu), real(0)) = L.mlim_term(hi)
        ep: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), psum(lambda i: real(0), n)) = L.expect_psum(hp, ti)
        for i in nat:
            z0: real(0) == real(0) = L.eq_refl
        zz: psum(lambda i: real(0), n) == 0 = L.psum_zero(z0)
        for w in a:
            e: psum(lambda i: c(i) * (Y(i, w) - mu), n) == psum(lambda i: c(i) * (Y(i, w) - mu), n) = L.eq_refl
        ex0: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), 0) = L.expect_same(ep, e, zz)
        ex: any(has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), r) for r in real) = by(ex0, witness=0)
    for n in nat:
        s: sigma_algebra(mlim_past(Y, n)) = L.mlim_past_sigma
        for A in msets:
            if A in mlim_past(Y, n):
                ha: A in mlim_past(Y, n)
                am: A in M = L.mlim_past_in(sg, ry, ha)
            sub: implies(A in mlim_past(Y, n), A in M) = auto
        e0: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), 0) = ex0
        io: has_integral_on(M, M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), 0) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), 0), e0)
        r0: random_var(mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) = rv
        cs: has_cond_expect(M, M, P, mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) = L.cond_expect_self(s, sub, L.conjD1(io), r0)
        hn: has_expect(M, P, Y(n), mu) = h
        inc: has_cond_expect(M, M, P, mlim_past(Y, n), lambda w: c(n) * (Y(n, w) - mu), lambda w: real(0)) = L.mlim_increment(x, hn)
        sm: has_cond_expect(M, M, P, mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n) + c(n) * (Y(n, w) - mu), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n) + 0) = L.cond_expect_add(cs, inc)
        for w in a:
            e1: psum(lambda i: c(i) * (Y(i, w) - mu), n) + c(n) * (Y(n, w) - mu) == psum(lambda i: c(i) * (Y(i, w) - mu), Suc(n)) = by(L.psum_def_2)
            e2: psum(lambda i: c(i) * (Y(i, w) - mu), n) + 0 == psum(lambda i: c(i) * (Y(i, w) - mu), n) = by(ring)
        ce: has_cond_expect(M, M, P, mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), Suc(n)), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) = L.cond_expect_same(sm, e1, e2)
    cond: filtration(M, mlim_past(Y)) and all(random_var(mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) for n in nat) and all(any(has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, mlim_past(Y, n), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), Suc(n)), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) for n in nat) = by(auto, f, rv, ex, ce)
    eq = L.martingale_cond_expect(M, P, mlim_past(Y), lambda n, w: psum(lambda i: c(i) * (Y(i, w) - mu), n))
    return by(auto, eq, cond)


@theorem(theory='martingale_limits')
def mlim_walk_square(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], mu: real, c: Fn[nat, real], v: Fn[nat, real], n: nat):
    "The second moment of a weighted sum of independent centred variables."
    x, h, hv = given(indep(M, P, Y), all(has_expect(M, P, Y(i), mu) for i in nat),
        all(has_expect(M, P, lambda w: (Y(i, w) - mu) * (Y(i, w) - mu), v(i)) for i in nat))
    show(has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n) * psum(lambda i: c(i) * (Y(i, w) - mu), n), psum(lambda i: c(i) * c(i) * v(i), n)))
    match n:
        case 0:
            px0 = L.mlim_indep_parts(x)
            hp0: prob_space(M, P) = L.conjD1(px0)
            zero: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp0)
            for w in a:
                z1: psum(lambda i: c(i) * (Y(i, w) - mu), 0) == 0 = L.psum_def_1
                z2: psum(lambda i: c(i) * (Y(i, w) - mu), 0) * psum(lambda i: c(i) * (Y(i, w) - mu), 0) == 0 * 0 == 0 = by((z1, z1), ring)
                zz: real(0) == psum(lambda i: c(i) * (Y(i, w) - mu), 0) * psum(lambda i: c(i) * (Y(i, w) - mu), 0) = by(z2)
            v0: psum(lambda i: c(i) * c(i) * v(i), 0) == 0 = L.psum_def_1
            vv: real(0) == psum(lambda i: c(i) * c(i) * v(i), 0) = by(v0)
            r: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), 0) * psum(lambda i: c(i) * (Y(i, w) - mu), 0), psum(lambda i: c(i) * c(i) * v(i), 0)) = L.expect_same(zero, zz, vv)
        case Suc(k):
            px = L.mlim_indep_parts(x)
            hp: prob_space(M, P) = L.conjD1(px)
            ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
            sg = L.prob_space_sigma(hp)
            ih: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * psum(lambda i: c(i) * (Y(i, w) - mu), k), psum(lambda i: c(i) * c(i) * v(i), k)) = mlim_walk_square(M, P, Y, mu, c, v, k)
            s: sigma_algebra(mlim_past(Y, k)) = L.mlim_past_sigma
            for i in nat:
                if i < k:
                    l: i < k
                    r1: random_var(mlim_past(Y, k), Y(i)) = L.mlim_past_rv(l)
                    kc: random_var(mlim_past(Y, k), lambda w: mu) = L.rv_const(s)
                    df: random_var(mlim_past(Y, k), lambda w: Y(i, w) - mu) = L.rv_sub(s, r1, kc)
                    sc: random_var(mlim_past(Y, k), lambda w: c(i) * (Y(i, w) - mu)) = L.rv_scale(s, df)
                terms: implies(i < k, random_var(mlim_past(Y, k), lambda w: c(i) * (Y(i, w) - mu))) = auto
            rv: random_var(mlim_past(Y, k), lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k)) = L.mlim_rv_psum(s, terms)
            hk: has_expect(M, P, Y(k), mu) = h
            inc: has_cond_expect(M, M, P, mlim_past(Y, k), lambda w: c(k) * (Y(k, w) - mu), lambda w: real(0)) = L.mlim_increment(x, hk)
            hvk: has_expect(M, P, lambda w: (Y(k, w) - mu) * (Y(k, w) - mu), v(k)) = hv
            sq0: has_expect(M, P, lambda w: (c(k) * c(k)) * ((Y(k, w) - mu) * (Y(k, w) - mu)), (c(k) * c(k)) * v(k)) = L.expect_scale(hvk)
            for w in a:
                es: (c(k) * c(k)) * ((Y(k, w) - mu) * (Y(k, w) - mu)) == (c(k) * (Y(k, w) - mu)) * (c(k) * (Y(k, w) - mu)) = by(ring)
            same: (c(k) * c(k)) * v(k) == c(k) * c(k) * v(k) = by(ring)
            sq: has_expect(M, P, lambda w: (c(k) * (Y(k, w) - mu)) * (c(k) * (Y(k, w) - mu)), c(k) * c(k) * v(k)) = L.expect_same(sq0, es, same)
            orth: any(has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu)), q) and has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * 0, q) and has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu) - 0), 0) for q in real) = L.cexp_orthogonal(hp, inc, sq, rv, ih)
            q, hq = choose(orth)
            q1: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu)), q) = L.conjD1(hq)
            q2: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * 0, q) = L.conjD1(L.conjD2(hq))
            zero: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
            for w in a:
                z0: real(0) == psum(lambda i: c(i) * (Y(i, w) - mu), k) * 0 = by(ring)
            zr: real(0) == 0 = L.eq_refl
            z3: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * 0, 0) = L.expect_same(zero, z0, zr)
            qz: q == 0 = L.expect_unique(q2, z3)
            cross: has_expect(M, P, lambda w: 2 * (psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu))), 2 * q) = L.expect_scale(q1)
            tot: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), k) * psum(lambda i: c(i) * (Y(i, w) - mu), k) + 2 * (psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu))) + (c(k) * (Y(k, w) - mu)) * (c(k) * (Y(k, w) - mu)), psum(lambda i: c(i) * c(i) * v(i), k) + 2 * q + c(k) * c(k) * v(k)) = L.expect_add(L.expect_add(ih, cross), sq)
            for w in a:
                st0: psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) == psum(lambda i: c(i) * (Y(i, w) - mu), k) + c(k) * (Y(k, w) - mu) = L.psum_def_2
                st: psum(lambda i: c(i) * (Y(i, w) - mu), k) + c(k) * (Y(k, w) - mu) == psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) = by(st0)
                e1: psum(lambda i: c(i) * (Y(i, w) - mu), k) * psum(lambda i: c(i) * (Y(i, w) - mu), k) + 2 * (psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu))) + (c(k) * (Y(k, w) - mu)) * (c(k) * (Y(k, w) - mu)) == (psum(lambda i: c(i) * (Y(i, w) - mu), k) + (c(k) * (Y(k, w) - mu))) * (psum(lambda i: c(i) * (Y(i, w) - mu), k) + (c(k) * (Y(k, w) - mu))) = by(ring)
                e2: (psum(lambda i: c(i) * (Y(i, w) - mu), k) + (c(k) * (Y(k, w) - mu))) * (psum(lambda i: c(i) * (Y(i, w) - mu), k) + (c(k) * (Y(k, w) - mu))) == psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) * psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) = by(auto, st)
                ew: psum(lambda i: c(i) * (Y(i, w) - mu), k) * psum(lambda i: c(i) * (Y(i, w) - mu), k) + 2 * (psum(lambda i: c(i) * (Y(i, w) - mu), k) * (c(k) * (Y(k, w) - mu))) + (c(k) * (Y(k, w) - mu)) * (c(k) * (Y(k, w) - mu)) == psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) * psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) = by(e1, e2)
            vs: psum(lambda i: c(i) * c(i) * v(i), Suc(k)) == psum(lambda i: c(i) * c(i) * v(i), k) + c(k) * c(k) * v(k) = L.psum_def_2
            val: psum(lambda i: c(i) * c(i) * v(i), k) + 2 * q + c(k) * c(k) * v(k) == psum(lambda i: c(i) * c(i) * v(i), Suc(k)) = linarith(vs, qz)
            r: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)) * psum(lambda i: c(i) * (Y(i, w) - mu), Suc(k)), psum(lambda i: c(i) * c(i) * v(i), Suc(k))) = L.expect_same(tot, ew, val)


# ---------------------------------------------------------------- Kronecker


@theorem(theory='martingale_limits')
def mlim_abel(x: Fn[nat, real], b: Fn[nat, real], S: Fn[nat, real], n: nat):
    "Summation by parts."
    hb, hs = given(all(0 < b(k) for k in nat), all(S(k) == psum(lambda i: x(i) / b(i), k) for k in nat))
    show(psum(x, n) == b(n) * S(n) - psum(lambda k: (b(Suc(k)) - b(k)) * S(Suc(k)), n))
    match n:
        case 0:
            s0: S(0) == psum(lambda i: x(i) / b(i), 0) = hs
            s1: psum(lambda i: x(i) / b(i), 0) == 0 = L.psum_def_1
            a1: psum(x, 0) == 0 = L.psum_def_1
            a2: psum(lambda k: (b(Suc(k)) - b(k)) * S(Suc(k)), 0) == 0 = L.psum_def_1
            s2: S(0) == 0 = linarith(s0, s1)
            m: b(0) * S(0) == b(0) * 0 == 0 = by(s2, ring)
            r: psum(x, 0) == b(0) * S(0) - psum(lambda k: (b(Suc(k)) - b(k)) * S(Suc(k)), 0) = linarith(a1, a2, m)
        case Suc(k):
            ih: psum(x, k) == b(k) * S(k) - psum(lambda i: (b(Suc(i)) - b(i)) * S(Suc(i)), k) = mlim_abel(x, b, S, k)
            p1: psum(x, Suc(k)) == psum(x, k) + x(k) = L.psum_def_2
            p2: psum(lambda i: (b(Suc(i)) - b(i)) * S(Suc(i)), Suc(k)) == psum(lambda i: (b(Suc(i)) - b(i)) * S(Suc(i)), k) + (b(Suc(k)) - b(k)) * S(Suc(k)) = L.psum_def_2
            s1: S(Suc(k)) == psum(lambda i: x(i) / b(i), Suc(k)) = hs
            s2: psum(lambda i: x(i) / b(i), Suc(k)) == psum(lambda i: x(i) / b(i), k) + x(k) / b(k) = L.psum_def_2
            s3: S(k) == psum(lambda i: x(i) / b(i), k) = hs
            s4: S(Suc(k)) == S(k) + x(k) / b(k) = linarith(s1, s2, s3)
            bk: 0 < b(k) = hb
            nz: ~(b(k) == 0) = linarith(bk)
            d: b(k) * (x(k) / b(k)) == x(k) = by(L.real_div_lmul, nz)
            e1: b(k) * S(Suc(k)) == b(k) * (S(k) + x(k) / b(k)) == b(k) * S(k) + b(k) * (x(k) / b(k)) = by(s4, ring)
            e2: b(Suc(k)) * S(Suc(k)) - (b(Suc(k)) - b(k)) * S(Suc(k)) == b(k) * S(Suc(k)) = by(ring)
            r: psum(x, Suc(k)) == b(Suc(k)) * S(Suc(k)) - psum(lambda i: (b(Suc(i)) - b(i)) * S(Suc(i)), Suc(k)) = linarith(ih, p1, p2, d, e1, e2)


@theorem(theory='martingale_limits')
def mlim_tail_bound(b: Fn[nat, real], y: Fn[nat, real], e: real, N: nat, m: nat):
    "A sum of small terms with nonnegative weights is at most e times the sum of the weights."
    hb, hy = given(all(b(k) <= b(Suc(k)) for k in nat), all(implies(N <= k, abs(y(k)) <= e) for k in nat))
    show(abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + m) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) <= e * (b(N + m) - b(N)))
    match m:
        case 0:
            z: N + 0 == N = by(ring)
            pz: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + 0) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N) = by(z)
            bz: b(N + 0) == b(N) = by(z)
            a1: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + 0) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N) == 0 = linarith(pz)
            a2: e * (b(N + 0) - b(N)) == e * (b(N) - b(N)) == 0 = by((bz, bz), ring)
            a3: abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + 0) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) == abs(real(0)) == 0 = by(a1, L.real_abs_0)
            r: abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + 0) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) <= e * (b(N + 0) - b(N)) = linarith(a2, a3)
        case Suc(j):
            ih: abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) <= e * (b(N + j) - b(N)) = mlim_tail_bound(b, y, e, N, j)
            z: N + Suc(j) == Suc(N + j) = linarith
            p: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), Suc(N + j)) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) + (b(Suc(N + j)) - b(N + j)) * y(N + j) = L.psum_def_2
            le: N <= N + j = linarith
            small: abs(y(N + j)) <= e = by(hy, le)
            up0: b(N + j) <= b(N + j + 1) = hb
            z1: N + j + 1 == Suc(N + j) = linarith
            up: b(N + j) <= b(Suc(N + j)) = by(z1, up0)
            w0: 0 <= b(Suc(N + j)) - b(N + j) = linarith(up)
            am0: abs((b(Suc(N + j)) - b(N + j)) * y(N + j)) == abs(b(Suc(N + j)) - b(N + j)) * abs(y(N + j)) = L.real_abs_mul
            am1: abs(b(Suc(N + j)) - b(N + j)) == b(Suc(N + j)) - b(N + j) = arith(w0)
            am: abs((b(Suc(N + j)) - b(N + j)) * y(N + j)) == (b(Suc(N + j)) - b(N + j)) * abs(y(N + j)) = by(am0, am1)
            bnd: (b(Suc(N + j)) - b(N + j)) * abs(y(N + j)) <= (b(Suc(N + j)) - b(N + j)) * e = L.real_le_lmul(w0, small)
            tri: abs((psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) + (b(Suc(N + j)) - b(N + j)) * y(N + j)) <= abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) + abs((b(Suc(N + j)) - b(N + j)) * y(N + j)) = arith
            pz: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + Suc(j)) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), Suc(N + j)) = by(z)
            bz: b(N + Suc(j)) == b(Suc(N + j)) = by(z)
            eq: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + Suc(j)) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N) == (psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) + (b(Suc(N + j)) - b(N + j)) * y(N + j) = linarith(pz, p)
            val0: e * (b(Suc(N + j)) - b(N)) == e * (b(N + j) - b(N)) + (b(Suc(N + j)) - b(N + j)) * e = by(ring)
            val: e * (b(N + Suc(j)) - b(N)) == e * (b(N + j) - b(N)) + (b(Suc(N + j)) - b(N + j)) * e = by(bz, val0)
            abseq: abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + Suc(j)) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) == abs((psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) + (b(Suc(N + j)) - b(N + j)) * y(N + j)) == abs((psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + j) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) + (b(Suc(N + j)) - b(N + j)) * y(N + j)) = by(eq, L.eq_refl)
            r: abs(psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N + Suc(j)) - psum(lambda k: (b(Suc(k)) - b(k)) * y(k), N)) <= e * (b(N + Suc(j)) - b(N)) = linarith(abseq, tri, am, bnd, ih, val)


@theorem(theory='martingale_limits')
def mlim_weights_sum(b: Fn[nat, real], s: real, y: Fn[nat, real], n: nat):
    show(psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), n) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), n) - (b(n) - b(0)) * s)
    match n:
        case 0:
            a1: psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), 0) == 0 = L.psum_def_1
            a2: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), 0) == 0 = L.psum_def_1
            a3: (b(0) - b(0)) * s == 0 = by(ring)
            r: psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), 0) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), 0) - (b(0) - b(0)) * s = linarith(a1, a2, a3)
        case Suc(j):
            ih: psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), j) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), j) - (b(j) - b(0)) * s = mlim_weights_sum(b, s, y, j)
            p1: psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), Suc(j)) == psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), j) + (b(Suc(j)) - b(j)) * (y(j) - s) = L.psum_def_2
            p2: psum(lambda k: (b(Suc(k)) - b(k)) * y(k), Suc(j)) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), j) + (b(Suc(j)) - b(j)) * y(j) = L.psum_def_2
            alg: (b(Suc(j)) - b(j)) * (y(j) - s) + (b(Suc(j)) - b(0)) * s == (b(Suc(j)) - b(j)) * y(j) + (b(j) - b(0)) * s = by(ring)
            r: psum(lambda k: (b(Suc(k)) - b(k)) * (y(k) - s), Suc(j)) == psum(lambda k: (b(Suc(k)) - b(k)) * y(k), Suc(j)) - (b(Suc(j)) - b(0)) * s = linarith(ih, p1, p2, alg)


@theorem(theory='martingale_limits')
def mlim_kronecker(x: Fn[nat, real], b: Fn[nat, real], s: real):
    "Redig, Lemma 8.1: Kronecker."
    hb, hm, hi, hl = given(all(0 < b(n) for n in nat), all(b(n) <= b(Suc(n)) for n in nat),
        all(any(all(implies(N <= n, c <= b(n)) for n in nat) for N in nat) for c in real),
        seq_lim(lambda n: psum(lambda k: x(k) / b(k), n), s))
    show(seq_lim(lambda n: psum(x, n) / b(n), 0))

    def S(n: nat):
        return psum(lambda k: x(k) / b(k), n)

    def T(n: nat):
        return psum(lambda k: (b(Suc(k)) - b(k)) * S(Suc(k)), n)

    def U(n: nat):
        return psum(lambda k: (b(Suc(k)) - b(k)) * (S(Suc(k)) - s), n)

    for k in nat:
        sk: S(k) == psum(lambda i: x(i) / b(i), k) = by(ring)
    for e in real:
        if 0 < e:
            pe: 0 < e
            q: 0 < e / 4 = linarith(pe)
            lim: all(any(all(implies(N <= n, abs(S(n) - s) < d) for n in nat) for N in nat) for d in real if 0 < d) = by(L.seq_lim_def, hl)
            ex: any(all(implies(N <= n, abs(S(n) - s) < e / 4) for n in nat) for N in nat) = by(lim, q)
            N, hN = choose(ex)
            for k in nat:
                if N <= k:
                    o: N <= k
                    o2: N <= Suc(k) = linarith(o)
                    lt: abs(S(Suc(k)) - s) < e / 4 = by(hN, o2)
                    r: abs(S(Suc(k)) - s) <= e / 4 = linarith(lt)
                tail: implies(N <= k, abs(S(Suc(k)) - s) <= e / 4) = auto
            c0 = abs(U(N)) + abs(b(0) * s)
            exM: any(all(implies(M <= n, 4 * c0 / e + 1 <= b(n)) for n in nat) for M in nat) = hi
            M, hM = choose(exM)
            for n in nat:
                if max(N, M) <= n:
                    mx: max(N, M) <= n
                    on: N <= n = linarith(mx)
                    om: M <= n = linarith(mx)
                    bn: 0 < b(n) = hb
                    big: 4 * c0 / e + 1 <= b(n) = by(hM, om)
                    nm: N + (n - N) == n = linarith(on)
                    tb: abs(U(N + (n - N)) - U(N)) <= e / 4 * (b(N + (n - N)) - b(N)) = L.mlim_tail_bound(hm, tail, b=b, y=lambda k: S(Suc(k)) - s, e=e / 4, N=N, m=n - N)
                    tb2: abs(U(n) - U(N)) <= e / 4 * (b(n) - b(N)) = by(nm, tb)
                    bN: 0 < b(N) = hb
                    w1: e / 4 * (b(n) - b(N)) == e / 4 * b(n) - e / 4 * b(N) = by(ring)
                    q0: 0 <= e / 4 = linarith(q)
                    bN0: 0 <= b(N) = linarith(bN)
                    w2: 0 <= e / 4 * b(N) = L.real_le_mul(q0, bN0)
                    nn: abs(U(n)) <= abs(U(N)) + e / 4 * b(n) = linarith(tb2, w1, w2)
                    ab: psum(x, n) == b(n) * S(n) - T(n) = L.mlim_abel(hb, sk, x=x, b=b, S=S, n=n)
                    ws: U(n) == T(n) - (b(n) - b(0)) * s = L.mlim_weights_sum(b=b, s=s, y=lambda k: S(Suc(k)), n=n)
                    r1: b(n) * (S(n) - s) == b(n) * S(n) - b(n) * s = by(ring)
                    r2: (b(n) - b(0)) * s == b(n) * s - b(0) * s = by(ring)
                    id1: psum(x, n) == b(n) * (S(n) - s) - U(n) + b(0) * s = linarith(ab, ws, r1, r2)
                    close: abs(S(n) - s) < e / 4 = by(hN, on)
                    c4: 4 * c0 / e < b(n) = linarith(big)
                    c5a: (4 * c0 / e < b(n)) == (4 * c0 < b(n) * e) = L.real_lt_ldiv_eq(pe)
                    c5b: 4 * c0 < b(n) * e = by(c5a, c4)
                    c5c: b(n) * e == e * b(n) = by(ring)
                    c5: 4 * c0 < e * b(n) = linarith(c5b, c5c)
                    bn0: 0 <= b(n) = linarith(bn)
                    cl: abs(S(n) - s) <= e / 4 = linarith(close)
                    m0: abs(b(n) * (S(n) - s)) == abs(b(n)) * abs(S(n) - s) = L.real_abs_mul
                    ab1: abs(b(n)) == b(n) = arith(bn0)
                    m1: abs(b(n) * (S(n) - s)) == b(n) * abs(S(n) - s) = by(m0, ab1)
                    m2: b(n) * abs(S(n) - s) <= b(n) * (e / 4) = L.real_le_lmul(bn0, cl)
                    w3: b(n) * (e / 4) == e / 4 * b(n) = by(ring)
                    a1: abs(psum(x, n)) <= abs(b(n) * (S(n) - s)) + abs(U(n)) + abs(b(0) * s) = by(id1, arith)
                    w4: e * b(n) == 4 * (e / 4 * b(n)) = by(ring)
                    a2: abs(psum(x, n)) < e * b(n) = linarith(a1, m1, m2, w3, nn, c5, w4, bn)
                    a30: abs(psum(x, n) / b(n)) == abs(psum(x, n)) / abs(b(n)) = L.real_abs_div
                    a3: abs(psum(x, n) / b(n)) == abs(psum(x, n)) / b(n) = by(a30, ab1)
                    a4a: (abs(psum(x, n)) / b(n) < e) == (abs(psum(x, n)) < e * b(n)) = L.real_lt_ldiv_eq(bn)
                    a4: abs(psum(x, n)) / b(n) < e = by(a4a, a2)
                    fin: abs(psum(x, n) / b(n) - 0) < e = by(a3, a4, arith)
                res: implies(max(N, M) <= n, abs(psum(x, n) / b(n) - 0) < e) = auto
            ex2: any(all(implies(L1 <= n, abs(psum(x, n) / b(n) - 0) < e) for n in nat) for L1 in nat) = by(res, witness=max(N, M))
        all_e: implies(0 < e, any(all(implies(L1 <= n, abs(psum(x, n) / b(n) - 0) < e) for n in nat) for L1 in nat)) = auto
    d = L.seq_lim_def(lambda n: psum(x, n) / b(n), 0)
    return by(d, all_e)


# ---------------------------------------------------------------- Section 8.1: the law of large numbers


@theorem(theory='martingale_limits')
def mlim_nat_next(n: nat):
    show((0 < real(n) + 1) and (real(Suc(n)) + 1 == (real(n) + 1) + 1))
    s: real(Suc(n)) == real(n) + 1 = by(arith)
    p: 0 <= real(n) = by(arith)
    q: 0 < real(n) + 1 = linarith(p)
    r: real(Suc(n)) + 1 == (real(n) + 1) + 1 = linarith(s)
    return L.conjI(q, r)


@theorem(theory='martingale_limits')
def mlim_inv_diff(p: real, q: real):
    np, nq, hq = given(~(p == 0), ~(q == 0), q == p + 1)
    show(1 / p - 1 / q == 1 / p * (1 / q))
    a1: p * (1 / p) == 1 = by(L.real_div_lmul, np)
    a2: q * (1 / q) == 1 = by(L.real_div_lmul, nq)
    e1: 1 / p * (q * (1 / q)) == 1 / p * 1 == 1 / p = by(a2, ring)
    e2: (1 / q) * (p * (1 / p)) == (1 / q) * 1 == 1 / q = by(a1, ring)
    e3: 1 / p * (q * (1 / q)) - (1 / q) * (p * (1 / p)) == (q - p) * (1 / p * (1 / q)) = by(ring)
    w: q - p == 1 = linarith(hq)
    e4: (q - p) * (1 / p * (1 / q)) == 1 * (1 / p * (1 / q)) == 1 / p * (1 / q) = by(w, ring)
    return linarith(e1, e2, e3, e4)


@theorem(theory='martingale_limits')
def mlim_square_step(p: real, q: real):
    "1/q^2 <= 1/p - 1/q for q = p + 1."
    h = given((0 < p) and (q == p + 1))
    show(1 / q * (1 / q) <= 1 / p - 1 / q)
    hp: 0 < p = L.conjD1(h)
    hq: q == p + 1 = L.conjD2(h)
    q0: 0 < q = linarith(hp, hq)
    ip: 0 <= 1 / p = by(arith)
    iq: 0 <= 1 / q = by(arith)
    np: ~(p == 0) = linarith(hp)
    nq: ~(q == 0) = linarith(q0)
    a1: p * (1 / p) == 1 = by(L.real_div_lmul, np)
    a2: q * (1 / q) == 1 = by(L.real_div_lmul, nq)
    d: 1 / p - 1 / q == 1 / p * (1 / q) = L.mlim_inv_diff(np, nq, hq)
    pr: 0 <= 1 / p * (1 / q) = L.real_le_mul(ip, iq)
    le: 1 / q <= 1 / p = linarith(d, pr)
    m: 1 / q * (1 / q) <= 1 / q * (1 / p) = L.real_le_lmul(iq, le)
    c: 1 / q * (1 / p) == 1 / p * (1 / q) = by(ring)
    return linarith(d, m, c)


@theorem(theory='martingale_limits')
def mlim_inverse_squares(n: nat):
    "The partial sums of 1/(i+1)^2 stay below 2."
    show(psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(n)) <= 2 - 1 / (real(n) + 1))
    match n:
        case 0:
            h0: nat(0) == 0 = L.eq_refl
            z0: real(nat(0)) == 0 = L.cexp_of_nat_0(h0)
            p1: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(0)) == psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), 0) + 1 / (real(nat(0)) + 1) * (1 / (real(nat(0)) + 1)) = L.psum_def_2
            p2: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), 0) == 0 = L.psum_def_1
            v: 1 / (real(nat(0)) + 1) == 1 = by(z0, arith)
            m: 1 / (real(nat(0)) + 1) * (1 / (real(nat(0)) + 1)) == 1 * 1 == 1 = by((v, v), ring)
            w: 2 - 1 / (real(nat(0)) + 1) == 1 = by(v, arith)
            r: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(0)) <= 2 - 1 / (real(nat(0)) + 1) = linarith(p1, p2, m, w)
        case Suc(k):
            ih: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(k)) <= 2 - 1 / (real(k) + 1) = mlim_inverse_squares(k)
            p: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(Suc(k))) == psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(k)) + 1 / (real(Suc(k)) + 1) * (1 / (real(Suc(k)) + 1)) = L.psum_def_2
            st: 1 / (real(Suc(k)) + 1) * (1 / (real(Suc(k)) + 1)) <= 1 / (real(k) + 1) - 1 / (real(Suc(k)) + 1) = L.mlim_square_step(real(k) + 1, real(Suc(k)) + 1, L.mlim_nat_next(k))
            r: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(Suc(k))) <= 2 - 1 / (real(Suc(k)) + 1) = linarith(ih, p, st)


@theorem(theory='martingale_limits')
def mlim_psum_const(c: real, n: nat):
    show(psum(lambda k: c, n) == real(n) * c)
    match n:
        case 0:
            p: psum(lambda k: c, 0) == 0 = L.psum_def_1
            h0: nat(0) == 0 = L.eq_refl
            z: real(nat(0)) == 0 = L.cexp_of_nat_0(h0)
            q: real(nat(0)) * c == 0 * c == 0 = by(z, ring)
            r: psum(lambda k: c, 0) == real(nat(0)) * c = linarith(p, q)
        case Suc(j):
            ih: psum(lambda k: c, j) == real(j) * c = mlim_psum_const(c, j)
            p: psum(lambda k: c, Suc(j)) == psum(lambda k: c, j) + c = L.psum_def_2
            s: real(Suc(j)) == real(j) + 1 = by(arith)
            q: real(Suc(j)) * c == (real(j) + 1) * c == real(j) * c + c = by(s, ring)
            r: psum(lambda k: c, Suc(j)) == real(Suc(j)) * c = linarith(ih, p, q)


@theorem(theory='martingale_limits')
def mlim_shift_average(u: Fn[nat, real]):
    "If u n / (n+1) tends to zero then so does u n / n."
    h = given(seq_lim(lambda n: u(n) / (real(n) + 1), 0))
    show(seq_lim(lambda n: u(n) / real(n), 0))
    for e in real:
        if 0 < e:
            pe: 0 < e
            q: 0 < e / 2 = linarith(pe)
            lim: all(any(all(implies(N <= n, abs(u(n) / (real(n) + 1) - 0) < d) for n in nat) for N in nat) for d in real if 0 < d) = by(L.seq_lim_def, h)
            ex: any(all(implies(N <= n, abs(u(n) / (real(n) + 1) - 0) < e / 2) for n in nat) for N in nat) = by(lim, q)
            N, hN = choose(ex)
            for n in nat:
                if max(N, 1) <= n:
                    mx: max(N, 1) <= n
                    on: N <= n = linarith(mx)
                    o1: 1 <= n = linarith(mx)
                    small: abs(u(n) / (real(n) + 1) - 0) < e / 2 = by(hN, on)
                    rn: 1 <= real(n) = by(arith, o1)
                    rp: 0 < real(n) = linarith(rn)
                    rq: 0 < real(n) + 1 = linarith(rn)
                    s0: abs(u(n) / (real(n) + 1)) < e / 2 = by(small, arith)
                    d1: abs(u(n) / (real(n) + 1)) == abs(u(n)) / abs(real(n) + 1) = L.real_abs_div
                    a1: abs(real(n) + 1) == real(n) + 1 = arith(rq)
                    s1: abs(u(n)) / (real(n) + 1) < e / 2 = by(s0, d1, a1)
                    s2a: (abs(u(n)) / (real(n) + 1) < e / 2) == (abs(u(n)) < e / 2 * (real(n) + 1)) = L.real_lt_ldiv_eq(rq)
                    s2: abs(u(n)) < e / 2 * (real(n) + 1) = by(s2a, s1)
                    m1: e / 2 * (real(n) + 1) == e / 2 * real(n) + e / 2 = by(ring)
                    rn0: 1 <= real(n) = rn
                    le0: 0 <= e / 2 = linarith(q)
                    m2: e / 2 * 1 <= e / 2 * real(n) = L.real_le_lmul(le0, rn0)
                    m3: e * real(n) == 2 * (e / 2 * real(n)) = by(ring)
                    s3: abs(u(n)) < e * real(n) = linarith(s2, m1, m2, m3)
                    d2: abs(u(n) / real(n)) == abs(u(n)) / abs(real(n)) = L.real_abs_div
                    a2: abs(real(n)) == real(n) = arith(rp)
                    s4a: (abs(u(n)) / real(n) < e) == (abs(u(n)) < e * real(n)) = L.real_lt_ldiv_eq(rp)
                    s4: abs(u(n)) / real(n) < e = by(s4a, s3)
                    fin: abs(u(n) / real(n) - 0) < e = by(d2, a2, s4, arith)
                res: implies(max(N, 1) <= n, abs(u(n) / real(n) - 0) < e) = auto
            ex2: any(all(implies(L1 <= n, abs(u(n) / real(n) - 0) < e) for n in nat) for L1 in nat) = by(res, witness=max(N, 1))
        all_e: implies(0 < e, any(all(implies(L1 <= n, abs(u(n) / real(n) - 0) < e) for n in nat) for L1 in nat)) = auto
    d = L.seq_lim_def(lambda n: u(n) / real(n), 0)
    return by(d, all_e)


@theorem(theory='martingale_limits')
def mlim_shift_value(p: real, q: real, m: real, n: real):
    h, pos = given(p == q - n * m, 0 < n)
    show(p / n + m == q / n)
    nz: ~(n == 0) = linarith(pos)
    d: p / n * n == p = by(L.real_div_rmul, nz)
    e: (p / n + m) * n == p / n * n + m * n = by(ring)
    c: m * n == n * m = by(ring)
    k: (p / n + m) * n == q = linarith(e, d, c, h)
    iff_: (p / n + m == q / n) == ((p / n + m) * n == q) = L.real_eq_rdiv_eq(pos)
    return by(iff_, k)


@theorem(theory='martingale_limits')
def mlim_average_limit(y: Fn[nat, real], mu: real):
    "Kronecker for averages: convergence of the weighted series gives convergence of the averages."
    s0 = given(any(seq_lim(lambda n: psum(lambda i: 1 / (real(i) + 1) * (y(i) - mu), n), s) for s in real))
    show(seq_lim(lambda n: psum(y, n) / real(n), mu))
    s, hs = choose(s0)

    def x(k: nat):
        return y(k) - mu

    def b(k: nat):
        return real(k) + 1

    for k in nat:
        pos: 0 < b(k) = by(arith)
        sr: real(Suc(k)) == real(k) + 1 = by(arith)
        mono: b(k) <= b(Suc(k)) = linarith(sr)
    for c in real:
        a0: any(c <= real(N) for N in nat) = by(L.real_arch_simple)
        N, hN = choose(a0)
        for n in nat:
            if N <= n:
                o: N <= n
                m: real(N) <= real(n) = by(arith, o)
                r: c <= b(n) = linarith(hN, m)
            res: implies(N <= n, c <= b(n)) = auto
        unb: any(all(implies(M <= n, c <= b(n)) for n in nat) for M in nat) = by(res, witness=N)
    for n in nat:
        for k in nat:
            bk: 0 < b(k) = pos
            nz: ~(b(k) == 0) = linarith(bk)
            d: b(k) * (1 / b(k)) == 1 = by(L.real_div_lmul, nz)
            e: 1 / (real(k) + 1) * (y(k) - mu) * b(k) == (b(k) * (1 / b(k))) * x(k) = by(ring)
            f: (b(k) * (1 / b(k))) * x(k) == 1 * x(k) == x(k) = by((d, d), ring)
            g: 1 / (real(k) + 1) * (y(k) - mu) * b(k) == x(k) = linarith(e, f)
            iff_: (1 / (real(k) + 1) * (y(k) - mu) == x(k) / b(k)) == (1 / (real(k) + 1) * (y(k) - mu) * b(k) == x(k)) = L.real_eq_rdiv_eq(bk)
            t0: 1 / (real(k) + 1) * (y(k) - mu) == x(k) / b(k) = by(iff_, g)
            t: implies(k < n, 1 / (real(k) + 1) * (y(k) - mu) == x(k) / b(k)) = by(auto, t0)
        cg: psum(lambda i: 1 / (real(i) + 1) * (y(i) - mu), n) == psum(lambda k: x(k) / b(k), n) = L.psum_cong(t)
        back: psum(lambda i: 1 / (real(i) + 1) * (y(i) - mu), n) == psum(lambda k: x(k) / b(k), n) = cg
    lim: seq_lim(lambda n: psum(lambda k: x(k) / b(k), n), s) = L.seq_lim_same(hs, back)
    kr: seq_lim(lambda n: psum(x, n) / b(n), 0) = L.mlim_kronecker(pos, mono, unb, lim)
    sh: seq_lim(lambda n: psum(x, n) / real(n), 0) = L.mlim_shift_average(kr)
    k1: seq_lim(lambda n: mu, mu) = L.seq_lim_const
    k2: seq_lim(lambda n: psum(x, n) / real(n) + mu, 0 + mu) = L.seq_lim_add(sh, k1)
    for n in nat:
        if 1 <= n:
            o: 1 <= n
            for k in nat:
                xx0: x(k) == y(k) + -mu = by(ring)
                xx: implies(k < n, x(k) == y(k) + -mu) = by(auto, xx0)
            p0: psum(x, n) == psum(lambda k: y(k) + -mu, n) = L.psum_cong(xx)
            p01: psum(lambda k: y(k) + -mu, n) == psum(y, n) + psum(lambda k: -mu, n) = L.psum_add
            p2: psum(lambda k: -mu, n) == real(n) * (-mu) = L.mlim_psum_const
            rn: 1 <= real(n) = by(arith, o)
            nz: ~(real(n) == 0) = linarith(rn)
            p2b: real(n) * (-mu) == -(real(n) * mu) = by(ring)
            p3: psum(x, n) == psum(y, n) - real(n) * mu = linarith(p0, p01, p2, p2b)
            rp: 0 < real(n) = linarith(rn)
            p5: psum(x, n) / real(n) + mu == psum(y, n) / real(n) = L.mlim_shift_value(p3, rp)
        e: implies(1 <= n, psum(x, n) / real(n) + mu == psum(y, n) / real(n)) = auto
    z: 0 + mu == mu = by(ring)
    return L.seq_lim_ofI(k2, e, z)


@theorem(theory='martingale_limits')
def mlim_lln_ae(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], mu: real, v: Fn[nat, real], K: real):
    "Redig, section 8.1: the averages of independent variables with bounded variances tend to the mean almost surely."
    x, h, hv, hk = given(indep(M, P, Y), all(has_expect(M, P, Y(i), mu) for i in nat),
        all(has_expect(M, P, lambda w: (Y(i, w) - mu) * (Y(i, w) - mu), v(i)) for i in nat),
        all(v(i) <= K for i in nat))
    show(P({w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)}) == 1)
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg = L.prob_space_sigma(hp)

    def c(i: nat):
        return 1 / (real(i) + 1)

    mart: martingale(M, P, mlim_past(Y), lambda n, w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) = L.mlim_walk_martingale(x, h, c=c)
    for n in nat:
        sq: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n) * psum(lambda i: c(i) * (Y(i, w) - mu), n), psum(lambda i: c(i) * c(i) * v(i), n)) = L.mlim_walk_square(x, h, hv, c=c, n=n)
    zz: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
    for i in nat:
        hvi: has_expect(M, P, lambda w: (Y(i, w) - mu) * (Y(i, w) - mu), v(i)) = hv
        for w in a:
            nn: real(0) <= (Y(i, w) - mu) * (Y(i, w) - mu) = by(L.real_le_square)
        vpos: 0 <= v(i) = L.expect_mono(zz, hvi, nn)
    l0: v(0) <= K = hk
    p0: 0 <= v(0) = vpos
    K0: 0 <= K = linarith(l0, p0)
    for n in nat:
        for i in nat:
            vi: v(i) <= K = hk
            cc: 0 <= c(i) * c(i) = by(L.real_le_square)
            st: c(i) * c(i) * v(i) <= c(i) * c(i) * K = L.real_le_lmul(cc, vi)
            cm: c(i) * c(i) * K == K * (c(i) * c(i)) = by(ring)
            tm: c(i) * c(i) * v(i) <= K * (c(i) * c(i)) = linarith(st, cm)
        m1: psum(lambda i: c(i) * c(i) * v(i), n) <= psum(lambda i: K * (c(i) * c(i)), n) = L.psum_mono(tm)
        m2: psum(lambda i: K * (c(i) * c(i)), n) == K * psum(lambda i: c(i) * c(i), n) = L.psum_scale
        inv: psum(lambda i: 1 / (real(i) + 1) * (1 / (real(i) + 1)), Suc(n)) <= 2 - 1 / (real(n) + 1) = L.mlim_inverse_squares
        st: psum(lambda i: c(i) * c(i), Suc(n)) == psum(lambda i: c(i) * c(i), n) + c(n) * c(n) = L.psum_def_2
        cn: 0 <= c(n) * c(n) = by(L.real_le_square)
        inv2: psum(lambda i: c(i) * c(i), Suc(n)) <= 2 - 1 / (real(n) + 1) = by(inv)
        ip0: 0 < 1 / (real(n) + 1) = L.small_inverse_pos
        ip: 0 <= 1 / (real(n) + 1) = linarith(ip0)
        two: psum(lambda i: c(i) * c(i), n) <= 2 = linarith(st, cn, inv2, ip)
        m3: K * psum(lambda i: c(i) * c(i), n) <= K * 2 = L.real_le_lmul(K0, two)
        bnd: psum(lambda i: c(i) * c(i) * v(i), n) <= K * 2 = linarith(m1, m2, m3)
    cv: any(random_var(M, Z) and any(has_expect(M, P, lambda w: Z(w) * Z(w), z) for z in real)
        and P({w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}) == 1
        and any(all(has_expect(M, P, lambda w: (Z(w) - psum(lambda i: c(i) * (Y(i, w) - mu), n)) * (Z(w) - psum(lambda i: c(i) * (Y(i, w) - mu), n)), d(n)) for n in nat) and seq_lim(d, 0) for d in mcoeffs)
        for Z in mfuns) = L.ml2_convergence(mart, sq, bnd)
    Z, hZ = choose(cv)
    zrv: random_var(M, Z) = L.conjD1(hZ)
    g1: P({w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}) == 1 = L.conjD1(L.conjD2(L.conjD2(hZ)))
    for n in nat:
        for i in nat:
            ri: random_var(M, Y(i)) = ry
            kc: random_var(M, lambda w: mu) = L.rv_const(sg)
            df: random_var(M, lambda w: Y(i, w) - mu) = L.rv_sub(sg, ri, kc)
            sc: random_var(M, lambda w: c(i) * (Y(i, w) - mu)) = L.rv_scale(sg, df)
            tr: implies(i < n, random_var(M, lambda w: c(i) * (Y(i, w) - mu))) = by(auto, sc)
            tr2: implies(i < n, random_var(M, Y(i))) = by(auto, ri)
        rx: random_var(M, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n)) = L.mlim_rv_psum(sg, tr)
        ry2: random_var(M, lambda w: psum(lambda i: Y(i, w), n)) = L.mlim_rv_psum(sg, tr2)
        r1: random_var(M, lambda w: real_inverse(real(n)) * psum(lambda i: Y(i, w), n)) = L.rv_scale(sg, ry2)
        for w in a:
            dv: psum(lambda i: Y(i, w), n) / real(n) == psum(lambda i: Y(i, w), n) * real_inverse(real(n)) = L.real_divide_def
            cm: real_inverse(real(n)) * psum(lambda i: Y(i, w), n) == psum(lambda i: Y(i, w), n) * real_inverse(real(n)) = by(ring)
            eq: real_inverse(real(n)) * psum(lambda i: Y(i, w), n) == psum(lambda i: Y(i, w), n) / real(n) = by(auto, dv, cm)
        rav: random_var(M, lambda w: psum(lambda i: Y(i, w), n) / real(n)) = L.rv_same(r1, eq)
    kmu: random_var(M, lambda w: mu) = L.rv_const(sg)
    gm: {w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))} in M = L.event_seq_lim(sg, rx, zrv)
    am: {w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)} in M = L.event_seq_lim(sg, rav, kmu)
    for w in a:
        m1: (w in {w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}) == seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w)) = L.member_collect
        m2: (w in {w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)}) == seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu) = L.member_collect
        if w in {w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}:
            y: w in {w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}
            sl: seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w)) = by(m1, y)
            ex: any(seq_lim(lambda n: psum(lambda i: 1 / (real(i) + 1) * (Y(i, w) - mu), n), s) for s in real) = by(sl, witness=Z(w))
            res: seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu) = L.mlim_average_limit(ex)
            y2: w in {w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)} = by(m2, res)
        sub: implies(w in {w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}, w in {w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)}) = auto
    low: P({w for w in a if seq_lim(lambda n: psum(lambda i: c(i) * (Y(i, w) - mu), n), Z(w))}) <= P({w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)}) = L.prob_mono(hp, gm, am, sub)
    d = L.prob_space_def(hp)
    un: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(sg))
    for w in a:
        iu: w in Set[a].univ = L.member_univ
        sb: implies(w in {w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)}, w in Set[a].univ) = by(auto, iu)
    up: P({w for w in a if seq_lim(lambda n: psum(lambda i: Y(i, w), n) / real(n), mu)}) <= P(Set[a].univ) = L.prob_mono(hp, am, un, sb)
    for w in a:
        iu: w in Set[a].univ = L.member_univ
    one: P(Set[a].univ) == 1 = L.prob_all(hp, iu)
    return linarith(g1, low, up, one)


@theorem(theory='martingale_limits')
def mlim_square_of(p: real, q: real):
    h = given(p == q)
    show(p * p == q * q)
    return by(auto, h)


@theorem(theory='martingale_limits')
def mlim_times(p: real, q: real, r: real):
    h = given(p == q)
    show(p * r == q * r)
    return by(auto, h)


@theorem(theory='martingale_limits')
def mlim_square_shift(p: real, mu: real):
    h = given(p == 0)
    show((p - mu) * (p - mu) == (0 - mu) * (0 - mu))
    return by(auto, h)


@theorem(theory='martingale_limits')
def mlim_over_square(x: real, n: real):
    "The square of an average."
    h = given(0 < n)
    show((x / n) * (x / n) == (1 / (n * n)) * (x * x))
    nn: 0 < n * n = L.real_lt_mul(h, h)
    nz: ~(n == 0) = linarith(h)
    nnz: ~(n * n == 0) = linarith(nn)
    a1: x / n * n == x = by(L.real_div_rmul, nz)
    a2: (1 / (n * n)) * (n * n) == 1 = by(L.real_div_rmul, nnz)
    e1: ((x / n) * (x / n)) * (n * n) == (x / n * n) * (x / n * n) = by(ring)
    e2: (x / n * n) * (x / n * n) == x * x = L.mlim_square_of(a1)
    e3: ((1 / (n * n)) * (x * x)) * (n * n) == (x * x) * ((1 / (n * n)) * (n * n)) = by(ring)
    e4: (x * x) * ((1 / (n * n)) * (n * n)) == (x * x) * 1 == x * x = by(a2, ring)
    same: ((x / n) * (x / n)) * (n * n) == ((1 / (n * n)) * (x * x)) * (n * n) = linarith(e1, e2, e3, e4)
    s2: (n * n) * ((x / n) * (x / n)) == (n * n) * ((1 / (n * n)) * (x * x)) = by(same, arith)
    return by(L.real_eq_lcancel, nnz, s2)


@theorem(theory='martingale_limits')
def mlim_div_zero(p: real, q: real):
    h = given(p == 0)
    show(p / q == 0)
    a1: p / q == p * real_inverse(q) = L.real_divide_def
    b: p * real_inverse(q) == 0 * real_inverse(q) == 0 = by(h, ring)
    return by(a1, b)


@theorem(theory='martingale_limits')
def mlim_times_inverse(E: real, S: real, q: real):
    h, nz = given(E == (1 / q) * S, ~(q == 0))
    show(E * q == S)
    a1: (1 / q) * q == 1 = by(L.real_div_rmul, nz)
    e1: E * q == (1 / q) * S * q == ((1 / q) * q) * S = by(h, ring)
    e2: ((1 / q) * q) * S == 1 * S == S = by(a1, ring)
    return linarith(e1, e2)


@theorem(theory='martingale_limits')
def mlim_variance_step(K: real, e: real, r: real, S: real, E: real):
    K0, pe, r1, low, up, ev, small = given(0 <= K, 0 < e, 1 <= r, 0 <= S, S <= r * K, E == (1 / (r * r)) * S, 1 / (r + 1) < e / (2 * K + 1))
    show(abs(E - 0) < e)
    rp: 0 < r = linarith(r1)
    rr: 0 < r * r = L.real_lt_mul(rp, rp)
    nz: ~(r * r == 0) = linarith(rr)
    A: E * (r * r) == S = by(L.mlim_times_inverse, ev, nz)
    k2: 0 < 2 * K + 1 = linarith(K0)
    r2: 0 < r + 1 = linarith(r1)
    s1a: (1 / (r + 1) < e / (2 * K + 1)) == (1 < e / (2 * K + 1) * (r + 1)) = L.real_lt_ldiv_eq(r2)
    s1: 1 < e / (2 * K + 1) * (r + 1) = by(s1a, small)
    nzk: ~(2 * K + 1 == 0) = linarith(k2)
    dk: e / (2 * K + 1) * (2 * K + 1) == e = by(L.real_div_rmul, nzk)
    d0: 0 < e / (2 * K + 1) * (r + 1) - 1 = linarith(s1)
    s2: 0 < (e / (2 * K + 1) * (r + 1) - 1) * (2 * K + 1) = L.real_lt_mul(d0, k2)
    s3: (e / (2 * K + 1) * (r + 1) - 1) * (2 * K + 1) == (e / (2 * K + 1) * (2 * K + 1)) * (r + 1) - (2 * K + 1) = by(ring)
    s4: (e / (2 * K + 1) * (2 * K + 1)) * (r + 1) == e * (r + 1) = L.mlim_times(dk)
    s5: 2 * K + 1 < e * (r + 1) = linarith(s2, s3, s4)
    le2: r + 1 <= 2 * r = linarith(r1)
    pe0: 0 <= e = linarith(pe)
    s6: e * (r + 1) <= e * (2 * r) = L.real_le_lmul(pe0, le2)
    s7: e * (2 * r) == 2 * (e * r) = by(ring)
    s8: K < e * r = linarith(s5, s6, s7)
    g0: 0 < e * r - K = linarith(s8)
    s9: 0 < r * (e * r - K) = L.real_lt_mul(rp, g0)
    s10: r * (e * r - K) == e * (r * r) - r * K = by(ring)
    B: E * (r * r) < e * (r * r) = linarith(A, up, s9, s10)
    if e <= E:
        big: e <= E
        rr0: 0 <= r * r = linarith(rr)
        m: (r * r) * e <= (r * r) * E = L.real_le_lmul(rr0, big)
        c1: (r * r) * e == e * (r * r) = by(ring)
        c2: (r * r) * E == E * (r * r) = by(ring)
        bad: False = linarith(m, c1, c2, B)
    ne: ~(e <= E) = by(auto, bad)
    Elt: E < e = linarith(ne)
    if E < 0:
        neg: E < 0
        np: 0 < -E = linarith(neg)
        pp: 0 < (-E) * (r * r) = L.real_lt_mul(np, rr)
        c3: (-E) * (r * r) == -(E * (r * r)) = by(ring)
        bad2: False = linarith(pp, c3, A, low)
    ne2: ~(E < 0) = by(auto, bad2)
    Ege: 0 <= E = linarith(ne2)
    return by(Elt, Ege, arith)


@theorem(theory='martingale_limits')
def mlim_variance_limit(v: Fn[nat, real], E: Fn[nat, real], K: real):
    hk, K0, vp, hE = given(all(v(i) <= K for i in nat), 0 <= K, all(0 <= v(i) for i in nat),
        all(implies(~(n == 0), E(n) == (1 / (real(n) * real(n))) * psum(v, n)) for n in nat))
    show(seq_lim(E, 0))
    for e in real:
        if 0 < e:
            pe: 0 < e
            k2: 0 < 2 * K + 1 = linarith(K0)
            q: 0 < e / (2 * K + 1) = by(arith, pe, k2)
            ex: any(all(implies(N <= n, 1 / (real(n) + 1) < e / (2 * K + 1)) for n in nat) for N in nat) = L.small_inverse(q)
            N, hN = choose(ex)
            for n in nat:
                if max(N, 1) <= n:
                    mx: max(N, 1) <= n
                    on: N <= n = linarith(mx)
                    o1: 1 <= n = linarith(mx)
                    nz: ~(n == 0) = linarith(o1)
                    rn: 1 <= real(n) = by(arith, o1)
                    rp: 0 < real(n) = linarith(rn)
                    small: 1 / (real(n) + 1) < e / (2 * K + 1) = by(hN, on)
                    low: 0 <= psum(v, n) = L.psum_nonneg(vp)
                    for i in nat:
                        vi: v(i) <= K = hk
                        t: v(i) <= K = vi
                    m1: psum(v, n) <= psum(lambda i: K, n) = L.psum_mono(t)
                    m2: psum(lambda i: K, n) == real(n) * K = L.mlim_psum_const
                    up: psum(v, n) <= real(n) * K = linarith(m1, m2)
                    ev: E(n) == (1 / (real(n) * real(n))) * psum(v, n) = by(hE, nz)
                    bnd: abs(E(n) - 0) < e = L.mlim_variance_step(K, e, real(n), psum(v, n), E(n), K0, pe, rn, low, up, ev, small)
                res: implies(max(N, 1) <= n, abs(E(n) - 0) < e) = auto
            ex2: any(all(implies(L1 <= n, abs(E(n) - 0) < e) for n in nat) for L1 in nat) = by(res, witness=max(N, 1))
        all_e: implies(0 < e, any(all(implies(L1 <= n, abs(E(n) - 0) < e) for n in nat) for L1 in nat)) = auto
    d = L.seq_lim_def(E, 0)
    return by(d, all_e)


@theorem(theory='martingale_limits')
def mlim_lln_l2(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], mu: real, v: Fn[nat, real], K: real):
    "Redig, section 8.1: the averages of independent variables with bounded variances tend to the mean in L^2."
    x, h, hv, hk = given(indep(M, P, Y), all(has_expect(M, P, Y(i), mu) for i in nat),
        all(has_expect(M, P, lambda w: (Y(i, w) - mu) * (Y(i, w) - mu), v(i)) for i in nat),
        all(v(i) <= K for i in nat))
    show(any(all(has_expect(M, P, lambda w: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu), d(n)) for n in nat) and seq_lim(d, 0) for d in mcoeffs))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    zz: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
    for i in nat:
        hvi: has_expect(M, P, lambda w: (Y(i, w) - mu) * (Y(i, w) - mu), v(i)) = hv
        for w in a:
            nn: real(0) <= (Y(i, w) - mu) * (Y(i, w) - mu) = by(L.real_le_square)
        vpos: 0 <= v(i) = L.expect_mono(zz, hvi, nn)
    l0: v(0) <= K = hk
    p0: 0 <= v(0) = vpos
    K0: 0 <= K = linarith(l0, p0)

    def E(n: nat):
        return mu * mu if n == 0 else (1 / (real(n) * real(n))) * psum(v, n)

    for n in nat:
        if n == 0:
            z: n == 0
            d0: E(n) == mu * mu = L.if_P(z)
            r0: real(n) == 0 = L.cexp_of_nat_0(z)
            for w in a:
                s0: psum(lambda i: Y(i, w), 0) == 0 = L.psum_def_1
                s1: psum(lambda i: Y(i, w), n) == 0 = by(s0, z)
                av: psum(lambda i: Y(i, w), n) / real(n) == 0 = L.mlim_div_zero(s1)
                sq: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu) == (0 - mu) * (0 - mu) = L.mlim_square_shift(av)
                sq2: (0 - mu) * (0 - mu) == mu * mu = by(ring)
                eq: mu * mu == (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu) = linarith(sq, sq2)
            cm: has_expect(M, P, lambda w: mu * mu, mu * mu) = L.expect_const(hp)
            back: mu * mu == E(n) = by(d0)
            r: has_expect(M, P, lambda w: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu), E(n)) = L.expect_same(cm, eq, back)
        else:
            z: ~(n == 0)
            d1: E(n) == (1 / (real(n) * real(n))) * psum(v, n) = L.if_not_P(z)
            pos: 1 <= n = linarith(z)
            rn: 1 <= real(n) = by(arith, pos)
            rp: 0 < real(n) = linarith(rn)

            def c(i: nat):
                return real(1)

            sqw: has_expect(M, P, lambda w: psum(lambda i: c(i) * (Y(i, w) - mu), n) * psum(lambda i: c(i) * (Y(i, w) - mu), n), psum(lambda i: c(i) * c(i) * v(i), n)) = L.mlim_walk_square(x, h, hv, c=c, n=n)
            for i in nat:
                t0: c(i) * c(i) * v(i) == v(i) = by(ring)
                t: implies(i < n, c(i) * c(i) * v(i) == v(i)) = by(auto, t0)
            sv: psum(lambda i: c(i) * c(i) * v(i), n) == psum(v, n) = L.psum_cong(t)
            for w in a:
                for i in nat:
                    u0: c(i) * (Y(i, w) - mu) == Y(i, w) + -mu = by(ring)
                    u: implies(i < n, c(i) * (Y(i, w) - mu) == Y(i, w) + -mu) = by(auto, u0)
                p0x: psum(lambda i: c(i) * (Y(i, w) - mu), n) == psum(lambda i: Y(i, w) + -mu, n) = L.psum_cong(u)
                p1: psum(lambda i: Y(i, w) + -mu, n) == psum(lambda i: Y(i, w), n) + psum(lambda i: -mu, n) = L.psum_add
                p2: psum(lambda i: -mu, n) == real(n) * (-mu) = L.mlim_psum_const
                p2b: real(n) * (-mu) == -(real(n) * mu) = by(ring)
                p3: psum(lambda i: c(i) * (Y(i, w) - mu), n) == psum(lambda i: Y(i, w), n) - real(n) * mu = linarith(p0x, p1, p2, p2b)
                sh: psum(lambda i: c(i) * (Y(i, w) - mu), n) / real(n) + mu == psum(lambda i: Y(i, w), n) / real(n) = L.mlim_shift_value(p3, rp)
                av: psum(lambda i: Y(i, w), n) / real(n) - mu == psum(lambda i: c(i) * (Y(i, w) - mu), n) / real(n) = linarith(sh)
                sq1: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu) == (psum(lambda i: c(i) * (Y(i, w) - mu), n) / real(n)) * (psum(lambda i: c(i) * (Y(i, w) - mu), n) / real(n)) = L.mlim_square_of(av)
                sq2: (psum(lambda i: c(i) * (Y(i, w) - mu), n) / real(n)) * (psum(lambda i: c(i) * (Y(i, w) - mu), n) / real(n)) == (1 / (real(n) * real(n))) * (psum(lambda i: c(i) * (Y(i, w) - mu), n) * psum(lambda i: c(i) * (Y(i, w) - mu), n)) = L.mlim_over_square(rp, x=psum(lambda i: c(i) * (Y(i, w) - mu), n), n=real(n))
                eq: (1 / (real(n) * real(n))) * (psum(lambda i: c(i) * (Y(i, w) - mu), n) * psum(lambda i: c(i) * (Y(i, w) - mu), n)) == (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu) = linarith(sq1, sq2)
            sc: has_expect(M, P, lambda w: (1 / (real(n) * real(n))) * (psum(lambda i: c(i) * (Y(i, w) - mu), n) * psum(lambda i: c(i) * (Y(i, w) - mu), n)), (1 / (real(n) * real(n))) * psum(lambda i: c(i) * c(i) * v(i), n)) = L.expect_scale(sqw)
            val: (1 / (real(n) * real(n))) * psum(lambda i: c(i) * c(i) * v(i), n) == E(n) = by(d1, sv)
            r: has_expect(M, P, lambda w: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu), E(n)) = L.expect_same(sc, eq, val)
        r: has_expect(M, P, lambda w: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu), E(n)) = auto
    for n in nat:
        if ~(n == 0):
            nz2: ~(n == 0)
            dn: E(n) == (1 / (real(n) * real(n))) * psum(v, n) = L.if_not_P(nz2)
        hE: implies(~(n == 0), E(n) == (1 / (real(n) * real(n))) * psum(v, n)) = auto
    lim: seq_lim(E, 0) = L.mlim_variance_limit(hk, K0, vpos, hE)
    both: all(has_expect(M, P, lambda w: (psum(lambda i: Y(i, w), n) / real(n) - mu) * (psum(lambda i: Y(i, w), n) / real(n) - mu), E(n)) for n in nat) and seq_lim(E, 0) = by(auto, r, lim)
    return by(both, witness=E)


# ---------------------------------------------------------------- Section 9: reversed martingales

@theorem(theory='martingale_limits')
def mlim_down_by(G: Fn[nat, Set[Set[a]]], A: Set[a], m: nat, d: nat):
    "Going down d steps in a decreasing sequence of sigma algebras."
    hd = given(all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat))
    show(implies(A in G(m + d), A in G(m)))
    match d:
        case 0:
            z: m + 0 == m = linarith
            if A in G(m + 0):
                ha: A in G(m + 0)
                r: A in G(m) = by(ha, z)
            r: implies(A in G(m + 0), A in G(m)) = auto
        case Suc(j):
            z: m + Suc(j) == Suc(m + j) = linarith
            ih: implies(A in G(m + j), A in G(m)) = mlim_down_by(G, A, m, j)
            if A in G(m + Suc(j)):
                ha: A in G(m + Suc(j))
                ha1: A in G(Suc(m + j)) = by(ha, z)
                z2: Suc(m + j) == m + j + 1 = linarith
                ha2: A in G(m + j + 1) = by(z2, ha1)
                st: A in G(m + j) = by(hd, ha2)
                r: A in G(m) = by(ih, st)
            r: implies(A in G(m + Suc(j)), A in G(m)) = auto


@theorem(theory='martingale_limits')
def mlim_down(G: Fn[nat, Set[Set[a]]], A: Set[a], m: nat, n: nat):
    "A decreasing sequence of sigma algebras."
    hd, le, ha = given(all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat), m <= n, A in G(n))
    show(A in G(m))
    z: m + (n - m) == n = linarith(le)
    h2: A in G(m + (n - m)) = by(ha, z)
    return L.mlim_down_by(hd, h2, G=G, A=A, m=m, d=n - m)


@theorem(theory='martingale_limits')
def mlim_rv_up_sigma(F: Set[Set[a]], H: Set[Set[a]], X: Fn[a, real]):
    "A variable of a smaller sigma algebra is one of a larger."
    rx, sub = given(random_var(F, X), all(implies(B in F, B in H) for B in msets))
    show(random_var(H, X))
    for c in real:
        e: {w for w in a if X(w) <= c} in F = L.rv_le(rx)
        r: {w for w in a if X(w) <= c} in H = by(sub, e)
    d = L.random_var_def(H, X)
    return by(d, r)


@theorem(theory='martingale_limits')
def mlim_cond_expect_expect(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], Z: Fn[a, real], X: Fn[a, real], z: real):
    "A conditional expectation of an integrable variable is integrable."
    hz, c = given(has_expect(M, P, Z, z), has_cond_expect(M, M, P, F, Z, X))
    show(has_expect(M, P, X, z))
    return L.cond_expect_mean(c, hz)


@theorem(theory='martingale_limits')
def mlim_tower_down(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], H: Set[Set[a]], Z: Fn[a, real], U: Fn[a, real], V: Fn[a, real], z: real):
    "For H inside F the conditional expectation given H of E(Z | F) is E(Z | H)."
    hz, cu, cv, sub = given(has_expect(M, P, Z, z), has_cond_expect(M, M, P, F, Z, U), has_cond_expect(M, M, P, H, Z, V), all(implies(B in H, B in F) for B in msets))
    show(has_cond_expect(M, M, P, H, U, V))
    hp: prob_space(M, P) = L.expect_space(hz)
    cp = L.cond_expect_parts(cv)
    s: sigma_algebra(H) = L.conjD1(cp)
    am: all(implies(A in H, A in M) for A in msets) = L.conjD1(L.conjD2(cp))
    rv: random_var(H, V) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
    ue: has_expect(M, P, U, z) = L.mlim_cond_expect_expect(hz, cu)
    ex: any(has_cond_expect(M, M, P, H, U, W) for W in mfuns) = L.cond_expect_exists(ue, s, am)
    W, hW = choose(ex)
    t: has_cond_expect(M, M, P, H, Z, W) = L.cond_expect_tower(cu, hW, sub)
    N, hN = choose(L.cond_expect_unique(t, cv))
    nH: N in H = L.conjD1(hN)
    nM: N in M = L.conjD1(L.conjD2(hN))
    zz: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
    eq: all(implies(~(w in N), W(w) == V(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN)))
    return L.cond_expect_ae_change(hp, hW, rv, nM, zz, eq)


@theorem(theory='martingale_limits')
def mlim_max_right(m: nat, k: nat):
    c = given(m <= k)
    show(max(m, k) == k)
    d: max(m, k) == (k if m <= k else m) = L.max_def
    e: (k if m <= k else m) == k = L.if_P(c)
    return by(d, e)


@theorem(theory='martingale_limits')
def mlim_max_left(k: nat, m: nat):
    c = given(k <= m)
    show(max(m, k) == m)
    d: max(m, k) == (k if m <= k else m) = L.max_def
    if m <= k:
        h: m <= k
        eq: k == m = linarith(c, h)
        e: (k if m <= k else m) == k = L.if_P(h)
        r: max(m, k) == m = by(d, e, eq)
    else:
        h: ~(m <= k)
        e: (k if m <= k else m) == m = L.if_not_P(h)
        r: max(m, k) == m = by(d, e)
    return r


@theorem(theory='martingale_limits')
def mlim_index(m: nat, n: nat, j: nat):
    "The times of a sequence run backwards from n to m."
    mn = given(m <= n)
    show((max(m, n - j) <= n) and (max(m, n - Suc(j)) <= max(m, n - j)))
    a1: n - j <= n = by(arith)
    a2: n - Suc(j) <= n - j = by(arith)
    if m <= n - j:
        c: m <= n - j
        e1: max(m, n - j) == n - j = L.mlim_max_right(c)
        r1: max(m, n - j) <= n = linarith(e1, a1)
        if m <= n - Suc(j):
            d: m <= n - Suc(j)
            e2: max(m, n - Suc(j)) == n - Suc(j) = L.mlim_max_right(d)
            q: max(m, n - Suc(j)) <= max(m, n - j) = linarith(e1, e2, a2)
        else:
            d: ~(m <= n - Suc(j))
            d2: n - Suc(j) <= m = linarith(d)
            e2: max(m, n - Suc(j)) == m = L.mlim_max_left(d2)
            q: max(m, n - Suc(j)) <= max(m, n - j) = linarith(e1, e2, c)
        q: max(m, n - Suc(j)) <= max(m, n - j) = auto
        both: (max(m, n - j) <= n) and (max(m, n - Suc(j)) <= max(m, n - j)) = L.conjI(r1, q)
    else:
        c: ~(m <= n - j)
        c2: n - j <= m = linarith(c)
        e1: max(m, n - j) == m = L.mlim_max_left(c2)
        d2: n - Suc(j) <= m = linarith(a2, c2)
        e2: max(m, n - Suc(j)) == m = L.mlim_max_left(d2)
        r1: max(m, n - j) <= n = linarith(e1, mn)
        q: max(m, n - Suc(j)) <= max(m, n - j) = linarith(e1, e2)
        both: (max(m, n - j) <= n) and (max(m, n - Suc(j)) <= max(m, n - j)) = L.conjI(r1, q)
    return both


@theorem(theory='martingale_limits')
def mlim_reverse_martingale(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], z: real, m: nat, n: nat):
    "A reversed martingale, run backwards between two times, is a martingale."
    hz, sm, sg, sub, hd, hc, mn = given(has_expect(M, P, Z, z), sigma_algebra(M), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat), m <= n)
    show(martingale(M, P, lambda j: G(max(m, n - j)), lambda j, w: X(max(m, n - j), w) - X(n, w)))
    hp: prob_space(M, P) = L.expect_space(hz)

    def I(j: nat):
        return max(m, n - j)

    def H(j: nat):
        return G(I(j))

    def V(j: nat, w: a):
        return X(I(j), w) - X(n, w)

    for j in nat:
        ix: (I(j) <= n) and (I(Suc(j)) <= I(j)) = L.mlim_index(mn, m=m, n=n, j=j)
        le1: I(j) <= n = L.conjD1(ix)
        le2: I(Suc(j)) <= I(j) = L.conjD2(ix)
        hs: sigma_algebra(H(j)) = sg
        ci0: has_cond_expect(M, M, P, H(j), Z, X(I(j))) = hc
        f2: all(implies(B in H(j), B in M) for B in msets) = L.conjD1(L.conjD2(L.cond_expect_parts(ci0)))
        for B in msets:
            if B in H(j):
                y: B in H(j)
                up: B in H(Suc(j)) = L.mlim_down(hd, le2, y, G=G, A=B, m=I(Suc(j)), n=I(j))
            f3: implies(B in H(j), B in H(Suc(j))) = auto
    fil: filtration(M, H) = by(auto, L.filtration_def(M, H), sm, hs, f2, f3)
    for j in nat:
        hs2: sigma_algebra(H(j)) = sg
        ix: (I(j) <= n) and (I(Suc(j)) <= I(j)) = L.mlim_index(mn, m=m, n=n, j=j)
        le1: I(j) <= n = L.conjD1(ix)
        for B in msets:
            if B in G(n):
                y: B in G(n)
                r: B in H(j) = L.mlim_down(hd, le1, y, G=G, A=B, m=I(j), n=n)
            nsub: implies(B in G(n), B in H(j)) = auto
        ci: has_cond_expect(M, M, P, H(j), Z, X(I(j))) = hc
        cn: has_cond_expect(M, M, P, G(n), Z, X(n)) = hc
        ri: random_var(H(j), X(I(j))) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.cond_expect_parts(ci))))))
        rn0: random_var(G(n), X(n)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.cond_expect_parts(cn))))))
        rn1: random_var(H(j), X(n)) = L.mlim_rv_up_sigma(rn0, nsub)
        rvv: random_var(H(j), lambda w: X(I(j), w) - X(n, w)) = L.rv_sub(hs2, ri, rn1)
        ei: has_expect(M, P, X(I(j)), z) = L.mlim_cond_expect_expect(hz, ci)
        en: has_expect(M, P, X(n), z) = L.mlim_cond_expect_expect(hz, cn)
        ev: has_expect(M, P, lambda w: X(I(j), w) - X(n, w), z - z) = L.expect_sub(ei, en)
        exv: any(has_expect(M, P, lambda w: X(I(j), w) - X(n, w), r) for r in real) = by(ev, witness=z - z)
    for j in nat:
        hs3: sigma_algebra(H(j)) = sg
        ix: (I(j) <= n) and (I(Suc(j)) <= I(j)) = L.mlim_index(mn, m=m, n=n, j=j)
        le1: I(j) <= n = L.conjD1(ix)
        le2: I(Suc(j)) <= I(j) = L.conjD2(ix)
        for B in msets:
            if B in H(j):
                y: B in H(j)
                up: B in H(Suc(j)) = L.mlim_down(hd, le2, y, G=G, A=B, m=I(Suc(j)), n=I(j))
            down: implies(B in H(j), B in H(Suc(j))) = auto
        ci: has_cond_expect(M, M, P, H(j), Z, X(I(j))) = hc
        cs: has_cond_expect(M, M, P, H(Suc(j)), Z, X(I(Suc(j)))) = hc
        cn: has_cond_expect(M, M, P, G(n), Z, X(n)) = hc
        hm: all(implies(B in H(j), B in M) for B in msets) = L.conjD1(L.conjD2(L.cond_expect_parts(ci)))
        t: has_cond_expect(M, M, P, H(j), X(I(Suc(j))), X(I(j))) = L.mlim_tower_down(hz, cs, ci, down)
        for B in msets:
            if B in G(n):
                y: B in G(n)
                r: B in H(j) = L.mlim_down(hd, le1, y, G=G, A=B, m=I(j), n=n)
            nsub: implies(B in G(n), B in H(j)) = auto
        rn0: random_var(G(n), X(n)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.cond_expect_parts(cn))))))
        rn1: random_var(H(j), X(n)) = L.mlim_rv_up_sigma(rn0, nsub)
        en: has_expect(M, P, X(n), z) = L.mlim_cond_expect_expect(hz, cn)
        io: has_integral_on(M, M, P, X(n), z) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M, P, X(n), z), en)
        self_: has_cond_expect(M, M, P, H(j), X(n), X(n)) = L.cond_expect_self(hs3, hm, L.conjD1(io), rn1)
        neg: has_cond_expect(M, M, P, H(j), lambda w: -1 * X(n, w), lambda w: -1 * X(n, w)) = L.cond_expect_scale(self_)
        sum_: has_cond_expect(M, M, P, H(j), lambda w: X(I(Suc(j)), w) + -1 * X(n, w), lambda w: X(I(j), w) + -1 * X(n, w)) = L.cond_expect_add(t, neg)
        for w in a:
            e1: X(I(Suc(j)), w) + -1 * X(n, w) == X(I(Suc(j)), w) - X(n, w) = by(ring)
            e2: X(I(j), w) + -1 * X(n, w) == X(I(j), w) - X(n, w) = by(ring)
        ce: has_cond_expect(M, M, P, H(j), lambda w: X(I(Suc(j)), w) - X(n, w), lambda w: X(I(j), w) - X(n, w)) = L.cond_expect_same(sum_, e1, e2)
    cond: filtration(M, H) and all(random_var(H(j), lambda w: X(I(j), w) - X(n, w)) for j in nat) and all(any(has_expect(M, P, lambda w: X(I(j), w) - X(n, w), r) for r in real) for j in nat) and all(has_cond_expect(M, M, P, H(j), lambda w: X(I(Suc(j)), w) - X(n, w), lambda w: X(I(j), w) - X(n, w)) for j in nat) = by(auto, fil, rvv, exv, ce)
    eq = L.martingale_cond_expect(M, P, H, V)
    return by(auto, eq, cond)


@theorem(theory='martingale_limits')
def mlim_event_window(M: Set[Set[a]], X: Fn[nat, a, real], c: real, m: nat, n: nat):
    "The event that the path moves at least c from time m, before time n."
    sg, rv = given(sigma_algebra(M), all(random_var(M, X(k)) for k in nat))
    show({w for w in a if any(m <= k and k <= n and c <= abs(X(k, w) - X(m, w)) for k in nat)} in M)

    def Q(k: nat, w: a):
        return m <= k and k <= n and c <= abs(X(k, w) - X(m, w))

    for k in nat:
        rk: random_var(M, X(k)) = rv
        rm: random_var(M, X(m)) = rv
        rd: random_var(M, lambda w: abs(X(k, w) - X(m, w))) = L.rv_abs(sg, L.rv_sub(sg, rk, rm))
        e1: {w for w in a if m <= k} in M = L.event_const(sg, c=m <= k)
        e2: {w for w in a if k <= n} in M = L.event_const(sg, c=k <= n)
        e3: {w for w in a if c <= abs(X(k, w) - X(m, w))} in M = L.rv_ge(sg, rd, c=c)
        q: {w for w in a if Q(k, w)} in M = L.event_and(sg, e1, L.event_and(sg, e2, e3))
    r: {w for w in a if any(Q(k, w) for k in nat)} in M = L.event_ex(sg, q)
    return r


@theorem(theory='martingale_limits')
def mlim_ae_cauchy(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real]):
    "A sequence whose later oscillations are unlikely converges almost surely."
    hp, rv, hc = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat),
        all(all(implies(0 < e, implies(0 < d, any(all(P({w for w in a if any(m <= k and k <= n and e <= abs(X(k, w) - X(m, w)) for k in nat)}) <= d for n in nat) for m in nat))) for d in real) for e in real))
    show(P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1)
    sg = L.prob_space_sigma(hp)

    C = {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}

    cm: {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)} in M = L.event_converges(sg, rv)

    def e(k: nat):
        return real(1) / (real(k) + 1)

    def E(k: nat, m: nat, n: nat):
        return {w for w in a if any(m <= j and j <= n and e(k) <= abs(X(j, w) - X(m, w)) for j in nat)}

    def U(k: nat, m: nat):
        return {w for w in a if any(m <= j and e(k) <= abs(X(j, w) - X(m, w)) for j in nat)}

    def B(k: nat):
        return {w for w in a if all(w in U(k, m) for m in nat)}

    for k in nat:
        ep: 0 < e(k) = L.small_inverse_pos
        for m in nat:
            for n in nat:
                emn: E(k, m, n) in M = L.mlim_event_window(sg, rv, c=e(k), m=m, n=n)
                for w in a:
                    m1: (w in E(k, m, n)) == any(m <= j and j <= n and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = L.member_collect
                    m2: (w in E(k, m, Suc(n))) == any(m <= j and j <= Suc(n) and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = L.member_collect
                    if w in E(k, m, n):
                        y: w in E(k, m, n)
                        ex1: any(m <= j and j <= n and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = by(auto, m1, y)
                        j, hj = choose(ex1)
                        j1: m <= j = L.conjD1(hj)
                        j2: j <= n = L.conjD1(L.conjD2(hj))
                        j3: e(k) <= abs(X(j, w) - X(m, w)) = L.conjD2(L.conjD2(hj))
                        j4: j <= Suc(n) = linarith(j2)
                        cj: (m <= j) and (j <= Suc(n)) and (e(k) <= abs(X(j, w) - X(m, w))) = by(auto, j1, j4, j3)
                        ex2: any(m <= j and j <= Suc(n) and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = by(cj, witness=j)
                        z: w in E(k, m, Suc(n)) = by(auto, m2, ex2)
                    up: implies(w in E(k, m, n), w in E(k, m, Suc(n))) = auto
            for w in a:
                mu_: (w in U(k, m)) == any(m <= j and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = L.member_collect
                if w in U(k, m):
                    y: w in U(k, m)
                    ex1: any(m <= j and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = by(auto, mu_, y)
                    j, hj = choose(ex1)
                    j1: m <= j = L.conjD1(hj)
                    j3: e(k) <= abs(X(j, w) - X(m, w)) = L.conjD2(hj)
                    jj: j <= j = linarith
                    cj2: (m <= j) and (j <= j) and (e(k) <= abs(X(j, w) - X(m, w))) = by(auto, j1, jj, j3)
                    ex2: any(m <= i and i <= j and e(k) <= abs(X(i, w) - X(m, w)) for i in nat) = by(cj2, witness=j)
                    mm: (w in E(k, m, j)) == any(m <= i and i <= j and e(k) <= abs(X(i, w) - X(m, w)) for i in nat) = L.member_collect
                    z: w in E(k, m, j) = by(auto, mm, ex2)
                    r1: any(w in E(k, m, n) for n in nat) = by(z, witness=j)
                fw: implies(w in U(k, m), any(w in E(k, m, n) for n in nat)) = auto
                if any(w in E(k, m, n) for n in nat):
                    ex3: any(w in E(k, m, n) for n in nat)
                    n, hn = choose(ex3)
                    mn_: (w in E(k, m, n)) == any(m <= j and j <= n and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = L.member_collect
                    ex4: any(m <= j and j <= n and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = by(auto, mn_, hn)
                    j, hj = choose(ex4)
                    j1: m <= j = L.conjD1(hj)
                    j3: e(k) <= abs(X(j, w) - X(m, w)) = L.conjD2(L.conjD2(hj))
                    cj5: (m <= j) and (e(k) <= abs(X(j, w) - X(m, w))) = by(auto, j1, j3)
                    ex5: any(m <= j and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = by(cj5, witness=j)
                    r2: w in U(k, m) = by(auto, mu_, ex5)
                bw: implies(any(w in E(k, m, n) for n in nat), w in U(k, m)) = auto
                iff_: (w in U(k, m)) == any(w in E(k, m, n) for n in nat) = by(auto, fw, bw)
            for n in nat:
                en_: E(k, m, n) in M = emn
                em_: {w for w in a if w in E(k, m, n)} in M = L.event_member(en_)
            ex_: {w for w in a if any(w in E(k, m, n) for n in nat)} in M = L.event_ex(sg, em_)
            for w in a:
                iff2: any(w in E(k, m, n) for n in nat) == (w in U(k, m)) = by(iff_)
            us_: {w for w in a if w in U(k, m)} in M = L.event_same(ex_, iff2)
            um: U(k, m) in M = L.event_set(us_)
        for m in nat:
            umm: {w for w in a if w in U(k, m)} in M = L.event_member(um)
        bm: {w for w in a if all(w in U(k, m) for m in nat)} in M = L.event_all(sg, umm)
        bm2: B(k) in M = bm

        # B k has probability zero
        for d in real:
            if 0 < d:
                dp: 0 < d
                hh: any(all(P({w for w in a if any(m <= j and j <= n and e(k) <= abs(X(j, w) - X(m, w)) for j in nat)}) <= d for n in nat) for m in nat) = by(hc, ep, dp)
                m, hm = choose(hh)
                for n in nat:
                    le_: P(E(k, m, n)) <= d = hm
                    emn2: E(k, m, n) in M = L.mlim_event_window(sg, rv, c=e(k), m=m, n=n)
                for n in nat:
                    for w in a:
                        up2: implies(w in E(k, m, n), w in E(k, m, Suc(n))) = by(auto, up)
                for w in a:
                    iff3: (w in U(k, m)) == any(w in E(k, m, n) for n in nat) = iff_
                lim_ = L.prob_increasing(hp, emn2, up2, iff3, A=lambda n: E(k, m, n), C=U(k, m))
                cl_: seq_lim(lambda n: d, d) = L.seq_lim_const
                pu: P(U(k, m)) <= d = L.seq_lim_le(lim_, cl_, le_)
                for w in a:
                    mb: (w in B(k)) == all(w in U(k, m1) for m1 in nat) = L.member_collect
                    if w in B(k):
                        y: w in B(k)
                        al: all(w in U(k, m1) for m1 in nat) = by(auto, mb, y)
                        z: w in U(k, m) = al
                    sb: implies(w in B(k), w in U(k, m)) = auto
                um2: U(k, m) in M = um
                pb: P(B(k)) <= P(U(k, m)) = L.prob_mono(hp, bm2, um2, sb)
                r: P(B(k)) <= d = linarith(pb, pu)
            pd: implies(0 < d, P(B(k)) <= d) = auto
        nn: 0 <= P(B(k)) = L.prob_nonneg(hp, bm2)
        if 0 < P(B(k)):
            y: 0 < P(B(k))
            half: 0 < P(B(k)) / 2 = linarith(y)
            h2: P(B(k)) <= P(B(k)) / 2 = by(pd, half)
            fls: False = linarith(h2, y)
        no: ~(0 < P(B(k))) = auto
        zero: P(B(k)) == 0 = linarith(no, nn)

    BB = {w for w in a if any(w in B(k) for k in nat)}

    for w in a:
        mbb: (w in BB) == any(w in B(k) for k in nat) = L.member_collect
    for k in nat:
        bk_: {w for w in a if w in B(k)} in M = L.event_member(bm2)
    bbm: BB in M = L.event_ex(sg, bk_)
    for n in nat:
        z0: psum(lambda i: P(B(i)), n) == 0 = L.psum_zero(zero)
        s0: psum(lambda i: P(B(i)), n) <= 0 = linarith(z0)
    pbb: P(BB) <= 0 = L.prob_union_bound(hp, bm2, mbb, s0)

    # off the set of convergence, some B k occurs
    for w in a:
        mc: (w in C) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
        mn_: (w in {w1 for w1 in a if ~(w1 in C)}) == ~(w in C) = L.member_collect
        if w in {w1 for w1 in a if ~(w1 in C)}:
            y: w in {w1 for w1 in a if ~(w1 in C)}
            nc: ~any(seq_lim(lambda n: X(n, w), l) for l in real) = by(auto, mn_, mc, y)
            if ~(w in BB):
                out: ~(w in BB)
                for k in nat:
                    if ~any(~(w in U(k, m)) for m in nat):
                        none: ~any(~(w in U(k, m)) for m in nat)
                        for m in nat:
                            if ~(w in U(k, m)):
                                nu: ~(w in U(k, m))
                                ex0: any(~(w in U(k, m1)) for m1 in nat) = by(nu, witness=m)
                                f0: False = by(auto, ex0, none)
                            wu: w in U(k, m) = auto
                        mb: (w in B(k)) == all(w in U(k, m1) for m1 in nat) = L.member_collect
                        wb: w in B(k) = by(auto, mb, wu)
                        exb: any(w in B(j) for j in nat) = by(wb, witness=k)
                        z: w in BB = by(auto, mbb, exb)
                        f1: False = by(auto, z, out)
                    exm: any(~(w in U(k, m)) for m in nat) = auto
                    m, hm = choose(exm)
                    for n in nat:
                        if m <= n:
                            mn: m <= n
                            if ~(abs(X(n, w) - X(m, w)) <= e(k)):
                                big: ~(abs(X(n, w) - X(m, w)) <= e(k))
                                n3: e(k) <= abs(X(n, w) - X(m, w)) = linarith(big)
                                cj3: (m <= n) and (e(k) <= abs(X(n, w) - X(m, w))) = by(auto, mn, n3)
                                ex3: any(m <= j and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = by(cj3, witness=n)
                                mu_: (w in U(k, m)) == any(m <= j and e(k) <= abs(X(j, w) - X(m, w)) for j in nat) = L.member_collect
                                wu2: w in U(k, m) = by(auto, mu_, ex3)
                                f2: False = by(auto, wu2, hm)
                            sm: abs(X(n, w) - X(m, w)) <= e(k) = auto
                        sm2: implies(m <= n, abs(X(n, w) - X(m, w)) <= real(1) / (real(k) + 1)) = auto
                    cN: any(all(implies(N <= n, abs(X(n, w) - X(N, w)) <= real(1) / (real(k) + 1)) for n in nat) for N in nat) = by(sm2, witness=m)
                cv_: any(seq_lim(lambda n: X(n, w), l) for l in real) = L.seq_lim_cauchy(cN, u=lambda n: X(n, w))
                fl: False = by(auto, cv_, nc)
            z2: w in BB = auto
        sub_: implies(w in {w1 for w1 in a if ~(w1 in C)}, w in BB) = auto
    nm: {w for w in a if ~(w in C)} in M = L.event_not(sg, L.event_member(cm))
    pn: P({w for w in a if ~(w in C)}) <= P(BB) = L.prob_mono(hp, nm, bbm, sub_)
    co: P({w for w in a if ~(w in C)}) == 1 - P(C) = L.prob_compl(hp, cm)
    up_: P(C) <= 1 = L.prob_le_1(hp, cm)
    return linarith(pn, pbb, co, up_)


@theorem(theory='martingale_limits')
def mlim_min_facts(x: real, y: real, c: real, d: real):
    "Truncating from above moves no further apart, and grows with the level."
    cd = given(c <= d)
    show((abs(min(x, c) - min(y, c)) <= abs(x - y)) and (min(x, c) <= min(x, d)) and (min(x, c) <= x))
    mx: min(x, c) == (x if x <= c else c) = L.real_min_def
    my: min(y, c) == (y if y <= c else c) = L.real_min_def
    md: min(x, d) == (x if x <= d else d) = L.real_min_def
    if x <= c:
        h1: x <= c
        e1: min(x, c) == x = by(mx, L.if_P(h1))
        h1d: x <= d = linarith(h1, cd)
        e1d: min(x, d) == x = by(md, L.if_P(h1d))
        q1: min(x, c) <= min(x, d) = linarith(e1, e1d)
        q2: min(x, c) <= x = linarith(e1)
        m1: (min(x, c) <= min(x, d)) and (min(x, c) <= x) = L.conjI(q1, q2)
    else:
        h2: ~(x <= c)
        e2: min(x, c) == c = by(mx, L.if_not_P(h2))
        if x <= d:
            h3: x <= d
            e3: min(x, d) == x = by(md, L.if_P(h3))
            q3: min(x, c) <= min(x, d) = linarith(e2, e3, h2)
            q4: min(x, c) <= x = linarith(e2, h2)
            a1: (min(x, c) <= min(x, d)) and (min(x, c) <= x) = L.conjI(q3, q4)
        else:
            h4: ~(x <= d)
            e4: min(x, d) == d = by(md, L.if_not_P(h4))
            q5: min(x, c) <= min(x, d) = linarith(e2, e4, cd)
            q6: min(x, c) <= x = linarith(e2, h2)
            a2: (min(x, c) <= min(x, d)) and (min(x, c) <= x) = L.conjI(q5, q6)
        m2: (min(x, c) <= min(x, d)) and (min(x, c) <= x) = by(auto, a1, a2)
    mono: (min(x, c) <= min(x, d)) and (min(x, c) <= x) = by(auto, m1, m2)
    if x <= c:
        k1: x <= c
        f1: min(x, c) == x = by(mx, L.if_P(k1))
        if y <= c:
            k2: y <= c
            f2: min(y, c) == y = by(my, L.if_P(k2))
            g1: abs(min(x, c) - min(y, c)) == abs(x - y) = by(f1, f2)
            l1: abs(min(x, c) - min(y, c)) <= abs(x - y) = linarith(g1)
        else:
            k3: ~(y <= c)
            f3: min(y, c) == c = by(my, L.if_not_P(k3))
            g3: abs(min(x, c) - min(y, c)) == abs(x - c) = by(f1, f3)
            ady: abs(x - y) == (x - y if 0 <= x - y else -(x - y)) = L.real_abs_def
            adc: abs(x - c) == (x - c if 0 <= x - c else -(x - c)) = L.real_abs_def
            nx: ~(0 <= x - y) = linarith(k1, k3)
            vy: abs(x - y) == -(x - y) = by(ady, L.if_not_P(nx))
            if 0 <= x - c:
                p0: 0 <= x - c
                vc: abs(x - c) == x - c = by(adc, L.if_P(p0))
                va: abs(x - c) <= abs(x - y) = linarith(vc, vy, p0, k1, k3)
            else:
                p1: ~(0 <= x - c)
                vc2: abs(x - c) == -(x - c) = by(adc, L.if_not_P(p1))
                vb: abs(x - c) <= abs(x - y) = linarith(vc2, vy, k3)
            v: abs(x - c) <= abs(x - y) = by(auto, va, vb)
            l2: abs(min(x, c) - min(y, c)) <= abs(x - y) = linarith(g3, v)
        l12: abs(min(x, c) - min(y, c)) <= abs(x - y) = by(auto, l1, l2)
    else:
        k4: ~(x <= c)
        f4: min(x, c) == c = by(mx, L.if_not_P(k4))
        if y <= c:
            k5: y <= c
            f5: min(y, c) == y = by(my, L.if_P(k5))
            g5: abs(min(x, c) - min(y, c)) == abs(c - y) = by(f4, f5)
            ady5: abs(x - y) == (x - y if 0 <= x - y else -(x - y)) = L.real_abs_def
            adc5: abs(c - y) == (c - y if 0 <= c - y else -(c - y)) = L.real_abs_def
            px: 0 <= x - y = linarith(k4, k5)
            pc: 0 <= c - y = linarith(k5)
            vx: abs(x - y) == x - y = by(ady5, L.if_P(px))
            vz: abs(c - y) == c - y = by(adc5, L.if_P(pc))
            v5: abs(c - y) <= abs(x - y) = linarith(vx, vz, k4)
            l5: abs(min(x, c) - min(y, c)) <= abs(x - y) = linarith(g5, v5)
        else:
            k6: ~(y <= c)
            f6: min(y, c) == c = by(my, L.if_not_P(k6))
            g6: abs(min(x, c) - min(y, c)) == abs(c - c) = by(f4, f6)
            z6: abs(c - c) == 0 = by(auto, L.real_abs_zero)
            p6: 0 <= abs(x - y) = L.real_abs_pos
            l6: abs(min(x, c) - min(y, c)) <= abs(x - y) = linarith(g6, z6, p6)
        l56: abs(min(x, c) - min(y, c)) <= abs(x - y) = by(auto, l5, l6)
    lip: abs(min(x, c) - min(y, c)) <= abs(x - y) = by(auto, l12, l56)
    return L.conjI(lip, mono)


@theorem(theory='martingale_limits')
def mlim_fatou(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], Y: Fn[a, real], b: real):
    "Fatou for a sequence of nonnegative variables with a limit and bounded means."
    hp, hx, pos, le, lim = given(prob_space(M, P), all(has_expect(M, P, X(n), p(n)) for n in nat), all(all(0 <= X(n, w) for w in a) for n in nat),
        all(p(n) <= b for n in nat), all(seq_lim(lambda n: X(n, w), Y(w)) for w in a))
    show(any(has_expect(M, P, Y, q) and (q <= b) for q in real))
    sg = L.prob_space_sigma(hp)
    for n in nat:
        xn: has_expect(M, P, X(n), p(n)) = hx
        rn: random_var(M, X(n)) = L.expect_rv(xn)

    def T(K: nat, n: nat, w: a):
        return min(X(n, w), real(K))

    def S(K: nat, w: a):
        return min(Y(w), real(K))

    for K in nat:
        kp: 0 <= real(K) = L.real_pos(n=K)
        for n in nat:
            rn2: random_var(M, X(n)) = rn
            rt: random_var(M, lambda w: T(K, n, w)) = L.rv_min(sg, rn2, L.rv_const(sg, c=real(K)))
            for w in a:
                xp: 0 <= X(n, w) = pos
                mm: T(K, n, w) == (X(n, w) if X(n, w) <= real(K) else real(K)) = L.real_min_def
                if X(n, w) <= real(K):
                    c1: X(n, w) <= real(K)
                    e1: T(K, n, w) == X(n, w) = by(mm, L.if_P(c1))
                    t1a: -real(K) <= T(K, n, w) = linarith(e1, xp, kp)
                    t1b: T(K, n, w) <= real(K) = linarith(e1, c1)
                    t1c: T(K, n, w) <= X(n, w) = linarith(e1)
                    t1: (-real(K) <= T(K, n, w)) and (T(K, n, w) <= real(K)) and (T(K, n, w) <= X(n, w)) = L.conjI(t1a, L.conjI(t1b, t1c))
                else:
                    c2: ~(X(n, w) <= real(K))
                    e2: T(K, n, w) == real(K) = by(mm, L.if_not_P(c2))
                    t2a: -real(K) <= T(K, n, w) = linarith(e2, kp)
                    t2b: T(K, n, w) <= real(K) = linarith(e2)
                    t2c: T(K, n, w) <= X(n, w) = linarith(e2, c2)
                    t2: (-real(K) <= T(K, n, w)) and (T(K, n, w) <= real(K)) and (T(K, n, w) <= X(n, w)) = L.conjI(t2a, L.conjI(t2b, t2c))
                tt: (-real(K) <= T(K, n, w)) and (T(K, n, w) <= real(K)) and (T(K, n, w) <= X(n, w)) = by(auto, t1, t2)
                lo: -real(K) <= T(K, n, w) = L.conjD1(tt)
                up: T(K, n, w) <= real(K) = L.conjD1(L.conjD2(tt))
                ux: T(K, n, w) <= X(n, w) = L.conjD2(L.conjD2(tt))
                au: abs(T(K, n, w)) <= real(K) = by(L.real_abs_bounds, L.conjI(lo, up))
            bex: any(has_expect(M, P, lambda w: T(K, n, w), q) for q in real) = L.expect_bounded(hp, rt, lo, up)
        sk_: any(all(has_expect(M, P, lambda w: T(K, n, w), ts(n)) for n in nat) for ts in mcoeffs) = by(L.skolem_thm, bex)
        ts, hts = choose(sk_)
        bnd: has_expect(M, P, lambda w: real(K), real(K)) = L.expect_const(hp)
        for w in a:
            vl: seq_lim(lambda n: X(n, w), Y(w)) = lim
            ad: seq_lim(lambda n: abs(X(n, w) - Y(w)), 0) = L.cexp_abs_diff_lim(vl)
            for n in nat:
                cc: real(K) <= real(K) = linarith
                mf = L.mlim_min_facts(cc, x=X(n, w), y=Y(w), c=real(K), d=real(K))
                d1: abs(T(K, n, w) - S(K, w)) <= abs(X(n, w) - Y(w)) = L.conjD1(mf)
            ul: seq_lim(lambda n: T(K, n, w), S(K, w)) = L.cexp_squeeze(d1, ad)
        dc = L.dominated_convergence(hts, bnd, au, ul)
        z, hz = choose(dc)
        hw: has_expect(M, P, lambda w: S(K, w), z) = L.conjD1(hz)
        ql: seq_lim(ts, z) = L.conjD2(hz)
        for n in nat:
            tn: has_expect(M, P, lambda w: T(K, n, w), ts(n)) = hts
            xn2: has_expect(M, P, X(n), p(n)) = hx
            o: ts(n) <= p(n) = L.expect_mono(tn, xn2, ux)
            pl: p(n) <= b = le
            ob: ts(n) <= b = linarith(o, pl)
        cl_: seq_lim(lambda n: b, b) = L.seq_lim_const
        zb: z <= b = L.seq_lim_le(ql, cl_, ob)
        done: has_expect(M, P, lambda w: S(K, w), z) and (z <= b) = L.conjI(hw, zb)
        res: any(has_expect(M, P, lambda w: S(K, w), y) and (y <= b) for y in real) = by(done, witness=z)

    sk2: any(all(has_expect(M, P, lambda w: S(K, w), zs(K)) and (zs(K) <= b) for K in nat) for zs in mcoeffs) = by(L.skolem_thm, res)
    zs, hzs = choose(sk2)
    for K in nat:
        zk: has_expect(M, P, lambda w: S(K, w), zs(K)) and (zs(K) <= b) = hzs
        zk1: has_expect(M, P, lambda w: S(K, w), zs(K)) = L.conjD1(zk)
        zk2: zs(K) <= b = L.conjD2(zk)
    for K in nat:
        sk: has_expect(M, P, lambda w: S(Suc(K), w), zs(Suc(K))) = zk1
        sk0: has_expect(M, P, lambda w: S(K, w), zs(K)) = zk1
        for w in a:
            kl: real(K) <= real(Suc(K)) = by(L.real_of_nat_le, linarith)
            mf = L.mlim_min_facts(kl, x=Y(w), y=Y(w), c=real(K), d=real(Suc(K)))
            cm: S(K, w) <= S(Suc(K), w) = L.conjD1(L.conjD2(mf))
        zmono: zs(K) <= zs(Suc(K)) = L.expect_mono(sk0, sk, cm)
    for K in nat:
        bnd2: zs(K) <= b = zk2
    lz = L.seq_lim_increasing(zmono, bnd2)
    r, hr = choose(lz)
    for w in a:
        K1, hK1 = choose(L.real_arch_simple(x=Y(w)))
        for K in nat:
            if K1 <= K:
                kk: K1 <= K
                kl2: real(K1) <= real(K) = by(L.real_of_nat_le, kk)
                tb: Y(w) <= real(K) = linarith(hK1, kl2)
                mm2: S(K, w) == (Y(w) if Y(w) <= real(K) else real(K)) = L.real_min_def
                ev: S(K, w) == Y(w) = by(mm2, L.if_P(tb))
        cl2: seq_lim(lambda K: S(K, w), Y(w)) = L.seq_lim_eventually(ev)
    er: has_expect(M, P, Y, r) = L.expect_monotone(zk1, cm, cl2, L.conjD1(hr))
    rb: r <= b = L.conjD2(hr)
    fin: has_expect(M, P, Y, r) and (r <= b) = L.conjI(er, rb)
    return by(fin, witness=r)


@theorem(theory='martingale_limits')
def mlim_seq_shift(u: Fn[nat, real], N0: nat, l: real):
    "A sequence converges exactly when its tail does."
    show(seq_lim(lambda n: u(n + N0), l) == seq_lim(u, l))
    if seq_lim(lambda n: u(n + N0), l):
        h: seq_lim(lambda n: u(n + N0), l)
        for e in real:
            if 0 < e:
                pos: 0 < e
                N1, near = choose(L.seq_lim_near(h, pos))
                for n in nat:
                    if N1 + N0 <= n:
                        o: N1 + N0 <= n
                        le1: N1 <= n - N0 = arith
                        le2: N0 <= n = linarith(o)
                        eq: n - N0 + N0 == n = arith
                        nr: abs(u(n - N0 + N0) - l) < e = near
                        _: abs(u(n) - l) < e = by(eq, nr)
                _: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(witness=N1 + N0)
        r: seq_lim(u, l) = by(L.seq_lim_def)
    fw: implies(seq_lim(lambda n: u(n + N0), l), seq_lim(u, l)) = auto
    if seq_lim(u, l):
        k: seq_lim(u, l)
        for e in real:
            if 0 < e:
                pos: 0 < e
                N2, near2 = choose(L.seq_lim_near(k, pos))
                for n in nat:
                    if N2 <= n:
                        o2: N2 <= n + N0 = linarith
                        _: abs(u(n + N0) - l) < e = near2
                _: any(all(implies(N <= n, abs(u(n + N0) - l) < e) for n in nat) for N in nat) = by(witness=N2)
        r2: seq_lim(lambda n: u(n + N0), l) = by(L.seq_lim_def)
    bw: implies(seq_lim(u, l), seq_lim(lambda n: u(n + N0), l)) = auto
    return by(auto, fw, bw)


@theorem(theory='martingale_limits')
def mlim_off_null(M: Set[Set[a]], P: Fn[Set[a], real], N: Set[a], Q: Fn[a, bool]):
    "What holds off a null set holds almost surely."
    hp, nm, n0, qm, q = given(prob_space(M, P), N in M, P(N) == 0, {w for w in a if Q(w)} in M, all(implies(~(w in N), Q(w)) for w in a))
    show(P({w for w in a if Q(w)}) == 1)
    sg = L.prob_space_sigma(hp)
    cm: {w for w in a if ~(w in N)} in M = L.event_not(sg, L.event_member(nm))
    for w in a:
        i1: (w in {w for w in a if ~(w in N)}) == ~(w in N) = L.member_collect
        i2: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        if ~(w in N):
            out: ~(w in N)
            qw: Q(w) = by(q, out)
        q2: implies(~(w in N), Q(w)) = auto
        sb: implies(w in {w for w in a if ~(w in N)}, w in {w for w in a if Q(w)}) = by(auto, i1, i2, q2)
    le_: P({w for w in a if ~(w in N)}) <= P({w for w in a if Q(w)}) = L.prob_mono(hp, cm, qm, sb)
    co: P({w for w in a if ~(w in N)}) == 1 - P(N) = L.prob_compl(hp, nm)
    up: P({w for w in a if Q(w)}) <= 1 = L.prob_le_1(hp, qm)
    return linarith(le_, co, up, n0)


@theorem(theory='martingale_limits')
def mlim_abs_contract(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], p: real):
    "Conditional expectation does not increase the mean absolute value."
    h, hx = given(has_cond_expect(M, M, P, F, X, Y), has_expect(M, P, lambda w: abs(X(w)), p))
    show(any(has_expect(M, P, lambda w: abs(Y(w)), q) and (q <= p) for q in real))
    hp: prob_space(M, P) = L.expect_space(hx)
    sg = L.prob_space_sigma(hp)
    cp = L.cond_expect_parts(h)
    sF: sigma_algebra(F) = L.conjD1(cp)
    am: all(implies(A in F, A in M) for A in msets) = L.conjD1(L.conjD2(cp))
    rvY: random_var(F, Y) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
    ex: any(has_cond_expect(M, M, P, F, lambda w: abs(X(w)), W) for W in mfuns) = L.cond_expect_exists(hx, sF, am)
    W, hW = choose(ex)
    N, hN = choose(L.cond_expect_abs(h, hW))
    nF: N in F = L.conjD1(hN)
    nm: N in M = by(am, nF)
    n0: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
    bnd: all(implies(~(w in N), abs(Y(w)) <= W(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN)))
    eW: has_expect(M, P, W, p) = L.cond_expect_mean(hW, hx)
    rvW: random_var(M, W) = L.expect_rv(eW)
    rY: random_var(M, Y) = L.mlim_rv_up_sigma(rvY, am)
    aY: random_var(M, lambda w: abs(Y(w))) = L.rv_abs(sg, rY)

    C = {w for w in a if ~(w in N)}
    cm: C in M = L.event_not(sg, L.event_member(nm))

    def U(w: a):
        return abs(Y(w)) if w in C else real(0)

    def V(w: a):
        return W(w) if w in C else real(0)

    rvU: random_var(M, lambda w: U(w)) = L.rv_restrict(sg, cm, aY)
    rvV: random_var(M, lambda w: V(w)) = L.rv_restrict(sg, cm, rvW)
    for w in a:
        mc: (w in C) == ~(w in N) = L.member_collect
        ap: 0 <= abs(Y(w)) = L.real_abs_pos
        if w in C:
            inn: w in C
            out: ~(w in N) = by(auto, mc, inn)
            u1: U(w) == abs(Y(w)) = L.if_P(inn)
            v1: V(w) == W(w) = L.if_P(inn)
            yw: abs(Y(w)) <= W(w) = by(bnd, out)
            a1: 0 <= U(w) = linarith(u1, ap)
            b1: U(w) <= V(w) = linarith(u1, v1, yw)
        else:
            nin: ~(w in C)
            u2: U(w) == 0 = L.if_not_P(nin)
            v2: V(w) == 0 = L.if_not_P(nin)
            a2: 0 <= U(w) = linarith(u2)
            b2: U(w) <= V(w) = linarith(u2, v2)
        pos: 0 <= U(w) = by(auto, a1, a2)
        le_: U(w) <= V(w) = by(auto, b1, b2)
        lo: -V(w) <= U(w) = linarith(pos, le_)
    wq: {w for w in a if W(w) == V(w)} in M = L.rv_eq_event(hp, rvW, rvV)
    for w in a:
        mc: (w in C) == ~(w in N) = L.member_collect
        if ~(w in N):
            out: ~(w in N)
            inn: w in C = by(auto, mc, out)
            v1: V(w) == W(w) = L.if_P(inn)
            eq: W(w) == V(w) = by(v1)
        e1: implies(~(w in N), W(w) == V(w)) = auto
    pw: P({w for w in a if W(w) == V(w)}) == 1 = L.mlim_off_null(hp, nm, n0, wq, e1)
    ev: has_expect(M, P, lambda w: V(w), p) = L.expect_ae_same(eW, rvV, pw)
    qx: any(has_expect(M, P, lambda w: U(w), q) for q in real) = L.expect_dominated(rvU, ev, lo, le_)
    q, hq = choose(qx)
    qle: q <= p = L.expect_mono(hq, ev, le_)
    uq: {w for w in a if U(w) == abs(Y(w))} in M = L.rv_eq_event(hp, rvU, aY)
    for w in a:
        mc: (w in C) == ~(w in N) = L.member_collect
        if ~(w in N):
            out: ~(w in N)
            inn: w in C = by(auto, mc, out)
            eq2: U(w) == abs(Y(w)) = L.if_P(inn)
        e2: implies(~(w in N), U(w) == abs(Y(w))) = auto
    pu: P({w for w in a if U(w) == abs(Y(w))}) == 1 = L.mlim_off_null(hp, nm, n0, uq, e2)
    res: has_expect(M, P, lambda w: abs(Y(w)), q) = L.expect_ae_same(hq, aY, pu)
    fin: has_expect(M, P, lambda w: abs(Y(w)), q) and (q <= p) = L.conjI(res, qle)
    return by(fin, witness=q)


@theorem(theory='martingale_limits')
def mlim_neg_le_abs(x: real):
    show(-x <= abs(x))
    a1: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    if 0 <= x:
        h: 0 <= x
        e: abs(x) == x = by(a1, L.if_P(h))
        r1: -x <= abs(x) = linarith(e, h)
    else:
        h2: ~(0 <= x)
        e2: abs(x) == -x = by(a1, L.if_not_P(h2))
        r2: -x <= abs(x) = linarith(e2)
    return by(auto, r1, r2)


@theorem(theory='martingale_limits')
def mlim_le_abs(x: real):
    show(x <= abs(x))
    a1: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    if 0 <= x:
        h: 0 <= x
        e: abs(x) == x = by(a1, L.if_P(h))
        r1: x <= abs(x) = linarith(e)
    else:
        h2: ~(0 <= x)
        e2: abs(x) == -x = by(a1, L.if_not_P(h2))
        r2: x <= abs(x) = linarith(e2, h2)
    return by(auto, r1, r2)


@theorem(theory='martingale_limits')
def mlim_max_at(m: nat, k: nat, q: nat):
    a1, a2 = given(m <= k, q == k)
    show(max(m, q) == k)
    e: max(m, k) == k = L.mlim_max_right(a1)
    return by(a2, e)


@theorem(theory='martingale_limits')
def mlim_abs_triangle(x: real, y: real, z: real):
    show(abs(x - y) <= abs(x - z) + abs(y - z))
    a1: abs(x - y) == (x - y if 0 <= x - y else -(x - y)) = L.real_abs_def
    b1: abs(x - z) == (x - z if 0 <= x - z else -(x - z)) = L.real_abs_def
    c1: abs(y - z) == (y - z if 0 <= y - z else -(y - z)) = L.real_abs_def
    p1: x - z <= abs(x - z) = L.mlim_le_abs
    n1: -(x - z) <= abs(x - z) = L.mlim_neg_le_abs
    p2: y - z <= abs(y - z) = L.mlim_le_abs
    n2: -(y - z) <= abs(y - z) = L.mlim_neg_le_abs
    if 0 <= x - y:
        h: 0 <= x - y
        e: abs(x - y) == x - y = by(a1, L.if_P(h))
        r1: abs(x - y) <= abs(x - z) + abs(y - z) = linarith(e, p1, n2)
    else:
        h2: ~(0 <= x - y)
        e2: abs(x - y) == -(x - y) = by(a1, L.if_not_P(h2))
        r2: abs(x - y) <= abs(x - z) + abs(y - z) = linarith(e2, n1, p2)
    return by(auto, r1, r2)


@theorem(theory='martingale_limits')
def mlim_reverse_window(X: Fn[nat, a, real], c: real, m: nat, n: nat, w: a):
    "A move from time m before time n shows in the path read backwards from time n."
    mn = given(m <= n)
    show(implies(any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat),
        any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)))
    if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat):
        ex: any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)
        k, hk = choose(ex)
        k1: m <= k = L.conjD1(hk)
        k2: k <= n = L.conjD1(L.conjD2(hk))
        k3: 2 * c <= abs(X(k, w) - X(m, w)) = L.conjD2(L.conjD2(hk))
        tri: abs(X(k, w) - X(m, w)) <= abs(X(k, w) - X(n, w)) + abs(X(m, w) - X(n, w)) = L.mlim_abs_triangle
        if c <= abs(X(k, w) - X(n, w)):
            big: c <= abs(X(k, w) - X(n, w))
            j1: n - k <= n - m = arith
            jk: n - (n - k) == k = arith
            jm: max(m, n - (n - k)) == k = L.mlim_max_at(k1, jk)
            j2: c <= abs(X(max(m, n - (n - k)), w) - X(n, w)) = by(jm, big)
            cj: (n - k <= n - m) and (c <= abs(X(max(m, n - (n - k)), w) - X(n, w))) = L.conjI(j1, j2)
            r1: any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat) = by(cj, witness=n - k)
        else:
            small: ~(c <= abs(X(k, w) - X(n, w)))
            other: c <= abs(X(m, w) - X(n, w)) = linarith(k3, tri, small)
            mm: n - (n - m) == m = arith
            m0: m <= m = linarith
            jm2: max(m, n - (n - m)) == m = L.mlim_max_at(m0, mm)
            j4: c <= abs(X(max(m, n - (n - m)), w) - X(n, w)) = by(jm2, other)
            j3: n - m <= n - m = arith
            cj2: (n - m <= n - m) and (c <= abs(X(max(m, n - (n - m)), w) - X(n, w))) = L.conjI(j3, j4)
            r2: any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat) = by(cj2, witness=n - m)
        r: any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat) = by(auto, r1, r2)
    return auto


@theorem(theory='martingale_limits')
def mlim_window_prob(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], c: real, m: nat, n: nat):
    "The window event is no more likely than the event for the path read backwards."
    hp, rv, mn = given(prob_space(M, P), all(random_var(M, X(k)) for k in nat), m <= n)
    show(({w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)} in M) and
        (P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= P({w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)})))
    sg = L.prob_space_sigma(hp)

    W = {w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}
    V = {w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)}

    def Q(j: nat, w: a):
        return j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w))

    for j in nat:
        r1: random_var(M, X(max(m, n - j))) = rv
        r2: random_var(M, X(n)) = rv
        rd: random_var(M, lambda w: abs(X(max(m, n - j), w) - X(n, w))) = L.rv_abs(sg, L.rv_sub(sg, r1, r2))
        e1: {w for w in a if j <= n - m} in M = L.event_const(sg, c=j <= n - m)
        e2: {w for w in a if c <= abs(X(max(m, n - j), w) - X(n, w))} in M = L.rv_ge(sg, rd, c=c)
        q: {w for w in a if Q(j, w)} in M = L.event_and(sg, e1, e2)
    vm: {w for w in a if any(Q(j, w) for j in nat)} in M = L.event_ex(sg, q)
    wm: W in M = L.mlim_event_window(sg, rv, c=2 * c, m=m, n=n)
    for w in a:
        i1: (w in W) == any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat) = L.member_collect
        i2: (w in V) == any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat) = L.member_collect
        if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat):
            hA: any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)
            hB: any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat) = L.mlim_reverse_window(mn, hA, X=X, c=c, m=m, n=n, w=w)
        rw: implies(any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat),
            any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)) = auto
        sb: implies(w in W, w in V) = by(auto, i1, i2, rw)
    le_: P(W) <= P(V) = L.prob_mono(hp, wm, vm, sb)
    return L.conjI(vm, le_)


@theorem(theory='martingale_limits')
def mlim_square_means(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], z: real, p: real):
    "For a square integrable variable the second moments of the reversed sequence decrease to a limit."
    hz, x2, sg, sub, hd, hc = given(has_expect(M, P, Z, z), has_expect(M, P, lambda w: Z(w) * Z(w), p), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat))
    show(any(all(has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) for n in nat)
        and all(all(implies(m <= n, has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), e(m) - e(n))) for m in nat) for n in nat)
        and any(seq_lim(e, l) and all(l <= e(n) for n in nat) for l in real)
        for e in mcoeffs))
    hp: prob_space(M, P) = L.expect_space(hz)
    for n in nat:
        cn0: has_cond_expect(M, M, P, G(n), Z, X(n)) = hc
        si = L.cexp_square_int(hp, cn0, x2)
        s1: any(has_expect(M, P, lambda w: X(n, w) * X(n, w), q) and (q <= p) for q in real) = si
        q, hq = choose(s1)
        s2: any(has_expect(M, P, lambda w: X(n, w) * X(n, w), r) for r in real) = by(L.conjD1(hq), witness=q)
    sk: any(all(has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) for n in nat) for e in mcoeffs) = by(L.skolem_thm, s2)
    e, he = choose(sk)
    for n in nat:
        for m in nat:
            if m <= n:
                mn: m <= n
                cm_: has_cond_expect(M, M, P, G(m), Z, X(m)) = hc
                cn: has_cond_expect(M, M, P, G(n), Z, X(n)) = hc
                for B in msets:
                    if B in G(n):
                        y: B in G(n)
                        r: B in G(m) = L.mlim_down(hd, mn, y, G=G, A=B, m=m, n=n)
                    down: implies(B in G(n), B in G(m)) = auto
                t: has_cond_expect(M, M, P, G(n), X(m), X(n)) = L.mlim_tower_down(hz, cm_, cn, down)
                sn: sigma_algebra(G(n)) = sg
                rz: random_var(G(n), lambda w: real(0)) = L.rv_const(sn, c=real(0))
                c0: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
                for w in a:
                    z1: real(0) == real(0) * real(0) = by(ring)
                z2e: real(0) == real(0) = L.eq_refl
                z2: has_expect(M, P, lambda w: real(0) * real(0), real(0)) = L.expect_same(c0, z1, z2e)
                em: has_expect(M, P, lambda w: X(m, w) * X(m, w), e(m)) = he
                en: has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) = he
                py = L.cexp_pythagoras(hp, t, em, rz, z2)
                u, hu = choose(py)
                v, hv = choose(hu)
                h1: has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), u) = L.conjD1(hv)
                h2: has_expect(M, P, lambda w: (X(n, w) - 0) * (X(n, w) - 0), v) = L.conjD1(L.conjD2(hv))
                h3: has_expect(M, P, lambda w: (X(m, w) - 0) * (X(m, w) - 0), u + v) = L.conjD2(L.conjD2(hv))
                for w in a:
                    k1: (X(n, w) - 0) * (X(n, w) - 0) == X(n, w) * X(n, w) = by(ring)
                    k2: (X(m, w) - 0) * (X(m, w) - 0) == X(m, w) * X(m, w) = by(ring)
                ev: v == v = L.eq_refl
                euv: u + v == u + v = L.eq_refl
                h2b: has_expect(M, P, lambda w: X(n, w) * X(n, w), v) = L.expect_same(h2, k1, ev)
                h3b: has_expect(M, P, lambda w: X(m, w) * X(m, w), u + v) = L.expect_same(h3, k2, euv)
                q1: v == e(n) = L.expect_unique(h2b, en)
                q2: u + v == e(m) = L.expect_unique(h3b, em)
                q3: u == e(m) - e(n) = linarith(q1, q2)
                res: has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), e(m) - e(n)) = by(q3, h1)
                for w in a:
                    sq: 0 <= (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)) = L.real_le_square
                u0: 0 <= e(m) - e(n) = L.expect_nonneg(res, sq)
                both: has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), e(m) - e(n)) and (0 <= e(m) - e(n)) = L.conjI(res, u0)
            pr: implies(m <= n, has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), e(m) - e(n))) = auto
            pu: implies(m <= n, 0 <= e(m) - e(n)) = by(auto, both)
    for n in nat:
        en2: has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) = he
        for w in a:
            sq2: 0 <= X(n, w) * X(n, w) = L.real_le_square
        n0: 0 <= e(n) = L.expect_nonneg(en2, sq2)
        kk: n <= Suc(n) = arith
        st: 0 <= e(n) - e(Suc(n)) = by(pu, kk)
        mono: -e(n) <= -e(Suc(n)) = linarith(st)
        top: -e(n) <= real(0) = linarith(n0)
    li = L.seq_lim_increasing(mono, top)
    l0, hl0 = choose(li)
    lim0: seq_lim(lambda n: -e(n), l0) = L.conjD1(hl0)
    lim1: seq_lim(lambda n: -1 * (-e(n)), -1 * l0) = L.seq_lim_scale(lim0, c=-1)
    for n in nat:
        ee: -1 * (-e(n)) == e(n) = by(ring)
    lim2: seq_lim(e, -1 * l0) = L.seq_lim_same(lim1, ee)
    for n in nat:
        ub: -e(n) <= l0 = L.cexp_inc_le(mono, lim0, u=lambda k: -e(k), n=n, l=l0)
        lb: -1 * l0 <= e(n) = linarith(ub)
    lc: seq_lim(e, -1 * l0) and all(-1 * l0 <= e(n) for n in nat) = L.conjI(lim2, lb)
    le_: any(seq_lim(e, l) and all(l <= e(n) for n in nat) for l in real) = by(lc, witness=-1 * l0)
    fin: all(has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) for n in nat) and all(all(implies(m <= n, has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), e(m) - e(n))) for m in nat) for n in nat) and any(seq_lim(e, l) and all(l <= e(n) for n in nat) for l in real) = by(auto, he, pr, le_)
    return by(fin, witness=e)


@theorem(theory='martingale_limits')
def mlim_window_square(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], z: real, e: Fn[nat, real], c: real, m: nat, n: nat):
    "The maximal inequality for a square integrable reversed martingale."
    hz, sg, sub, hd, hc, he, c0, mn, hsq = given(has_expect(M, P, Z, z), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        all(has_expect(M, P, lambda w: X(k, w) * X(k, w), e(k)) for k in nat),
        0 <= c, m <= n, has_expect(M, P, lambda w: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)), e(m) - e(n)))
    show(c * c * P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= e(m) - e(n))
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    mart = L.mlim_reverse_martingale(hz, s, sg, sub, hd, hc, mn, G=G, X=X, m=m, n=n)

    def I(j: nat):
        return max(m, n - j)

    def V(j: nat, w: a):
        return X(I(j), w) - X(n, w)

    for k in nat:
        cn0: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cp = L.cond_expect_parts(cn0)
        rk: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
        am: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
        rvk: random_var(M, X(k)) = L.mlim_rv_up_sigma(rk, am)
    for j in nat:
        ri: random_var(M, X(I(j))) = rvk
        rn: random_var(M, X(n)) = rvk
        ei: has_expect(M, P, lambda w: X(I(j), w) * X(I(j), w), e(I(j))) = he
        en: has_expect(M, P, lambda w: X(n, w) * X(n, w), e(n)) = he
        ds: any(has_expect(M, P, lambda w: (X(I(j), w) - X(n, w)) * (X(I(j), w) - X(n, w)), q) for q in real) = L.cexp_diff_square(ri, rn, ei, en)
        sq_: any(has_expect(M, P, lambda w: V(j, w) * V(j, w), q) for q in real) = ds
    mm: n - (n - m) == m = arith
    m0: m <= m = linarith
    im: max(m, n - (n - m)) == m = L.mlim_max_at(m0, mm)
    for w in a:
        v1: V(n - m, w) == X(m, w) - X(n, w) = by(im)
        v2: (X(m, w) - X(n, w)) * (X(m, w) - X(n, w)) == V(n - m, w) * V(n - m, w) = by(v1)
    eq0: e(m) - e(n) == e(m) - e(n) = L.eq_refl
    hr: has_expect(M, P, lambda w: V(n - m, w) * V(n - m, w), e(m) - e(n)) = L.expect_same(hsq, v2, eq0)
    mx: c * c * P({w for w in a if any(k <= n - m and c <= abs(V(k, w)) for k in nat)}) <= e(m) - e(n) = L.ml2_maximal_square(mart, sq_, c0, hr, c=c, n=n - m)
    for k in nat:
        rvk2: random_var(M, X(k)) = rvk
    wp = L.mlim_window_prob(hp, rvk2, mn, c=c, m=m, n=n)
    le_: P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= P({w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)}) = L.conjD2(wp)
    cc: 0 <= c * c = L.real_le_square
    sc: c * c * P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= c * c * P({w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)}) = L.real_le_lmul(cc, le_)
    return linarith(sc, mx)


@theorem(theory='martingale_limits')
def mlim_window_abs(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], z: real, q: real, c: real, m: nat, n: nat):
    "The maximal inequality for an integrable reversed martingale."
    hz, sg, sub, hd, hc, c0, mn, hq = given(has_expect(M, P, Z, z), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        0 <= c, m <= n, has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q))
    show(c * P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= q)
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    mart = L.mlim_reverse_martingale(hz, s, sg, sub, hd, hc, mn, G=G, X=X, m=m, n=n)

    def I(j: nat):
        return max(m, n - j)

    def V(j: nat, w: a):
        return X(I(j), w) - X(n, w)

    for k in nat:
        cn0: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cp = L.cond_expect_parts(cn0)
        rk: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
        am: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
        rvk: random_var(M, X(k)) = L.mlim_rv_up_sigma(rk, am)
    mm: n - (n - m) == m = arith
    m0: m <= m = linarith
    im: max(m, n - (n - m)) == m = L.mlim_max_at(m0, mm)
    for w in a:
        v1: V(n - m, w) == X(m, w) - X(n, w) = by(im)
        v2: abs(X(m, w) - X(n, w)) == abs(V(n - m, w)) = by(v1)
        for k in nat:
            pos: 0 <= abs(V(k, w)) = L.real_abs_pos
    eq0: q == q = L.eq_refl
    hr: has_expect(M, P, lambda w: abs(V(n - m, w)), q) = L.expect_same(hq, v2, eq0)
    sm = L.martingale_abs(mart)
    mx: c * P({w for w in a if any(k <= n - m and c <= abs(V(k, w)) for k in nat)}) <= q = L.doob_maximal(sm, pos, c0, hr, c=c, n=n - m)
    for k in nat:
        rvk2: random_var(M, X(k)) = rvk
    wp = L.mlim_window_prob(hp, rvk2, mn, c=c, m=m, n=n)
    le_: P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= P({w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)}) = L.conjD2(wp)
    sc: c * P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= c * P({w for w in a if any(j <= n - m and c <= abs(X(max(m, n - j), w) - X(n, w)) for j in nat)}) = L.real_le_lmul(c0, le_)
    return linarith(sc, mx)


@theorem(theory='martingale_limits')
def mlim_abs_of_nonpos(x: real):
    h = given(x <= 0)
    show(abs(x) == -x)
    a1: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    if 0 <= x:
        p: 0 <= x
        z: x == 0 = linarith(p, h)
        e: abs(x) == x = by(a1, L.if_P(p))
        r1: abs(x) == -x = linarith(e, z)
    else:
        n: ~(0 <= x)
        r2: abs(x) == -x = by(a1, L.if_not_P(n))
    return by(auto, r1, r2)


@theorem(theory='martingale_limits')
def mlim_abs_of_nonneg(x: real):
    h = given(0 <= x)
    show(abs(x) == x)
    a1: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    return by(a1, L.if_P(h))


@theorem(theory='martingale_limits')
def mlim_abs_same(x: real, y: real):
    h = given(x == y)
    show(abs(x) == abs(y))
    return by(h)


@theorem(theory='martingale_limits')
def mlim_abs_square(x: real):
    show(abs(x) * abs(x) == x * x)
    a1: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    if 0 <= x:
        p: 0 <= x
        e: abs(x) == x = by(a1, L.if_P(p))
        r1: abs(x) * abs(x) == x * x = by(e)
    else:
        n: ~(0 <= x)
        e2: abs(x) == -x = by(a1, L.if_not_P(n))
        k: (-x) * (-x) == x * x = by(ring)
        r2: abs(x) * abs(x) == x * x = by(e2, k)
    return by(auto, r1, r2)


@theorem(theory='martingale_limits')
def mlim_sub_mul(x: real, y: real, s: real):
    show((x - y) * s == x * s - y * s)
    return by(ring)


@theorem(theory='martingale_limits')
def mlim_cancel_le(x: real, y: real, s: real):
    sp, h = given(0 < s, x * s <= y * s)
    show(x <= y)
    if ~(x <= y):
        n: ~(x <= y)
        lt: y < x = linarith(n)
        m: (x - y) * s <= 0 = linarith(h, L.mlim_sub_mul(x=x, y=y, s=s))
        dp: 0 < x - y = linarith(lt)
        pos: 0 < (x - y) * s = L.real_lt_mul(dp, sp)
        f: False = linarith(m, pos)
    return auto


@theorem(theory='martingale_limits')
def mlim_clip(x: real, c: real):
    "Cutting at level c leaves a bounded value, and the rest is no larger than x."
    cp = given(0 <= c)
    show((abs(max(-c, min(x, c))) <= c) and (abs(x - max(-c, min(x, c))) <= abs(x)) and implies(abs(x) <= c, x - max(-c, min(x, c)) == 0))
    mn: min(x, c) == (x if x <= c else c) = L.real_min_def
    mx: max(-c, min(x, c)) == (min(x, c) if -c <= min(x, c) else -c) = L.real_max_def
    y0 = max(-c, min(x, c))
    le1: x <= abs(x) = L.mlim_le_abs
    le2: -x <= abs(x) = L.mlim_neg_le_abs
    if x <= c:
        h1: x <= c
        m1: min(x, c) == x = by(mn, L.if_P(h1))
        if -c <= x:
            h2: -c <= x
            h2b: -c <= min(x, c) = linarith(m1, h2)
            y1e: max(-c, min(x, c)) == min(x, c) = by(mx, L.if_P(h2b))
            y1: max(-c, min(x, c)) == x = linarith(y1e, m1)
            a1x: -c <= max(-c, min(x, c)) = linarith(y1, h2)
            a1y: max(-c, min(x, c)) <= c = linarith(y1, h1)
            a1: -c <= max(-c, min(x, c)) and max(-c, min(x, c)) <= c = L.conjI(a1x, a1y)
            b1: x - max(-c, min(x, c)) == 0 = linarith(y1)
            b1a: abs(x - max(-c, min(x, c))) == 0 = by(b1, L.real_abs_zero)
            b1p: 0 <= abs(x) = L.real_abs_pos
            b1c: abs(x - max(-c, min(x, c))) <= abs(x) = linarith(b1a, b1p)
        else:
            h3: ~(-c <= x)
            h3b: ~(-c <= min(x, c)) = linarith(m1, h3)
            y2: max(-c, min(x, c)) == -c = by(mx, L.if_not_P(h3b))
            a2x: -c <= max(-c, min(x, c)) = linarith(y2)
            a2y: max(-c, min(x, c)) <= c = linarith(y2, cp)
            a2: -c <= max(-c, min(x, c)) and max(-c, min(x, c)) <= c = L.conjI(a2x, a2y)
            eq: x - max(-c, min(x, c)) == x + c = linarith(y2)
            xn: x + c <= 0 = linarith(h3)
            av: abs(x + c) == -(x + c) = L.mlim_abs_of_nonpos(xn)
            as2: abs(x - max(-c, min(x, c))) == abs(x + c) = L.mlim_abs_same(eq)
            b2c: abs(x - max(-c, min(x, c))) <= abs(x) = linarith(av, le2, cp, as2)
    else:
        h4: ~(x <= c)
        m2: min(x, c) == c = by(mn, L.if_not_P(h4))
        h5: -c <= min(x, c) = linarith(m2, cp)
        y3e: max(-c, min(x, c)) == min(x, c) = by(mx, L.if_P(h5))
        y3: max(-c, min(x, c)) == c = linarith(y3e, m2)
        a3x: -c <= max(-c, min(x, c)) = linarith(y3, cp)
        a3y: max(-c, min(x, c)) <= c = linarith(y3)
        a3: -c <= max(-c, min(x, c)) and max(-c, min(x, c)) <= c = L.conjI(a3x, a3y)
        eq3: x - max(-c, min(x, c)) == x - c = linarith(y3)
        xp: 0 <= x - c = linarith(h4)
        av3: abs(x - c) == x - c = L.mlim_abs_of_nonneg(xp)
        as3: abs(x - max(-c, min(x, c))) == abs(x - c) = L.mlim_abs_same(eq3)
        b3c: abs(x - max(-c, min(x, c))) <= abs(x) = linarith(av3, le1, cp, as3)
    bnds: -c <= max(-c, min(x, c)) and max(-c, min(x, c)) <= c = by(auto, a1, a2, a3)
    B: abs(x - max(-c, min(x, c))) <= abs(x) = by(auto, b1c, b2c, b3c)
    A: abs(max(-c, min(x, c))) <= c = by(L.real_abs_bounds, bnds)
    if abs(x) <= c:
        small: abs(x) <= c
        u1: x <= c = linarith(le1, small)
        u2: -c <= x = linarith(le2, small)
        m4: min(x, c) == x = by(mn, L.if_P(u1))
        u3: -c <= min(x, c) = linarith(m4, u2)
        y4e: max(-c, min(x, c)) == min(x, c) = by(mx, L.if_P(u3))
        y4: max(-c, min(x, c)) == x = linarith(y4e, m4)
        z4: x - max(-c, min(x, c)) == 0 = linarith(y4)
    C: implies(abs(x) <= c, x - max(-c, min(x, c)) == 0) = auto
    return L.conjI(A, L.conjI(B, C))


@theorem(theory='martingale_limits')
def mlim_abs_le_square(x: real, s: real):
    "The absolute value is at most half of x^2/s + s."
    sp = given(0 < s)
    show(abs(x) <= (x * x / s + s) / 2)
    sq: 0 <= (abs(x) - s) * (abs(x) - s) = L.real_le_square
    e1: abs(x) * abs(x) == x * x = L.mlim_abs_square
    e2: (abs(x) - s) * (abs(x) - s) == abs(x) * abs(x) - 2 * abs(x) * s + s * s = by(ring)
    q: 2 * abs(x) * s <= x * x + s * s = linarith(sq, e2, e1)
    sn: s != 0 = linarith(sp)
    d1: x * x / s * s == x * x = L.real_div_rmul(sn)
    d2: (x * x / s + s) * s == x * x / s * s + s * s = by(ring)
    d3: (x * x / s + s) * s == x * x + s * s = linarith(d2, d1)
    d4: (2 * abs(x)) * s <= (x * x / s + s) * s = linarith(q, d3)
    d5: 2 * abs(x) <= x * x / s + s = L.mlim_cancel_le(sp, d4)
    return linarith(d5)


@theorem(theory='martingale_limits')
def mlim_cut(M: Set[Set[a]], P: Fn[Set[a], real], Z: Fn[a, real], z: real, t: real):
    "An integrable variable is within t in mean of one cut at a high level."
    hz, tp = given(has_expect(M, P, Z, z), 0 < t)
    show(any(any(any(any(has_expect(M, P, lambda w: max(-real(k), min(Z(w), real(k))), zc)
        and has_expect(M, P, lambda w: max(-real(k), min(Z(w), real(k))) * max(-real(k), min(Z(w), real(k))), pc)
        and has_expect(M, P, lambda w: abs(Z(w) - max(-real(k), min(Z(w), real(k)))), r) and (r <= t)
        for r in real) for pc in real) for zc in real) for k in nat))
    hp: prob_space(M, P) = L.expect_space(hz)
    sg = L.prob_space_sigma(hp)
    rz: random_var(M, Z) = L.expect_rv(hz)

    def C(k: nat, w: a):
        return max(-real(k), min(Z(w), real(k)))

    def R(k: nat, w: a):
        return abs(Z(w) - C(k, w))

    az: any(has_expect(M, P, lambda w: abs(Z(w)), q) for q in real) = L.expect_abs(hz)
    q, hq = choose(az)
    for k in nat:
        rc: random_var(M, lambda w: C(k, w)) = L.rv_max(sg, L.rv_const(sg, c=-real(k)), L.rv_min(sg, rz, L.rv_const(sg, c=real(k))))
        rr: random_var(M, lambda w: R(k, w)) = L.rv_abs(sg, L.rv_sub(sg, rz, rc))
        kp: 0 <= real(k) = L.real_pos(n=k)
        for w in a:
            cf = L.mlim_clip(kp, x=Z(w), c=real(k))
            d1: abs(Z(w) - C(k, w)) <= abs(Z(w)) = L.conjD1(L.conjD2(cf))
            pos: 0 <= R(k, w) = L.real_abs_pos
            up: R(k, w) <= abs(Z(w)) = by(d1)
            lo: -abs(Z(w)) <= R(k, w) = linarith(pos, L.real_abs_pos(x=Z(w)))
            au: abs(R(k, w)) <= abs(Z(w)) = by(L.real_abs_bounds, L.conjI(lo, up))
        ex: any(has_expect(M, P, lambda w: R(k, w), y) for y in real) = L.expect_dominated(rr, hq, lo, up)
    sk: any(all(has_expect(M, P, lambda w: R(k, w), rs(k)) for k in nat) for rs in mcoeffs) = by(L.skolem_thm, ex)
    rs, hrs = choose(sk)
    for w in a:
        K1, hK1 = choose(L.real_arch_simple(x=abs(Z(w))))
        for k in nat:
            if K1 <= k:
                kk: K1 <= k
                kl: real(K1) <= real(k) = by(L.real_of_nat_le, kk)
                sm: abs(Z(w)) <= real(k) = linarith(hK1, kl)
                kp2: 0 <= real(k) = L.real_pos(n=k)
                cf2 = L.mlim_clip(kp2, x=Z(w), c=real(k))
                im: implies(abs(Z(w)) <= real(k), Z(w) - C(k, w) == 0) = L.conjD2(L.conjD2(cf2))
                z0: Z(w) - C(k, w) == 0 = by(im, sm)
                ev: R(k, w) == 0 = by(z0, L.real_abs_zero)
        cl: seq_lim(lambda k: R(k, w), 0) = L.seq_lim_eventually(ev)
    dc = L.dominated_convergence(hrs, hq, au, cl)
    y, hy = choose(dc)
    hy1: has_expect(M, P, lambda w: real(0), y) = L.conjD1(hy)
    hy2: seq_lim(rs, y) = L.conjD2(hy)
    c0: has_expect(M, P, lambda w: real(0), real(0)) = L.expect_const(hp)
    y0: y == 0 = L.expect_unique(hy1, c0)
    lim: seq_lim(rs, 0) = by(y0, hy2)
    N1, near = choose(L.seq_lim_near(lim, tp))
    nn: N1 <= N1 = linarith
    nr: abs(rs(N1) - 0) < t = near
    r_: has_expect(M, P, lambda w: R(N1, w), rs(N1)) = hrs
    le1: rs(N1) - 0 <= abs(rs(N1) - 0) = L.mlim_le_abs
    rle: rs(N1) <= t = linarith(nr, le1)
    kp3: 0 <= real(N1) = L.real_pos(n=N1)
    rc3: random_var(M, lambda w: C(N1, w)) = L.rv_max(sg, L.rv_const(sg, c=-real(N1)), L.rv_min(sg, rz, L.rv_const(sg, c=real(N1))))
    rc4: random_var(M, lambda w: C(N1, w) * C(N1, w)) = L.rv_square(sg, rc3)
    for w in a:
        cf3 = L.mlim_clip(kp3, x=Z(w), c=real(N1))
        b1: abs(C(N1, w)) <= real(N1) = L.conjD1(cf3)
        b2: -real(N1) <= C(N1, w) and C(N1, w) <= real(N1) = by(L.real_abs_bounds, b1)
        lo3: -real(N1) <= C(N1, w) = L.conjD1(b2)
        up3: C(N1, w) <= real(N1) = L.conjD2(b2)
        sqp: 0 <= C(N1, w) * C(N1, w) = L.real_le_square
        m1: 0 <= real(N1) - C(N1, w) = linarith(up3)
        m2: 0 <= real(N1) + C(N1, w) = linarith(lo3)
        m3: 0 <= (real(N1) - C(N1, w)) * (real(N1) + C(N1, w)) = L.real_le_mul(m1, m2)
        m4: (real(N1) - C(N1, w)) * (real(N1) + C(N1, w)) == real(N1) * real(N1) - C(N1, w) * C(N1, w) = by(ring)
        sqb: C(N1, w) * C(N1, w) <= real(N1) * real(N1) = linarith(m3, m4)
        sql: -(real(N1) * real(N1)) <= C(N1, w) * C(N1, w) = linarith(sqp, L.real_le_square(x=real(N1)))
    e1: any(has_expect(M, P, lambda w: C(N1, w), y1) for y1 in real) = L.expect_bounded(hp, rc3, lo3, up3)
    e2: any(has_expect(M, P, lambda w: C(N1, w) * C(N1, w), y2) for y2 in real) = L.expect_bounded(hp, rc4, sql, sqb)
    zc, h1 = choose(e1)
    pc, h2 = choose(e2)
    fin: has_expect(M, P, lambda w: C(N1, w), zc) and has_expect(M, P, lambda w: C(N1, w) * C(N1, w), pc) and has_expect(M, P, lambda w: R(N1, w), rs(N1)) and (rs(N1) <= t) = by(auto, h1, h2, r_, rle)
    f1: any(has_expect(M, P, lambda w: C(N1, w), zc) and has_expect(M, P, lambda w: C(N1, w) * C(N1, w), pc) and has_expect(M, P, lambda w: R(N1, w), r) and (r <= t) for r in real) = by(fin, witness=rs(N1))
    f2: any(any(has_expect(M, P, lambda w: C(N1, w), zc) and has_expect(M, P, lambda w: C(N1, w) * C(N1, w), pc2) and has_expect(M, P, lambda w: R(N1, w), r) and (r <= t) for r in real) for pc2 in real) = by(f1, witness=pc)
    f3: any(any(any(has_expect(M, P, lambda w: C(N1, w), zc2) and has_expect(M, P, lambda w: C(N1, w) * C(N1, w), pc2) and has_expect(M, P, lambda w: R(N1, w), r) and (r <= t) for r in real) for pc2 in real) for zc2 in real) = by(f2, witness=zc)
    return by(f3, witness=N1)


@theorem(theory='martingale_limits')
def mlim_abs_minus(x: real):
    show(abs(-x) == abs(x))
    a1: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
    a2: abs(-x) == (-x if 0 <= -x else -(-x)) = L.real_abs_def
    nn: -(-x) == x = by(ring)
    if 0 <= x:
        p: 0 <= x
        e: abs(x) == x = by(a1, L.if_P(p))
        if 0 <= -x:
            p2: 0 <= -x
            z: x == 0 = linarith(p, p2)
            e2: abs(-x) == -x = by(a2, L.if_P(p2))
            r1: abs(-x) == abs(x) = linarith(e, e2, z)
        else:
            n2: ~(0 <= -x)
            e3: abs(-x) == -(-x) = by(a2, L.if_not_P(n2))
            r2: abs(-x) == abs(x) = linarith(e, e3, nn)
        r12: abs(-x) == abs(x) = by(auto, r1, r2)
    else:
        n: ~(0 <= x)
        f: abs(x) == -x = by(a1, L.if_not_P(n))
        p3: 0 <= -x = linarith(n)
        f2: abs(-x) == -x = by(a2, L.if_P(p3))
        r3: abs(-x) == abs(x) = linarith(f, f2)
    return by(auto, r12, r3)


@theorem(theory='martingale_limits')
def mlim_divide_one(x: real, s: real):
    sn = given(s != 0)
    show(x / s == x * (1 / s))
    a1: x / s == x * real_inverse(s) = L.real_divide_def
    a2: 1 / s == 1 * real_inverse(s) = L.real_divide_def
    a3: x * (1 * real_inverse(s)) == x * real_inverse(s) = by(ring)
    return by(a1, a2, a3)


@theorem(theory='martingale_limits')
def mlim_half_recip(s: real):
    sn = given(s != 0)
    show(1 / (2 * s) == (1 / s) / 2)
    a1: 1 / (2 * s) == 1 * real_inverse(2 * s) = L.real_divide_def
    a2: real_inverse(2 * s) == real_inverse(2) * real_inverse(s) = L.real_inv_mul
    a3: (1 / s) / 2 == (1 / s) * real_inverse(2) = L.real_divide_def
    a4: 1 / s == 1 * real_inverse(s) = L.real_divide_def
    a5: 1 * (real_inverse(2) * real_inverse(s)) == (1 * real_inverse(s)) * real_inverse(2) = by(ring)
    return by(a1, a2, a3, a4, a5)


@theorem(theory='martingale_limits')
def mlim_half_form(x: real, s: real):
    sp = given(0 < s)
    show((x * x / s + s) / 2 == (1 / (2 * s)) * (x * x) + s / 2)
    sn: s != 0 = linarith(sp)
    d: x * x / s == x * x * (1 / s) = L.mlim_divide_one(sn)
    h: 1 / (2 * s) == (1 / s) / 2 = L.mlim_half_recip(sn)
    e1: (x * x / s + s) / 2 == (x * x * (1 / s) + s) / 2 = by(d)
    e2: (1 / (2 * s)) * (x * x) + s / 2 == ((1 / s) / 2) * (x * x) + s / 2 = by(h)
    e3: (x * x * (1 / s) + s) / 2 == ((1 / s) / 2) * (x * x) + s / 2 = by(ring)
    return linarith(e1, e2, e3)


@theorem(theory='martingale_limits')
def mlim_half_form2(x: real, s: real):
    sp = given(0 < s)
    show((x / s + s) / 2 == (1 / (2 * s)) * x + s / 2)
    sn: s != 0 = linarith(sp)
    d: x / s == x * (1 / s) = L.mlim_divide_one(sn)
    h: 1 / (2 * s) == (1 / s) / 2 = L.mlim_half_recip(sn)
    e1: (x / s + s) / 2 == (x * (1 / s) + s) / 2 = by(d)
    e2: (1 / (2 * s)) * x + s / 2 == ((1 / s) / 2) * x + s / 2 = by(h)
    e3: (x * (1 / s) + s) / 2 == ((1 / s) / 2) * x + s / 2 = by(ring)
    return linarith(e1, e2, e3)


@theorem(theory='martingale_limits')
def mlim_split_rest(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], Zc: Fn[a, real], X: Fn[nat, a, real], Xc: Fn[nat, a, real], z: real, zc: real, r: real, n: nat):
    "What is left after cutting has a small reversed sequence."
    hz, hzc, hc, hcc, hr = given(has_expect(M, P, Z, z), has_expect(M, P, Zc, zc), all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Zc, Xc(k)) for k in nat), has_expect(M, P, lambda w: abs(Z(w) - Zc(w)), r))
    show(has_cond_expect(M, M, P, G(n), lambda w: Z(w) - Zc(w), lambda w: X(n, w) - Xc(n, w))
        and any(has_expect(M, P, lambda w: abs(X(n, w) - Xc(n, w)), q) and (q <= r) for q in real))
    a1: has_cond_expect(M, M, P, G(n), Z, X(n)) = hc
    a2: has_cond_expect(M, M, P, G(n), Zc, Xc(n)) = hcc
    neg: has_cond_expect(M, M, P, G(n), lambda w: -1 * Zc(w), lambda w: -1 * Xc(n, w)) = L.cond_expect_scale(a2)
    sum_: has_cond_expect(M, M, P, G(n), lambda w: Z(w) + -1 * Zc(w), lambda w: X(n, w) + -1 * Xc(n, w)) = L.cond_expect_add(a1, neg)
    for w in a:
        e1: Z(w) + -1 * Zc(w) == Z(w) - Zc(w) = by(ring)
        e2: X(n, w) + -1 * Xc(n, w) == X(n, w) - Xc(n, w) = by(ring)
    ce: has_cond_expect(M, M, P, G(n), lambda w: Z(w) - Zc(w), lambda w: X(n, w) - Xc(n, w)) = L.cond_expect_same(sum_, e1, e2)
    ac: any(has_expect(M, P, lambda w: abs(X(n, w) - Xc(n, w)), q) and (q <= r) for q in real) = L.mlim_abs_contract(ce, hr)
    return L.conjI(ce, ac)


@theorem(theory='martingale_limits')
def mlim_split_window(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], Zc: Fn[a, real], X: Fn[nat, a, real], Xc: Fn[nat, a, real], ec: Fn[nat, real], z: real, zc: real, r: real, c: real, m: nat, n: nat):
    "The window bound for a cut variable plus a remainder."
    hz, hzc, sg, sub, hd, hc, hcc, hr, he, hdif, cp, mn = given(has_expect(M, P, Z, z), has_expect(M, P, Zc, zc), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Zc, Xc(k)) for k in nat),
        has_expect(M, P, lambda w: abs(Z(w) - Zc(w)), r),
        all(has_expect(M, P, lambda w: Xc(k, w) * Xc(k, w), ec(k)) for k in nat),
        all(all(implies(i <= j, has_expect(M, P, lambda w: (Xc(i, w) - Xc(j, w)) * (Xc(i, w) - Xc(j, w)), ec(i) - ec(j))) for i in nat) for j in nat),
        0 < c, m <= n)
    show(c * c * P({w for w in a if any(m <= k and k <= n and 4 * c <= abs(X(k, w) - X(m, w)) for k in nat)}) <= (ec(m) - ec(n)) + 2 * r * c)
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)

    def R(k: nat, w: a):
        return X(k, w) - Xc(k, w)

    def Zr(w: a):
        return Z(w) - Zc(w)

    for k in nat:
        sr = L.mlim_split_rest(hz, hzc, hc, hcc, hr, G=G, X=X, Xc=Xc, n=k)
        ce: has_cond_expect(M, M, P, G(k), lambda w: Zr(w), lambda w: R(k, w)) = L.conjD1(sr)
        ac: any(has_expect(M, P, lambda w: abs(R(k, w)), q) and (q <= r) for q in real) = L.conjD2(sr)
        cpx: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cpy: has_cond_expect(M, M, P, G(k), Zc, Xc(k)) = hcc
        px = L.cond_expect_parts(cpx)
        py = L.cond_expect_parts(cpy)
        am: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(px))
        rxg: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(px)))))
        ryg: random_var(G(k), Xc(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(py)))))
        rx: random_var(M, X(k)) = L.mlim_rv_up_sigma(rxg, am)
        ry: random_var(M, Xc(k)) = L.mlim_rv_up_sigma(ryg, am)
        rr: random_var(M, lambda w: R(k, w)) = L.rv_sub(s, rx, ry)
    hzr: has_expect(M, P, lambda w: Zr(w), z - zc) = L.expect_sub(hz, hzc)
    c0: 0 <= c = linarith(cp)
    em: has_expect(M, P, lambda w: Xc(m, w) * Xc(m, w), ec(m)) = he
    d0: has_expect(M, P, lambda w: (Xc(m, w) - Xc(n, w)) * (Xc(m, w) - Xc(n, w)), ec(m) - ec(n)) = by(hdif, mn)
    ws: c * c * P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(Xc(k, w) - Xc(m, w)) for k in nat)}) <= ec(m) - ec(n) = L.mlim_window_square(hzc, sg, sub, hd, hcc, he, c0, mn, d0, G=G, X=Xc, e=ec, c=c, m=m, n=n)
    am_: any(has_expect(M, P, lambda w: abs(R(m, w)), q) and (q <= r) for q in real) = ac
    an_: any(has_expect(M, P, lambda w: abs(R(n, w)), q) and (q <= r) for q in real) = ac
    qm, hqm = choose(am_)
    qn, hqn = choose(an_)
    bm: has_expect(M, P, lambda w: abs(R(m, w)), qm) = L.conjD1(hqm)
    bn: has_expect(M, P, lambda w: abs(R(n, w)), qn) = L.conjD1(hqn)
    lm: qm <= r = L.conjD2(hqm)
    ln: qn <= r = L.conjD2(hqn)
    bs: has_expect(M, P, lambda w: abs(R(m, w)) + abs(R(n, w)), qm + qn) = L.expect_add(bm, bn)
    rm: random_var(M, lambda w: R(m, w)) = rr
    rn: random_var(M, lambda w: R(n, w)) = rr
    rd: random_var(M, lambda w: abs(R(m, w) - R(n, w))) = L.rv_abs(s, L.rv_sub(s, rm, rn))
    for w in a:
        tri: abs(R(m, w) - R(n, w)) <= abs(R(m, w) - 0) + abs(R(n, w) - 0) = L.mlim_abs_triangle
        z1: R(m, w) - 0 == R(m, w) = by(ring)
        z2: R(n, w) - 0 == R(n, w) = by(ring)
        s1: abs(R(m, w) - 0) == abs(R(m, w)) = L.mlim_abs_same(z1)
        s2: abs(R(n, w) - 0) == abs(R(n, w)) = L.mlim_abs_same(z2)
        up: abs(R(m, w) - R(n, w)) <= abs(R(m, w)) + abs(R(n, w)) = linarith(tri, s1, s2)
        pos: 0 <= abs(R(m, w) - R(n, w)) = L.real_abs_pos
        lo: -(abs(R(m, w)) + abs(R(n, w))) <= abs(R(m, w) - R(n, w)) = linarith(up, pos)
    ex: any(has_expect(M, P, lambda w: abs(R(m, w) - R(n, w)), q) for q in real) = L.expect_dominated(rd, bs, lo, up)
    q, hq = choose(ex)
    qle: q <= qm + qn = L.expect_mono(hq, bs, up)
    for k in nat:
        cek: has_cond_expect(M, M, P, G(k), lambda w: Zr(w), lambda w: R(k, w)) = ce
    wa: c * P({w for w in a if any(m <= k and k <= n and 2 * c <= abs(R(k, w) - R(m, w)) for k in nat)}) <= q = L.mlim_window_abs(hzr, sg, sub, hd, cek, c0, mn, hq, G=G, X=R, q=q, c=c, m=m, n=n)

    # the events
    A = {w for w in a if any(m <= k and k <= n and 4 * c <= abs(X(k, w) - X(m, w)) for k in nat)}
    B1 = {w for w in a if any(m <= k and k <= n and 2 * c <= abs(Xc(k, w) - Xc(m, w)) for k in nat)}
    B2 = {w for w in a if any(m <= k and k <= n and 2 * c <= abs(R(k, w) - R(m, w)) for k in nat)}
    for k in nat:
        rxk: random_var(M, X(k)) = rx
        ryk: random_var(M, Xc(k)) = ry
        rrk: random_var(M, lambda w: R(k, w)) = rr
    am2: A in M = L.mlim_event_window(s, rxk, c=4 * c, m=m, n=n)
    b1m: B1 in M = L.mlim_event_window(s, ryk, c=2 * c, m=m, n=n)
    b2m: B2 in M = L.mlim_event_window(s, rrk, c=2 * c, m=m, n=n, X=R)
    for w in a:
        i0: (w in A) == any(m <= k and k <= n and 4 * c <= abs(X(k, w) - X(m, w)) for k in nat) = L.member_collect
        i1: (w in B1) == any(m <= k and k <= n and 2 * c <= abs(Xc(k, w) - Xc(m, w)) for k in nat) = L.member_collect
        i2: (w in B2) == any(m <= k and k <= n and 2 * c <= abs(R(k, w) - R(m, w)) for k in nat) = L.member_collect
        if w in A:
            y: w in A
            ex1: any(m <= k and k <= n and 4 * c <= abs(X(k, w) - X(m, w)) for k in nat) = by(auto, i0, y)
            k, hk = choose(ex1)
            k1: m <= k = L.conjD1(hk)
            k2: k <= n = L.conjD1(L.conjD2(hk))
            k3: 4 * c <= abs(X(k, w) - X(m, w)) = L.conjD2(L.conjD2(hk))
            split: X(k, w) - X(m, w) - 0 == (Xc(k, w) - Xc(m, w)) - -1 * (R(k, w) - R(m, w)) = by(ring)
            tri: abs((Xc(k, w) - Xc(m, w)) - -1 * (R(k, w) - R(m, w))) <= abs((Xc(k, w) - Xc(m, w)) - 0) + abs(-1 * (R(k, w) - R(m, w)) - 0) = L.mlim_abs_triangle
            f1: (Xc(k, w) - Xc(m, w)) - 0 == Xc(k, w) - Xc(m, w) = by(ring)
            f2: -1 * (R(k, w) - R(m, w)) - 0 == -(R(k, w) - R(m, w)) = by(ring)
            g1: abs((Xc(k, w) - Xc(m, w)) - 0) == abs(Xc(k, w) - Xc(m, w)) = L.mlim_abs_same(f1)
            g2: abs(-1 * (R(k, w) - R(m, w)) - 0) == abs(-(R(k, w) - R(m, w))) = L.mlim_abs_same(f2)
            g3: abs(-(R(k, w) - R(m, w))) == abs(R(k, w) - R(m, w)) = L.mlim_abs_minus
            h0: X(k, w) - X(m, w) == (Xc(k, w) - Xc(m, w)) - -1 * (R(k, w) - R(m, w)) = by(ring)
            g4: abs(X(k, w) - X(m, w)) == abs((Xc(k, w) - Xc(m, w)) - -1 * (R(k, w) - R(m, w))) = L.mlim_abs_same(h0)
            tot: 4 * c <= abs(Xc(k, w) - Xc(m, w)) + abs(R(k, w) - R(m, w)) = linarith(k3, g4, tri, g1, g2, g3)
            if 2 * c <= abs(Xc(k, w) - Xc(m, w)):
                big: 2 * c <= abs(Xc(k, w) - Xc(m, w))
                cj: (m <= k) and (k <= n) and (2 * c <= abs(Xc(k, w) - Xc(m, w))) = L.conjI(k1, L.conjI(k2, big))
                e1: any(m <= j and j <= n and 2 * c <= abs(Xc(j, w) - Xc(m, w)) for j in nat) = by(cj, witness=k)
                in1: w in B1 = by(auto, i1, e1)
                o1: w in B1 or w in B2 = by(auto, in1)
            else:
                small: ~(2 * c <= abs(Xc(k, w) - Xc(m, w)))
                other: 2 * c <= abs(R(k, w) - R(m, w)) = linarith(tot, small)
                cj2: (m <= k) and (k <= n) and (2 * c <= abs(R(k, w) - R(m, w))) = L.conjI(k1, L.conjI(k2, other))
                e2x: any(m <= j and j <= n and 2 * c <= abs(R(j, w) - R(m, w)) for j in nat) = by(cj2, witness=k)
                in2: w in B2 = by(auto, i2, e2x)
                o2: w in B1 or w in B2 = by(auto, in2)
            o: w in B1 or w in B2 = by(auto, o1, o2)
        sb: implies(w in A, w in B1 or w in B2) = auto
    un: P(A) <= P(B1) + P(B2) = L.prob_union_le(hp, b1m, b2m, am2, sb)
    pn1: 0 <= P(B1) = L.prob_nonneg(hp, b1m)
    pn2: 0 <= P(B2) = L.prob_nonneg(hp, b2m)
    cc: 0 <= c * c = L.real_le_square
    u1: c * c * P(A) <= c * c * (P(B1) + P(B2)) = L.real_le_lmul(cc, un)
    u2: c * (c * P(B2)) <= c * q = L.real_le_lmul(c0, wa)
    u3: q <= 2 * r = linarith(qle, lm, ln)
    u4: c * q <= c * (2 * r) = L.real_le_lmul(c0, u3)
    d1: c * c * (P(B1) + P(B2)) == c * c * P(B1) + c * (c * P(B2)) = by(ring)
    d2: c * (2 * r) == 2 * r * c = by(ring)
    return linarith(u1, d1, ws, u2, u4, d2)


@theorem(theory='martingale_limits')
def mlim_split_mean(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], Zc: Fn[a, real], X: Fn[nat, a, real], Xc: Fn[nat, a, real], ec: Fn[nat, real], z: real, zc: real, r: real, s: real, m: nat, n: nat):
    "The mean distance of two terms for a cut variable plus a remainder."
    hz, hzc, hc, hcc, hr, hdif, sp, nm = given(has_expect(M, P, Z, z), has_expect(M, P, Zc, zc),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Zc, Xc(k)) for k in nat),
        has_expect(M, P, lambda w: abs(Z(w) - Zc(w)), r),
        all(all(implies(i <= j, has_expect(M, P, lambda w: (Xc(i, w) - Xc(j, w)) * (Xc(i, w) - Xc(j, w)), ec(i) - ec(j))) for i in nat) for j in nat),
        0 < s, n <= m)
    show(any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= ((ec(n) - ec(m)) / s + s) / 2 + 2 * r) for q in real))
    hp: prob_space(M, P) = L.expect_space(hz)
    sm: sigma_algebra(M) = L.prob_space_sigma(hp)

    def R(k: nat, w: a):
        return X(k, w) - Xc(k, w)

    for k in nat:
        sr = L.mlim_split_rest(hz, hzc, hc, hcc, hr, G=G, X=X, Xc=Xc, n=k)
        ac: any(has_expect(M, P, lambda w: abs(R(k, w)), q) and (q <= r) for q in real) = L.conjD2(sr)
        cpx: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cpy: has_cond_expect(M, M, P, G(k), Zc, Xc(k)) = hcc
        px = L.cond_expect_parts(cpx)
        py = L.cond_expect_parts(cpy)
        am: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(px))
        rxg: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(px)))))
        rx: random_var(M, X(k)) = L.mlim_rv_up_sigma(rxg, am)
    am_: any(has_expect(M, P, lambda w: abs(R(m, w)), q) and (q <= r) for q in real) = ac
    an_: any(has_expect(M, P, lambda w: abs(R(n, w)), q) and (q <= r) for q in real) = ac
    qm, hqm = choose(am_)
    qn, hqn = choose(an_)
    bm: has_expect(M, P, lambda w: abs(R(m, w)), qm) = L.conjD1(hqm)
    bn: has_expect(M, P, lambda w: abs(R(n, w)), qn) = L.conjD1(hqn)
    lm: qm <= r = L.conjD2(hqm)
    ln: qn <= r = L.conjD2(hqn)
    d0: has_expect(M, P, lambda w: (Xc(n, w) - Xc(m, w)) * (Xc(n, w) - Xc(m, w)), ec(n) - ec(m)) = by(hdif, nm)

    def D(w: a):
        return Xc(n, w) - Xc(m, w)

    def T(w: a):
        return (1 / (2 * s)) * (D(w) * D(w)) + s / 2

    sc: has_expect(M, P, lambda w: (1 / (2 * s)) * (D(w) * D(w)), (1 / (2 * s)) * (ec(n) - ec(m))) = L.expect_scale(d0)
    cn: has_expect(M, P, lambda w: s / 2, s / 2) = L.expect_const(hp)
    tt: has_expect(M, P, lambda w: T(w), (1 / (2 * s)) * (ec(n) - ec(m)) + s / 2) = L.expect_add(sc, cn)
    s1: has_expect(M, P, lambda w: T(w) + abs(R(m, w)), (1 / (2 * s)) * (ec(n) - ec(m)) + s / 2 + qm) = L.expect_add(tt, bm)
    s2: has_expect(M, P, lambda w: T(w) + abs(R(m, w)) + abs(R(n, w)), (1 / (2 * s)) * (ec(n) - ec(m)) + s / 2 + qm + qn) = L.expect_add(s1, bn)
    for w in a:
        h1: abs(D(w)) <= (D(w) * D(w) / s + s) / 2 = L.mlim_abs_le_square(sp, x=D(w), s=s)
        h2: (D(w) * D(w) / s + s) / 2 == T(w) = L.mlim_half_form(sp, x=D(w), s=s)
        h3: X(m, w) - X(n, w) == R(m, w) - R(n, w) - D(w) = by(ring)
        t1: abs((R(m, w) - R(n, w)) - D(w)) <= abs((R(m, w) - R(n, w)) - 0) + abs(D(w) - 0) = L.mlim_abs_triangle
        t2: abs(R(m, w) - R(n, w)) <= abs(R(m, w) - 0) + abs(R(n, w) - 0) = L.mlim_abs_triangle
        f0: (R(m, w) - R(n, w)) - 0 == R(m, w) - R(n, w) = by(ring)
        f1: R(m, w) - 0 == R(m, w) = by(ring)
        f2: R(n, w) - 0 == R(n, w) = by(ring)
        f3: D(w) - 0 == D(w) = by(ring)
        g0: abs((R(m, w) - R(n, w)) - 0) == abs(R(m, w) - R(n, w)) = L.mlim_abs_same(f0)
        g1: abs(R(m, w) - 0) == abs(R(m, w)) = L.mlim_abs_same(f1)
        g2: abs(R(n, w) - 0) == abs(R(n, w)) = L.mlim_abs_same(f2)
        g3: abs(D(w) - 0) == abs(D(w)) = L.mlim_abs_same(f3)
        g4: abs(X(m, w) - X(n, w)) == abs((R(m, w) - R(n, w)) - D(w)) = L.mlim_abs_same(h3)
        up: abs(X(m, w) - X(n, w)) <= T(w) + abs(R(m, w)) + abs(R(n, w)) = linarith(g4, t1, t2, g0, g1, g2, g3, h1, h2)
        pos: 0 <= abs(X(m, w) - X(n, w)) = L.real_abs_pos
        lo: -(T(w) + abs(R(m, w)) + abs(R(n, w))) <= abs(X(m, w) - X(n, w)) = linarith(up, pos)
    rm: random_var(M, X(m)) = rx
    rn: random_var(M, X(n)) = rx
    rd: random_var(M, lambda w: abs(X(m, w) - X(n, w))) = L.rv_abs(sm, L.rv_sub(sm, rm, rn))
    ex: any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) for q in real) = L.expect_dominated(rd, s2, lo, up)
    q, hq = choose(ex)
    qle: q <= (1 / (2 * s)) * (ec(n) - ec(m)) + s / 2 + qm + qn = L.expect_mono(hq, s2, up)
    fm: ((ec(n) - ec(m)) / s + s) / 2 == (1 / (2 * s)) * (ec(n) - ec(m)) + s / 2 = L.mlim_half_form2(sp, x=ec(n) - ec(m), s=s)
    le_: q <= ((ec(n) - ec(m)) / s + s) / 2 + 2 * r = linarith(qle, fm, lm, ln)
    fin: has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= ((ec(n) - ec(m)) / s + s) / 2 + 2 * r) = L.conjI(hq, le_)
    return by(fin, witness=q)


@theorem(theory='martingale_limits')
def mlim_quarter(x: real):
    h = given(0 < x)
    show(0 < x / 4)
    return linarith(h)


@theorem(theory='martingale_limits')
def mlim_positive_half(x: real):
    h = given(0 < x)
    show(0 < x / 2)
    return linarith(h)


@theorem(theory='martingale_limits')
def mlim_four_quarters(e: real):
    show(4 * (e / 4) == e)
    return by(ring)


@theorem(theory='martingale_limits')
def mlim_scale_bound(r: real, c: real, d: real):
    h, cp = given(r <= c * d / 4, 0 < c)
    show(2 * r * c <= c * c * d / 2)
    a1: 0 <= 2 * c = linarith(cp)
    a2: 2 * c * r <= 2 * c * (c * d / 4) = L.real_le_lmul(a1, h)
    a3: 2 * c * r == 2 * r * c = by(ring)
    a4: 2 * c * (c * d / 4) == c * c * d / 2 = by(ring)
    return linarith(a2, a3, a4)


@theorem(theory='martingale_limits')
def mlim_window_total(x: real, p: real, q: real, l: real, k: real, t: real):
    sw, lw, le1, nr, r2 = given(x <= (p - q) + t, l <= q, p - l <= abs(p - l), abs(p - l) < k / 2, t <= k / 2)
    show(x <= k)
    return linarith(sw, lw, le1, nr, r2)


@theorem(theory='martingale_limits')
def mlim_swap_factor(c: real, p: real, d: real):
    h = given(c * p <= c * d)
    show(p * c <= d * c)
    a1: p * c == c * p = by(ring)
    a2: d * c == c * d = by(ring)
    return linarith(h, a1, a2)


@theorem(theory='martingale_limits')
def mlim_div_le(x: real, s: real):
    sp, h = given(0 < s, x <= s * s)
    show(x / s <= s)
    j: (x / s <= s) == (x <= s * s) = L.real_le_ldiv_eq(sp)
    return by(j, h)


@theorem(theory='martingale_limits')
def mlim_reverse_uniform(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], z: real):
    "A reversed martingale of an integrable variable is uniformly Cauchy in probability and in mean."
    hz, sg, sub, hd, hc = given(has_expect(M, P, Z, z), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat))
    show(all(all(implies(0 < e, implies(0 < d, any(all(P({w for w in a if any(m <= k and k <= n and e <= abs(X(k, w) - X(m, w)) for k in nat)}) <= d for n in nat) for m in nat))) for d in real) for e in real)
        and all(implies(0 < t, any(all(all(implies(N <= n, implies(n <= m, any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= t) for q in real))) for m in nat) for n in nat) for N in nat)) for t in real))
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    for k in nat:
        cn0: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cp = L.cond_expect_parts(cn0)
        am: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
        rk: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
        rvk: random_var(M, X(k)) = L.mlim_rv_up_sigma(rk, am)

    for e in real:
        for d in real:
            if 0 < e and 0 < d:
                ed: 0 < e and 0 < d
                ep: 0 < e = L.conjD1(ed)
                dp: 0 < d = L.conjD2(ed)
                c = e / 4
                cp0: 0 < e / 4 = linarith(ep)
                t0: 0 < (e / 4) * d / 4 = L.mlim_quarter(L.real_lt_mul(cp0, dp))
                cut = L.mlim_cut(hz, t0)
                k0, h0 = choose(cut)
                zc, h1 = choose(h0)
                pc, h2 = choose(h1)
                r, h3 = choose(h2)
                def Zc(w: a):
                    return max(-real(k0), min(Z(w), real(k0)))

                hzc: has_expect(M, P, lambda w: Zc(w), zc) = L.conjD1(h3)
                hzc2: has_expect(M, P, lambda w: Zc(w) * Zc(w), pc) = L.conjD1(L.conjD2(h3))
                hr: has_expect(M, P, lambda w: abs(Z(w) - Zc(w)), r) = L.conjD1(L.conjD2(L.conjD2(h3)))
                rle: r <= (e / 4) * d / 4 = L.conjD2(L.conjD2(L.conjD2(h3)))
                for k in nat:
                    sgk: sigma_algebra(G(k)) = sg
                    cnx: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
                    amk: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(L.cond_expect_parts(cnx)))
                    ex0: any(has_cond_expect(M, M, P, G(k), lambda w: Zc(w), Y) for Y in mfuns) = L.cond_expect_exists(hzc, sgk, amk)
                sk: any(all(has_cond_expect(M, M, P, G(k), lambda w: Zc(w), Xc(k)) for k in nat) for Xc in mprocs) = by(L.skolem_thm, ex0)
                Xc, hxc = choose(sk)
                sq = L.mlim_square_means(hzc, hzc2, sg, sub, hd, hxc, G=G, X=Xc)
                ec, h4 = choose(sq)
                he: all(has_expect(M, P, lambda w: Xc(k, w) * Xc(k, w), ec(k)) for k in nat) = L.conjD1(h4)
                hpair: all(all(implies(i <= j, has_expect(M, P, lambda w: (Xc(i, w) - Xc(j, w)) * (Xc(i, w) - Xc(j, w)), ec(i) - ec(j))) for i in nat) for j in nat) = L.conjD1(L.conjD2(h4))
                hl: any(seq_lim(ec, l) and all(l <= ec(n) for n in nat) for l in real) = L.conjD2(L.conjD2(h4))
                l, h5 = choose(hl)
                lim: seq_lim(ec, l) = L.conjD1(h5)
                low: all(l <= ec(n) for n in nat) = L.conjD2(h5)
                t1: 0 < (e / 4) * (e / 4) * d / 2 = L.mlim_positive_half(L.real_lt_mul(L.real_lt_mul(cp0, cp0), dp))
                N1, near = choose(L.seq_lim_near(lim, t1))
                nn: N1 <= N1 = linarith
                nr: abs(ec(N1) - l) < (e / 4) * (e / 4) * d / 2 = near
                le1: ec(N1) - l <= abs(ec(N1) - l) = L.mlim_le_abs
                for n in nat:
                    mx: max(N1, n) == (n if N1 <= n else N1) = L.max_def
                    if N1 <= n:
                        c1: N1 <= n
                        e1: max(N1, n) == n = by(mx, L.if_P(c1))
                        o1a: N1 <= max(N1, n) = linarith(e1, c1)
                        o1b: n <= max(N1, n) = linarith(e1)
                        o1: N1 <= max(N1, n) and n <= max(N1, n) = L.conjI(o1a, o1b)
                    else:
                        c2: ~(N1 <= n)
                        e2: max(N1, n) == N1 = by(mx, L.if_not_P(c2))
                        c3: n <= N1 = linarith(c2)
                        o2a: N1 <= max(N1, n) = linarith(e2)
                        o2b: n <= max(N1, n) = linarith(e2, c3)
                        o2: N1 <= max(N1, n) and n <= max(N1, n) = L.conjI(o2a, o2b)
                    both: N1 <= max(N1, n) and n <= max(N1, n) = by(auto, o1, o2)
                    hm1: N1 <= max(N1, n) = L.conjD1(both)
                    hm2: n <= max(N1, n) = L.conjD2(both)
                    c1pos: 0 < e / 4 = cp0
                    sw: (e / 4) * (e / 4) * P({w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)}) <= (ec(N1) - ec(max(N1, n))) + 2 * r * (e / 4) = L.mlim_split_window(hz, hzc, sg, sub, hd, hc, hxc, hr, he, hpair, c1pos, hm1, G=G, X=X, Xc=Xc, ec=ec, c=e / 4, m=N1, n=max(N1, n))
                    lw: l <= ec(max(N1, n)) = low
                    r2: 2 * r * (e / 4) <= (e / 4) * (e / 4) * d / 2 = L.mlim_scale_bound(rle, cp0)
                    tot: (e / 4) * (e / 4) * P({w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)}) <= (e / 4) * (e / 4) * d = L.mlim_window_total(sw, lw, le1, nr, r2)
                    for k in nat:
                        rk2: random_var(M, X(k)) = rvk
                    big: {w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)} in M = L.mlim_event_window(s, rk2, c=4 * (e / 4), m=N1, n=max(N1, n))
                    small: {w for w in a if any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat)} in M = L.mlim_event_window(s, rk2, c=e, m=N1, n=n)
                    four: 4 * (e / 4) == e = L.mlim_four_quarters
                    for w in a:
                        i1: (w in {w for w in a if any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat)}) == any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat) = L.member_collect
                        i2: (w in {w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)}) == any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat) = L.member_collect
                        if any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat):
                            ex1: any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat)
                            k, hk = choose(ex1)
                            k1: N1 <= k = L.conjD1(hk)
                            k2: k <= n = L.conjD1(L.conjD2(hk))
                            k3: e <= abs(X(k, w) - X(N1, w)) = L.conjD2(L.conjD2(hk))
                            k4: k <= max(N1, n) = linarith(k2, hm2)
                            k5: 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) = linarith(k3, four)
                            cj: (N1 <= k) and (k <= max(N1, n)) and (4 * (e / 4) <= abs(X(k, w) - X(N1, w))) = L.conjI(k1, L.conjI(k4, k5))
                            ex2: any(N1 <= j and j <= max(N1, n) and 4 * (e / 4) <= abs(X(j, w) - X(N1, w)) for j in nat) = by(cj, witness=k)
                        imp: implies(any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat), any(N1 <= j and j <= max(N1, n) and 4 * (e / 4) <= abs(X(j, w) - X(N1, w)) for j in nat)) = auto
                        sb: implies(w in {w for w in a if any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat)}, w in {w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)}) = by(auto, i1, i2, imp)
                    pm: P({w for w in a if any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat)}) <= P({w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)}) = L.prob_mono(hp, small, big, sb)
                    cc: 0 < (e / 4) * (e / 4) = L.real_lt_mul(cp0, cp0)
                    dv: P({w for w in a if any(N1 <= k and k <= max(N1, n) and 4 * (e / 4) <= abs(X(k, w) - X(N1, w)) for k in nat)}) <= d = L.mlim_cancel_le(cc, L.mlim_swap_factor(tot))
                    res: P({w for w in a if any(N1 <= k and k <= n and e <= abs(X(k, w) - X(N1, w)) for k in nat)}) <= d = linarith(pm, dv)
                A1: any(all(P({w for w in a if any(m <= k and k <= n and e <= abs(X(k, w) - X(m, w)) for k in nat)}) <= d for n in nat) for m in nat) = by(res, witness=N1)
            A2: implies(0 < e, implies(0 < d, any(all(P({w for w in a if any(m <= k and k <= n and e <= abs(X(k, w) - X(m, w)) for k in nat)}) <= d for n in nat) for m in nat))) = auto

    for t in real:
        if 0 < t:
            tp: 0 < t
            qp: 0 < t / 4 = linarith(tp)
            cut2 = L.mlim_cut(hz, qp)
            k0, h0 = choose(cut2)
            zc, h1 = choose(h0)
            pc, h2 = choose(h1)
            r, h3 = choose(h2)
            def Zd(w: a):
                return max(-real(k0), min(Z(w), real(k0)))

            hzc: has_expect(M, P, lambda w: Zd(w), zc) = L.conjD1(h3)
            hzc2: has_expect(M, P, lambda w: Zd(w) * Zd(w), pc) = L.conjD1(L.conjD2(h3))
            hr: has_expect(M, P, lambda w: abs(Z(w) - Zd(w)), r) = L.conjD1(L.conjD2(L.conjD2(h3)))
            rle: r <= t / 4 = L.conjD2(L.conjD2(L.conjD2(h3)))
            for k in nat:
                sgk: sigma_algebra(G(k)) = sg
                cnx: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
                amk: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(L.cond_expect_parts(cnx)))
                ex0: any(has_cond_expect(M, M, P, G(k), lambda w: Zd(w), Y) for Y in mfuns) = L.cond_expect_exists(hzc, sgk, amk)
            sk: any(all(has_cond_expect(M, M, P, G(k), lambda w: Zd(w), Xc(k)) for k in nat) for Xc in mprocs) = by(L.skolem_thm, ex0)
            Xc, hxc = choose(sk)
            sq = L.mlim_square_means(hzc, hzc2, sg, sub, hd, hxc, G=G, X=Xc)
            ec, h4 = choose(sq)
            hpair: all(all(implies(i <= j, has_expect(M, P, lambda w: (Xc(i, w) - Xc(j, w)) * (Xc(i, w) - Xc(j, w)), ec(i) - ec(j))) for i in nat) for j in nat) = L.conjD1(L.conjD2(h4))
            hl: any(seq_lim(ec, l) and all(l <= ec(n) for n in nat) for l in real) = L.conjD2(L.conjD2(h4))
            l, h5 = choose(hl)
            lim: seq_lim(ec, l) = L.conjD1(h5)
            low: all(l <= ec(n) for n in nat) = L.conjD2(h5)
            hs: 0 < t / 2 = linarith(tp)
            sq2: 0 < (t / 2) * (t / 2) = L.real_lt_mul(hs, hs)
            N2, near2 = choose(L.seq_lim_near(lim, sq2))
            for n in nat:
                for m in nat:
                    if N2 <= n and n <= m:
                        cnd: N2 <= n and n <= m
                        o1: N2 <= n = L.conjD1(cnd)
                        o2: n <= m = L.conjD2(cnd)
                        nr2: abs(ec(n) - l) < (t / 2) * (t / 2) = near2
                        le2: ec(n) - l <= abs(ec(n) - l) = L.mlim_le_abs
                        lm: l <= ec(m) = low
                        dl: ec(n) - ec(m) <= (t / 2) * (t / 2) = linarith(nr2, le2, lm)
                        dv2: (ec(n) - ec(m)) / (t / 2) <= t / 2 = L.mlim_div_le(hs, dl)
                        sm = L.mlim_split_mean(hz, hzc, hc, hxc, hr, hpair, hs, o2, G=G, X=X, Xc=Xc, ec=ec, s=t / 2, m=m, n=n)
                        q, hq = choose(sm)
                        hq1: has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) = L.conjD1(hq)
                        hq2: q <= ((ec(n) - ec(m)) / (t / 2) + t / 2) / 2 + 2 * r = L.conjD2(hq)
                        hq3: q <= t = linarith(hq2, dv2, rle)
                        cj: has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= t) = L.conjI(hq1, hq3)
                        ex3: any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), y) and (y <= t) for y in real) = by(cj, witness=q)
                    imp2: implies(N2 <= n, implies(n <= m, any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), y) and (y <= t) for y in real))) = by(auto, ex3)
            B1: any(all(all(implies(N <= n, implies(n <= m, any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= t) for q in real))) for m in nat) for n in nat) for N in nat) = by(imp2, witness=N2)
        B2: implies(0 < t, any(all(all(implies(N <= n, implies(n <= m, any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= t) for q in real))) for m in nat) for n in nat) for N in nat)) = auto
    return L.conjI(A2, B2)


@theorem(theory='martingale_limits')
def mlim_tail_sigma(M: Set[Set[a]], G: Fn[nat, Set[Set[a]]]):
    "The sets that lie in every one of a sequence of sigma-algebras form a sigma-algebra."
    sg = given(all(sigma_algebra(G(k)) for k in nat))
    show(sigma_algebra({A for A in msets if all(A in G(k) for k in nat)}))
    F = {A for A in msets if all(A in G(k) for k in nat)}
    for A in msets:
        mF: (A in F) == all(A in G(k) for k in nat) = L.member_collect
    for k in nat:
        sk: sigma_algebra(G(k)) = sg
        pk = L.sigma_algebra_def(sk)
        uk: Set[a].univ in G(k) = L.conjD1(pk)
    mu_: (Set[a].univ in F) == all(Set[a].univ in G(k) for k in nat) = L.member_collect
    u: Set[a].univ in F = by(auto, mu_, uk)
    for A in msets:
        if A in F:
            h: A in F
            m2: (A in F) == all(A in G(k) for k in nat) = L.member_collect
            al: all(A in G(k) for k in nat) = by(m2, h)
            for k in nat:
                s2: sigma_algebra(G(k)) = sg
                c2: all(implies(B in G(k), diff(Set[a].univ, B) in G(k)) for B in msets) = L.conjD1(L.conjD2(L.sigma_algebra_def(s2)))
                ak: A in G(k) = al
                dk: diff(Set[a].univ, A) in G(k) = by(c2, ak)
            md: (diff(Set[a].univ, A) in F) == all(diff(Set[a].univ, A) in G(k) for k in nat) = L.member_collect
            r: diff(Set[a].univ, A) in F = by(auto, md, dk)
        cl: implies(A in F, diff(Set[a].univ, A) in F) = auto
    for Aq in msetseqs:
        if all(Aq(n) in F for n in nat):
            h2: all(Aq(n) in F for n in nat)
            for k in nat:
                for n in nat:
                    f1: Aq(n) in F = h2
                    mq: (Aq(n) in F) == all(Aq(n) in G(j) for j in nat) = L.member_collect
                    al2: all(Aq(n) in G(j) for j in nat) = by(auto, mq, f1)
                    ak2: Aq(n) in G(k) = al2
                s3: sigma_algebra(G(k)) = sg
                c3 = L.conjD2(L.conjD2(L.sigma_algebra_def(s3)))
                un: {x for x in a if any(x in Aq(n) for n in nat)} in G(k) = by(c3, ak2)
            mun: ({x for x in a if any(x in Aq(n) for n in nat)} in F) == all({x for x in a if any(x in Aq(n) for n in nat)} in G(k) for k in nat) = L.member_collect
            r2: {x for x in a if any(x in Aq(n) for n in nat)} in F = by(auto, mun, un)
        cu: implies(all(Aq(n) in F for n in nat), {x for x in a if any(x in Aq(n) for n in nat)} in F) = auto
    return by(auto, L.sigma_algebra_def(F), u, cl, cu)


@theorem(theory='martingale_limits')
def mlim_expect_on(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, A: Set[a]):
    "An integrable variable is integrable over an event."
    hx, am = given(has_expect(M, P, X, p), A in M)
    show(any(has_expect(M, P, lambda w: X(w) if w in A else real(0), q) for q in real))
    hp: prob_space(M, P) = L.expect_space(hx)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    rx: random_var(M, X) = L.expect_rv(hx)
    rr: random_var(M, lambda w: X(w) if w in A else real(0)) = L.rv_restrict(s, am, rx)
    ex: any(has_expect(M, P, lambda w: abs(X(w)), q) for q in real) = L.expect_abs(hx)
    q, hq = choose(ex)
    for w in a:
        le1: X(w) <= abs(X(w)) = L.mlim_le_abs
        le2: -X(w) <= abs(X(w)) = L.mlim_neg_le_abs
        ap: 0 <= abs(X(w)) = L.real_abs_pos
        if w in A:
            inn: w in A
            e: (X(w) if w in A else real(0)) == X(w) = L.if_P(inn)
            a1: -abs(X(w)) <= (X(w) if w in A else real(0)) = linarith(e, le2)
            b1: (X(w) if w in A else real(0)) <= abs(X(w)) = linarith(e, le1)
        else:
            nin: ~(w in A)
            e2: (X(w) if w in A else real(0)) == 0 = L.if_not_P(nin)
            a2: -abs(X(w)) <= (X(w) if w in A else real(0)) = linarith(e2, ap)
            b2: (X(w) if w in A else real(0)) <= abs(X(w)) = linarith(e2, ap)
        lo: -abs(X(w)) <= (X(w) if w in A else real(0)) = by(auto, a1, a2)
        up: (X(w) if w in A else real(0)) <= abs(X(w)) = by(auto, b1, b2)
    return L.expect_dominated(rr, hq, lo, up)


@theorem(theory='martingale_limits')
def mlim_identify(M: Set[Set[a]], P: Fn[Set[a], real], F: Set[Set[a]], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], Y: Fn[a, real], z: real, y: real, d: Fn[nat, real]):
    "A limit in mean of the conditional expectations is the conditional expectation given the intersection."
    sF, am, inG, hc, hz, hy, rvY, hd, dl = given(sigma_algebra(F), all(implies(B in F, B in M) for B in msets),
        all(all(implies(B in F, B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        has_expect(M, P, Z, z), has_expect(M, P, Y, y), random_var(F, Y),
        all(has_expect(M, P, lambda w: abs(X(k, w) - Y(w)), d(k)) for k in nat), seq_lim(d, 0))
    show(has_cond_expect(M, M, P, F, Z, Y))
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    iz: has_integral_on(M, M, P, Z, z) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M, P, Z, z), hz)
    iy: has_integral_on(M, M, P, Y, y) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M, P, Y, y), hy)
    puniv: P(Set[a].univ) == 1 = L.conjD2(iz)
    for A in msets:
        for r in real:
            if A in F and has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else real(0), r):
                cnd: A in F and has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else real(0), r)
                aF: A in F = L.conjD1(cnd)
                hz1: has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else real(0), r) = L.conjD2(cnd)
                aM: A in M = by(am, aF)
                exz: any(has_expect(M, P, lambda w: Z(w) if w in A else real(0), q) for q in real) = L.mlim_expect_on(hz, aM)
                exy: any(has_expect(M, P, lambda w: Y(w) if w in A else real(0), q) for q in real) = L.mlim_expect_on(hy, aM)
                qz, hqz = choose(exz)
                v, hv = choose(exy)
                jz: has_integral_on(M, M, P, lambda w: Z(w) if w in A else real(0), qz) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M, P, lambda w: Z(w) if w in A else real(0), qz), hqz)
                lz: has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else real(0), qz) = by(auto, L.has_integral_on_def, L.conjD1(jz))
                same: qz == r = L.lebesgue_integral_unique(lz, hz1)
                hr: has_expect(M, P, lambda w: Z(w) if w in A else real(0), r) = by(same, hqz)
                for k in nat:
                    ck: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
                    aG: A in G(k) = by(inG, aF)
                    cp = L.cond_expect_parts(ck)
                    tr: all(all(implies(B in G(k), implies(has_lebesgue_integral(M, P, lambda w: Z(w) if w in B else real(0), q), has_lebesgue_integral(M, P, lambda w: X(k, w) if w in B else real(0), q))) for q in real) for B in msets) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
                    lx: has_lebesgue_integral(M, P, lambda w: X(k, w) if w in A else real(0), r) = by(tr, aG, hz1)
                    am2: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
                    rxg: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
                    rx: random_var(M, X(k)) = L.mlim_rv_up_sigma(rxg, am2)
                    rxa: random_var(M, lambda w: X(k, w) if w in A else real(0)) = L.rv_restrict(s, aM, rx)
                    mo: measure_on(M, M, P) and (P(Set[a].univ) == 1) = by(auto, L.measure_on_prob(M, P), hp)
                    mo1: measure_on(M, M, P) = L.conjD1(mo)
                    io: has_integral_on(M, M, P, lambda w: X(k, w) if w in A else real(0), r) = by(auto, L.has_integral_on_def, mo1, rxa, lx)
                    hx: has_expect(M, P, lambda w: X(k, w) if w in A else real(0), r) = by(auto, L.has_expect_integral_on(M, P, lambda w: X(k, w) if w in A else real(0), r), io, puniv)
                    df: has_expect(M, P, lambda w: (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)), r - v) = L.expect_sub(hx, hv)
                    dk: has_expect(M, P, lambda w: abs(X(k, w) - Y(w)), d(k)) = hd
                    ng: has_expect(M, P, lambda w: -1 * abs(X(k, w) - Y(w)), -1 * d(k)) = L.expect_scale(dk)
                    for w in a:
                        p1: X(k, w) - Y(w) <= abs(X(k, w) - Y(w)) = L.mlim_le_abs
                        p2: -(X(k, w) - Y(w)) <= abs(X(k, w) - Y(w)) = L.mlim_neg_le_abs
                        ap: 0 <= abs(X(k, w) - Y(w)) = L.real_abs_pos
                        if w in A:
                            inn: w in A
                            e1: (X(k, w) if w in A else real(0)) == X(k, w) = L.if_P(inn)
                            e2: (Y(w) if w in A else real(0)) == Y(w) = L.if_P(inn)
                            u1: (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)) <= abs(X(k, w) - Y(w)) = linarith(e1, e2, p1)
                            l1: -1 * abs(X(k, w) - Y(w)) <= (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)) = linarith(e1, e2, p2)
                        else:
                            nin: ~(w in A)
                            e3: (X(k, w) if w in A else real(0)) == 0 = L.if_not_P(nin)
                            e4: (Y(w) if w in A else real(0)) == 0 = L.if_not_P(nin)
                            u2: (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)) <= abs(X(k, w) - Y(w)) = linarith(e3, e4, ap)
                            l2: -1 * abs(X(k, w) - Y(w)) <= (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)) = linarith(e3, e4, ap)
                        up: (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)) <= abs(X(k, w) - Y(w)) = by(auto, u1, u2)
                        lo: -1 * abs(X(k, w) - Y(w)) <= (X(k, w) if w in A else real(0)) - (Y(w) if w in A else real(0)) = by(auto, l1, l2)
                    o1: r - v <= d(k) = L.expect_mono(df, dk, up)
                    o2: -1 * d(k) <= r - v = L.expect_mono(ng, df, lo)
                    ub: r - v <= d(k) = o1
                    lb: v - r <= d(k) = linarith(o2)
                cl: seq_lim(lambda k: r - v, r - v) = L.seq_lim_const
                cm: seq_lim(lambda k: v - r, v - r) = L.seq_lim_const
                z1: r - v <= 0 = L.seq_lim_le(cl, dl, ub)
                z2: v - r <= 0 = L.seq_lim_le(cm, dl, lb)
                rv_: v == r = linarith(z1, z2)
                jy: has_integral_on(M, M, P, lambda w: Y(w) if w in A else real(0), v) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M, P, lambda w: Y(w) if w in A else real(0), v), hv)
                ly: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else real(0), v) = by(auto, L.has_integral_on_def, L.conjD1(jy))
                done: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else real(0), r) = by(rv_, ly)
            tr2: implies(A in F, implies(has_lebesgue_integral(M, P, lambda w: Z(w) if w in A else real(0), r), has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else real(0), r))) = by(auto, done)
    return L.cond_expect_intro(sF, am, L.conjD1(iz), L.conjD1(iy), rvY, tr2)


@theorem(theory='martingale_limits')
def mlim_between(x: real):
    h = given(0 <= x)
    show(-x <= x - 0)
    return linarith(h)


@theorem(theory='martingale_limits')
def mlim_below(x: real):
    h = given(0 <= x)
    show(x - 0 <= x)
    return linarith(h)


@theorem(theory='martingale_limits')
def mlim_abs_shift_lim(u: Fn[nat, real], l: real, c: real):
    h = given(seq_lim(u, l))
    show(seq_lim(lambda k: abs(u(k) - c), abs(l - c)))
    ad: seq_lim(lambda k: abs(u(k) - l), 0) = L.cexp_abs_diff_lim(h)
    for k in nat:
        t1: abs(u(k) - c) <= abs(u(k) - l) + abs(c - l) = L.mlim_abs_triangle
        t2: abs(l - c) <= abs(l - u(k)) + abs(c - u(k)) = L.mlim_abs_triangle
        m1: c - l == -(l - c) = by(ring)
        s1: abs(c - l) == abs(-(l - c)) = L.mlim_abs_same(m1)
        s1b: abs(-(l - c)) == abs(l - c) = L.mlim_abs_minus
        m2: l - u(k) == -(u(k) - l) = by(ring)
        s2: abs(l - u(k)) == abs(-(u(k) - l)) = L.mlim_abs_same(m2)
        s2b: abs(-(u(k) - l)) == abs(u(k) - l) = L.mlim_abs_minus
        m3: c - u(k) == -(u(k) - c) = by(ring)
        s3: abs(c - u(k)) == abs(-(u(k) - c)) = L.mlim_abs_same(m3)
        s3b: abs(-(u(k) - c)) == abs(u(k) - c) = L.mlim_abs_minus
        up: abs(u(k) - c) - abs(l - c) <= abs(u(k) - l) = linarith(t1, s1, s1b)
        lo: -(abs(u(k) - l)) <= abs(u(k) - c) - abs(l - c) = linarith(t2, s2, s2b, s3, s3b)
        bb: abs(abs(u(k) - c) - abs(l - c)) <= abs(u(k) - l) = by(L.real_abs_bounds, L.conjI(lo, up))
    return L.cexp_squeeze(bb, ad)


@theorem(theory='martingale_limits')
def mlim_rv_inter(G: Fn[nat, Set[Set[a]]], Y: Fn[a, real]):
    "A variable of every member of a sequence of families is a variable of their intersection."
    h = given(all(random_var(G(k), Y) for k in nat))
    show(random_var({A for A in msets if all(A in G(k) for k in nat)}, Y))
    F = {A for A in msets if all(A in G(k) for k in nat)}
    for d in real:
        for k in nat:
            r: random_var(G(k), Y) = h
            e: {w for w in a if Y(w) <= d} in G(k) = L.rv_le(r)
        m: ({w for w in a if Y(w) <= d} in F) == all({w for w in a if Y(w) <= d} in G(k) for k in nat) = L.member_collect
        q: {w for w in a if Y(w) <= d} in F = by(auto, m, e)
    return by(auto, L.random_var_def(F, Y), q)


@theorem(theory='martingale_limits')
def mlim_ae_of(M: Set[Set[a]], P: Fn[Set[a], real], C: Set[a], Q: Fn[a, bool]):
    "What follows from an almost sure event holds almost surely."
    hp, cm, one, qm, imp = given(prob_space(M, P), C in M, P(C) == 1, {w for w in a if Q(w)} in M, all(implies(w in C, Q(w)) for w in a))
    show(P({w for w in a if Q(w)}) == 1)
    for w in a:
        i2: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        if w in C:
            y: w in C
            qw: Q(w) = by(imp, y)
        q2: implies(w in C, Q(w)) = auto
        sb: implies(w in C, w in {w for w in a if Q(w)}) = by(auto, i2, q2)
    le_: P(C) <= P({w for w in a if Q(w)}) = L.prob_mono(hp, cm, qm, sb)
    up: P({w for w in a if Q(w)}) <= 1 = L.prob_le_1(hp, qm)
    return linarith(le_, up, one)


@theorem(theory='martingale_limits')
def mlim_reverse_finish(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], W: Fn[a, real], Lf: Fn[a, real], z: real):
    "From a limit of the cut sequence to the conditional expectation given the intersection."
    hz, sF, am, hc, hw, rvF, one, cm, hL, evi = given(has_expect(M, P, Z, z),
        sigma_algebra({A for A in msets if all(A in G(k) for k in nat)}),
        all(implies(B in {A for A in msets if all(A in G(k) for k in nat)}, B in M) for B in msets),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        has_cond_expect(M, M, P, {A for A in msets if all(A in G(k) for k in nat)}, Z, W),
        random_var({A for A in msets if all(A in G(k) for k in nat)}, Lf),
        P({w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}) == 1,
        {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)} in M,
        all(seq_lim(lambda n: X(n, w) if w in {w1 for w1 in a if any(seq_lim(lambda j: X(j, w1), l) for l in real)} else real(0), Lf(w)) for w in a),
        all(implies(0 < t, any(all(implies(N <= n, any(has_expect(M, P, lambda w: abs(Lf(w) - (X(n, w) if w in {w1 for w1 in a if any(seq_lim(lambda j: X(j, w1), l) for l in real)} else real(0))), u) and (u <= t) for u in real)) for n in nat) for N in nat)) for t in real))
    show((P({w for w in a if seq_lim(lambda n: X(n, w), W(w))}) == 1)
        and any(all(has_expect(M, P, lambda w: abs(X(n, w) - W(w)), d(n)) for n in nat) and seq_lim(d, 0) for d in mcoeffs))
    F = {A for A in msets if all(A in G(k) for k in nat)}
    C = {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)

    def Xr(n: nat, w: a):
        return X(n, w) if w in C else real(0)

    for k in nat:
        cn0: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cp = L.cond_expect_parts(cn0)
        amk: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
        rkg: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
        rvk: random_var(M, X(k)) = L.mlim_rv_up_sigma(rkg, amk)
        ex: has_expect(M, P, X(k), z) = L.cond_expect_mean(cn0, hz)
    for k in nat:
        rr: random_var(M, lambda w: Xr(k, w)) = L.rv_restrict(s, cm, rvk)
        eqm: {w for w in a if X(k, w) == Xr(k, w)} in M = L.rv_eq_event(hp, rvk, rr)
        for w in a:
            if w in C:
                inn: w in C
                i1: Xr(k, w) == X(k, w) = L.if_P(inn)
                es: X(k, w) == Xr(k, w) = by(i1)
            im: implies(w in C, X(k, w) == Xr(k, w)) = auto
        pe: P({w for w in a if X(k, w) == Xr(k, w)}) == 1 = L.mlim_ae_of(hp, cm, one, eqm, im)
        exk: has_expect(M, P, X(k), z) = ex
        xr: has_expect(M, P, lambda w: Xr(k, w), z) = L.expect_ae_same(exk, rr, pe)
    rLf: random_var(M, Lf) = L.mlim_rv_up_sigma(rvF, am)

    # the limit is integrable
    t1: 0 < real(1) = linarith
    ev1: any(all(implies(N <= n, any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= real(1)) for u in real)) for n in nat) for N in nat) = by(evi, t1)
    N0, hN0 = choose(ev1)
    nn: N0 <= N0 = linarith
    exu: any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(N0, w)), u) and (u <= real(1)) for u in real) = by(hN0, nn)
    u0, hu0 = choose(exu)
    du: has_expect(M, P, lambda w: abs(Lf(w) - Xr(N0, w)), u0) = L.conjD1(hu0)
    xr0: has_expect(M, P, lambda w: Xr(N0, w), z) = xr
    ax: any(has_expect(M, P, lambda w: abs(Xr(N0, w)), q) for q in real) = L.expect_abs(xr0)
    q0, hq0 = choose(ax)
    sum0: has_expect(M, P, lambda w: abs(Lf(w) - Xr(N0, w)) + abs(Xr(N0, w)), u0 + q0) = L.expect_add(du, hq0)
    for w in a:
        le1: abs(Lf(w) - 0) <= abs(Lf(w) - Xr(N0, w)) + abs(0 - Xr(N0, w)) = L.mlim_abs_triangle
        m1: Lf(w) - 0 == Lf(w) = by(ring)
        m2: 0 - Xr(N0, w) == -Xr(N0, w) = by(ring)
        s1: abs(Lf(w) - 0) == abs(Lf(w)) = L.mlim_abs_same(m1)
        s2: abs(0 - Xr(N0, w)) == abs(-Xr(N0, w)) = L.mlim_abs_same(m2)
        s3: abs(-Xr(N0, w)) == abs(Xr(N0, w)) = L.mlim_abs_minus
        up: abs(Lf(w)) <= abs(Lf(w) - Xr(N0, w)) + abs(Xr(N0, w)) = linarith(le1, s1, s2, s3)
        u1: Lf(w) <= abs(Lf(w)) = L.mlim_le_abs
        u2: -Lf(w) <= abs(Lf(w)) = L.mlim_neg_le_abs
        hi: Lf(w) <= abs(Lf(w) - Xr(N0, w)) + abs(Xr(N0, w)) = linarith(up, u1)
        lo: -(abs(Lf(w) - Xr(N0, w)) + abs(Xr(N0, w))) <= Lf(w) = linarith(up, u2)
    eL: any(has_expect(M, P, Lf, y) for y in real) = L.expect_dominated(rLf, sum0, lo, hi)
    y, hy = choose(eL)

    # the distance to the limit
    for k in nat:
        xrk: has_expect(M, P, lambda w: Xr(k, w), z) = xr
        rrk: random_var(M, lambda w: Xr(k, w)) = rr
        axk: any(has_expect(M, P, lambda w: abs(Xr(k, w)), q) for q in real) = L.expect_abs(xrk)
        qk, hqk = choose(axk)
        ayk: any(has_expect(M, P, lambda w: abs(Lf(w)), q) for q in real) = L.expect_abs(hy)
        ql, hql = choose(ayk)
        sm: has_expect(M, P, lambda w: abs(Xr(k, w)) + abs(Lf(w)), qk + ql) = L.expect_add(hqk, hql)
        rd: random_var(M, lambda w: abs(Xr(k, w) - Lf(w))) = L.rv_abs(s, L.rv_sub(s, rrk, rLf))
        for w in a:
            tri: abs(Xr(k, w) - Lf(w)) <= abs(Xr(k, w) - 0) + abs(Lf(w) - 0) = L.mlim_abs_triangle
            m1: Xr(k, w) - 0 == Xr(k, w) = by(ring)
            m2: Lf(w) - 0 == Lf(w) = by(ring)
            s1: abs(Xr(k, w) - 0) == abs(Xr(k, w)) = L.mlim_abs_same(m1)
            s2: abs(Lf(w) - 0) == abs(Lf(w)) = L.mlim_abs_same(m2)
            up: abs(Xr(k, w) - Lf(w)) <= abs(Xr(k, w)) + abs(Lf(w)) = linarith(tri, s1, s2)
            pos: 0 <= abs(Xr(k, w) - Lf(w)) = L.real_abs_pos
            lo: -(abs(Xr(k, w)) + abs(Lf(w))) <= abs(Xr(k, w) - Lf(w)) = linarith(up, pos)
        ed: any(has_expect(M, P, lambda w: abs(Xr(k, w) - Lf(w)), q) for q in real) = L.expect_dominated(rd, sm, lo, up)
    sk: any(all(has_expect(M, P, lambda w: abs(Xr(k, w) - Lf(w)), d(k)) for k in nat) for d in mcoeffs) = by(L.skolem_thm, ed)
    d, hdr = choose(sk)
    for k in nat:
        a1: has_expect(M, P, lambda w: abs(Xr(k, w) - Lf(w)), d(k)) = hdr
        rvk2: random_var(M, X(k)) = rvk
        rx: random_var(M, lambda w: abs(X(k, w) - Lf(w))) = L.rv_abs(s, L.rv_sub(s, rvk2, rLf))
        rr2: random_var(M, lambda w: abs(Xr(k, w) - Lf(w))) = L.expect_rv(a1)
        eqm: {w for w in a if abs(Xr(k, w) - Lf(w)) == abs(X(k, w) - Lf(w))} in M = L.rv_eq_event(hp, rr2, rx)
        for w in a:
            if w in C:
                inn: w in C
                i1: Xr(k, w) == X(k, w) = L.if_P(inn)
                es: abs(Xr(k, w) - Lf(w)) == abs(X(k, w) - Lf(w)) = by(i1)
            im: implies(w in C, abs(Xr(k, w) - Lf(w)) == abs(X(k, w) - Lf(w))) = auto
        pe: P({w for w in a if abs(Xr(k, w) - Lf(w)) == abs(X(k, w) - Lf(w))}) == 1 = L.mlim_ae_of(hp, cm, one, eqm, im)
        dX: has_expect(M, P, lambda w: abs(X(k, w) - Lf(w)), d(k)) = L.expect_ae_same(a1, rx, pe)
    for e in real:
        if 0 < e:
            ep: 0 < e
            hp2: 0 < e / 2 = L.mlim_positive_half(ep)
            ev2: any(all(implies(N <= n, any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= e / 2) for u in real)) for n in nat) for N in nat) = by(evi, hp2)
            N2, hN2 = choose(ev2)
            for n in nat:
                if N2 <= n:
                    o: N2 <= n
                    exn: any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= e / 2) for u in real) = by(hN2, o)
                    u, hu = choose(exn)
                    b1: has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) = L.conjD1(hu)
                    b2: u <= e / 2 = L.conjD2(hu)
                    for w in a:
                        m1: Lf(w) - Xr(n, w) == -(Xr(n, w) - Lf(w)) = by(ring)
                        s1: abs(Lf(w) - Xr(n, w)) == abs(-(Xr(n, w) - Lf(w))) = L.mlim_abs_same(m1)
                        s2: abs(-(Xr(n, w) - Lf(w))) == abs(Xr(n, w) - Lf(w)) = L.mlim_abs_minus
                        sw: abs(Lf(w) - Xr(n, w)) == abs(Xr(n, w) - Lf(w)) = linarith(s1, s2)
                        pos: 0 <= abs(Xr(n, w) - Lf(w)) = L.real_abs_pos
                    uu: u == u = L.eq_refl
                    b3: has_expect(M, P, lambda w: abs(Xr(n, w) - Lf(w)), u) = L.expect_same(b1, sw, uu)
                    a2: has_expect(M, P, lambda w: abs(Xr(n, w) - Lf(w)), d(n)) = hdr
                    du2: d(n) == u = L.expect_unique(a2, b3)
                    d0: 0 <= d(n) = L.expect_nonneg(a2, pos)
                    dz: abs(d(n) - 0) <= d(n) = by(L.real_abs_bounds, L.conjI(L.mlim_between(d0), L.mlim_below(d0)))
                    r_: abs(d(n) - 0) < e = linarith(dz, du2, b2, ep)
                imn: implies(N2 <= n, abs(d(n) - 0) < e) = auto
            exN: any(all(implies(N <= n, abs(d(n) - 0) < e) for n in nat) for N in nat) = by(imn, witness=N2)
        im_: implies(0 < e, any(all(implies(N <= n, abs(d(n) - 0) < e) for n in nat) for N in nat)) = auto
    dl: seq_lim(d, 0) = by(im_, L.seq_lim_def(d, real(0)))

    # identification
    for k in nat:
        for B in msets:
            mB: (B in F) == all(B in G(j) for j in nat) = L.member_collect
            if B in F:
                y1: B in F
                al: all(B in G(j) for j in nat) = by(mB, y1)
                r1: B in G(k) = al
            inG: implies(B in F, B in G(k)) = auto
    cl: has_cond_expect(M, M, P, F, Z, Lf) = L.mlim_identify(sF, am, inG, hc, hz, hy, rvF, dX, dl, G=G, X=X, d=d)
    N, hN3 = choose(L.cond_expect_unique(cl, hw))
    nF: N in F = L.conjD1(hN3)
    nm: N in M = L.conjD1(L.conjD2(hN3))
    n0: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN3)))
    same: all(implies(~(w in N), Lf(w) == W(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN3)))
    pw = L.cond_expect_parts(hw)
    rWF: random_var(F, W) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(pw)))))
    rW: random_var(M, W) = L.mlim_rv_up_sigma(rWF, am)

    C2 = {w for w in a if w in C and ~(w in N)}
    c2m: C2 in M = L.event_and(s, L.event_member(cm), L.event_not(s, L.event_member(nm)))
    for w in a:
        mc2: (w in C2) == (w in C and ~(w in N)) = L.member_collect
        sb: implies(w in C, w in C2 or w in N) = by(auto, mc2)
    un: P(C) <= P(C2) + P(N) = L.prob_union_le(hp, c2m, nm, cm, sb)
    up2: P(C2) <= 1 = L.prob_le_1(hp, c2m)
    one2: P(C2) == 1 = linarith(un, up2, one, n0)
    for k in nat:
        rvk3: random_var(M, X(k)) = rvk
    lm: {w for w in a if seq_lim(lambda n: X(n, w), W(w))} in M = L.event_seq_lim(s, rvk3, rW)
    for w in a:
        mc2: (w in C2) == (w in C and ~(w in N)) = L.member_collect
        if w in C2:
            y2: w in C2
            both: w in C and ~(w in N) = by(mc2, y2)
            inC: w in C = L.conjD1(both)
            outN: ~(w in N) = L.conjD2(both)
            lw: Lf(w) == W(w) = by(same, outN)
            full: seq_lim(lambda n: Xr(n, w), Lf(w)) = hL
            for n in nat:
                i1: Xr(n, w) == X(n, w) = L.if_P(inC)
            sx: seq_lim(lambda n: X(n, w), Lf(w)) = L.seq_lim_same(full, i1)
            res: seq_lim(lambda n: X(n, w), W(w)) = by(lw, sx)
        imq: implies(w in C2, seq_lim(lambda n: X(n, w), W(w))) = auto
    ae: P({w for w in a if seq_lim(lambda n: X(n, w), W(w))}) == 1 = L.mlim_ae_of(hp, c2m, one2, lm, imq)
    for k in nat:
        d1: has_expect(M, P, lambda w: abs(X(k, w) - Lf(w)), d(k)) = dX
        rvk4: random_var(M, X(k)) = rvk
        rxw: random_var(M, lambda w: abs(X(k, w) - W(w))) = L.rv_abs(s, L.rv_sub(s, rvk4, rW))
        rxl: random_var(M, lambda w: abs(X(k, w) - Lf(w))) = L.expect_rv(d1)
        eqm: {w for w in a if abs(X(k, w) - Lf(w)) == abs(X(k, w) - W(w))} in M = L.rv_eq_event(hp, rxl, rxw)
        for w in a:
            mc2: (w in C2) == (w in C and ~(w in N)) = L.member_collect
            if w in C2:
                y2: w in C2
                both: w in C and ~(w in N) = by(mc2, y2)
                outN: ~(w in N) = L.conjD2(both)
                lw: Lf(w) == W(w) = by(same, outN)
                es: abs(X(k, w) - Lf(w)) == abs(X(k, w) - W(w)) = by(lw)
            imq2: implies(w in C2, abs(X(k, w) - Lf(w)) == abs(X(k, w) - W(w))) = auto
        pe: P({w for w in a if abs(X(k, w) - Lf(w)) == abs(X(k, w) - W(w))}) == 1 = L.mlim_ae_of(hp, c2m, one2, eqm, imq2)
        fin_: has_expect(M, P, lambda w: abs(X(k, w) - W(w)), d(k)) = L.expect_ae_same(d1, rxw, pe)
    both_: all(has_expect(M, P, lambda w: abs(X(n, w) - W(w)), d(n)) for n in nat) and seq_lim(d, 0) = by(auto, fin_, dl)
    exd: any(all(has_expect(M, P, lambda w: abs(X(n, w) - W(w)), dd(n)) for n in nat) and seq_lim(dd, 0) for dd in mcoeffs) = by(both_, witness=d)
    return L.conjI(ae, exd)


@theorem(theory='martingale_limits')
def mlim_reverse_l1(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], W: Fn[a, real], z: real):
    "Redig, Theorem 9.1: E(Z | G n) converges almost surely and in L^1 to the conditional expectation given the intersection."
    hz, sg, sub, hd, hc, hw = given(has_expect(M, P, Z, z), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        has_cond_expect(M, M, P, {A for A in msets if all(A in G(k) for k in nat)}, Z, W))
    show((P({w for w in a if seq_lim(lambda n: X(n, w), W(w))}) == 1)
        and any(all(has_expect(M, P, lambda w: abs(X(n, w) - W(w)), d(n)) for n in nat) and seq_lim(d, 0) for d in mcoeffs))
    F = {A for A in msets if all(A in G(k) for k in nat)}
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    pw = L.cond_expect_parts(hw)
    sF: sigma_algebra(F) = L.conjD1(pw)
    am: all(implies(B in F, B in M) for B in msets) = L.conjD1(L.conjD2(pw))
    for k in nat:
        cn0: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cp = L.cond_expect_parts(cn0)
        amk: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
        rkg: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
        rvk: random_var(M, X(k)) = L.mlim_rv_up_sigma(rkg, amk)
        ex: has_expect(M, P, X(k), z) = L.cond_expect_mean(cn0, hz)
    uni = L.mlim_reverse_uniform(hz, sg, sub, hd, hc, G=G, X=X)
    ucp: all(all(implies(0 < e, implies(0 < d2, any(all(P({w for w in a if any(m <= k and k <= n and e <= abs(X(k, w) - X(m, w)) for k in nat)}) <= d2 for n in nat) for m in nat))) for d2 in real) for e in real) = L.conjD1(uni)
    umean: all(implies(0 < t, any(all(all(implies(N <= n, implies(n <= m, any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= t) for q in real))) for m in nat) for n in nat) for N in nat)) for t in real) = L.conjD2(uni)
    for k in nat:
        rvk1: random_var(M, X(k)) = rvk

    C = {w for w in a if any(seq_lim(lambda n: X(n, w), l) for l in real)}
    one: P(C) == 1 = L.mlim_ae_cauchy(hp, rvk1, ucp)
    cm: C in M = L.event_converges(s, rvk1)

    def Xr(n: nat, w: a):
        return X(n, w) if w in C else real(0)

    for k in nat:
        rr: random_var(M, lambda w: Xr(k, w)) = L.rv_restrict(s, cm, rvk)
    for w in a:
        mc: (w in C) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
        if w in C:
            inn: w in C
            exl: any(seq_lim(lambda n: X(n, w), l) for l in real) = by(auto, mc, inn)
            l0, hl0 = choose(exl)
            for n in nat:
                i1: Xr(n, w) == X(n, w) = L.if_P(inn)
                ee: X(n, w) == Xr(n, w) = by(i1)
            r1: seq_lim(lambda n: Xr(n, w), l0) = L.seq_lim_same(hl0, ee)
            a1: any(seq_lim(lambda n: Xr(n, w), l) for l in real) = by(r1, witness=l0)
        else:
            nin: ~(w in C)
            for n in nat:
                i0: Xr(n, w) == 0 = L.if_not_P(nin)
                ez: real(0) == Xr(n, w) = by(i0)
            c0: seq_lim(lambda n: real(0), 0) = L.seq_lim_const
            r2: seq_lim(lambda n: Xr(n, w), 0) = L.seq_lim_same(c0, ez)
            a2: any(seq_lim(lambda n: Xr(n, w), l) for l in real) = by(r2, witness=real(0))
        lx: any(seq_lim(lambda n: Xr(n, w), l) for l in real) = by(auto, a1, a2)
    skl: any(all(seq_lim(lambda n: Xr(n, w), Lm(w)) for w in a) for Lm in mfuns) = by(L.skolem_thm, lx)
    Lf, hLf = choose(skl)

    # the limit is measurable for every member of the decreasing family
    for N in nat:
        sN: sigma_algebra(G(N)) = sg
        for k in nat:
            kk: N <= k + N = arith
            for B in msets:
                if B in G(k + N):
                    y: B in G(k + N)
                    r: B in G(N) = L.mlim_down(hd, kk, y, G=G, A=B, m=N, n=k + N)
                dn: implies(B in G(k + N), B in G(N)) = auto
            c2: has_cond_expect(M, M, P, G(k + N), Z, X(k + N)) = hc
            r2: random_var(G(k + N), X(k + N)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.cond_expect_parts(c2))))))
            yv0: random_var(G(N), X(k + N)) = L.mlim_rv_up_sigma(r2, dn)
            yv: random_var(G(N), lambda w: X(k + N, w)) = yv0
        CN = {w for w in a if any(seq_lim(lambda k: X(k + N, w), l) for l in real)}
        cNm: CN in G(N) = L.event_converges(sN, yv, X=lambda k, w: X(k + N, w))
        for w in a:
            m1: (w in CN) == any(seq_lim(lambda k: X(k + N, w), l) for l in real) = L.member_collect
            mc: (w in C) == any(seq_lim(lambda n: X(n, w), l) for l in real) = L.member_collect
            for l in real:
                sh: seq_lim(lambda k: X(k + N, w), l) == seq_lim(lambda k: X(k, w), l) = L.mlim_seq_shift(u=lambda k: X(k, w), N0=N, l=l)
            exq: any(seq_lim(lambda k: X(k + N, w), l) for l in real) == any(seq_lim(lambda k: X(k, w), l) for l in real) = by(sh)
            same: (w in CN) == (w in C) = by(auto, m1, mc, exq)
        for k in nat:
            yr: random_var(G(N), lambda w: X(k + N, w) if w in CN else real(0)) = L.rv_restrict(sN, cNm, yv, X=lambda w: X(k + N, w))
        for w in a:
            for k in nat:
                e1: (X(k + N, w) if w in CN else real(0)) == Xr(k + N, w) = by(same)
            full: seq_lim(lambda n: Xr(n, w), Lf(w)) = hLf
            shf: seq_lim(lambda k: Xr(k + N, w), Lf(w)) == seq_lim(lambda k: Xr(k, w), Lf(w)) = L.mlim_seq_shift(u=lambda k: Xr(k, w), N0=N, l=Lf(w))
            tail: seq_lim(lambda k: Xr(k + N, w), Lf(w)) = by(shf, full)
            for k in nat:
                e2: Xr(k + N, w) == (X(k + N, w) if w in CN else real(0)) = by(e1)
            lw: seq_lim(lambda k: X(k + N, w) if w in CN else real(0), Lf(w)) = L.seq_lim_same(tail, e2)
        gl: random_var(G(N), Lf) = L.rv_limit(sN, yr, lw)
    rvF: random_var(F, Lf) = L.mlim_rv_inter(sF, gl)

    # the limit in mean
    for t in real:
        if 0 < t:
            tp: 0 < t
            exN: any(all(all(implies(N <= n, implies(n <= m, any(has_expect(M, P, lambda w: abs(X(m, w) - X(n, w)), q) and (q <= t) for q in real))) for m in nat) for n in nat) for N in nat) = by(umean, tp)
            N1, hN1 = choose(exN)
            for n in nat:
                if N1 <= n:
                    o: N1 <= n
                    for k in nat:
                        le_: n <= k + n = arith
                        ex1: any(has_expect(M, P, lambda w: abs(X(k + n, w) - X(n, w)), q) and (q <= t) for q in real) = by(hN1, o, le_)
                        q, hq = choose(ex1)
                        h1: has_expect(M, P, lambda w: abs(X(k + n, w) - X(n, w)), q) = L.conjD1(hq)
                        h2: q <= t = L.conjD2(hq)
                        rk2: random_var(M, lambda w: Xr(k + n, w)) = rr
                        rn2: random_var(M, lambda w: Xr(n, w)) = rr
                        rd: random_var(M, lambda w: abs(Xr(k + n, w) - Xr(n, w))) = L.rv_abs(s, L.rv_sub(s, rk2, rn2))
                        for w in a:
                            if w in C:
                                inn: w in C
                                i1: Xr(k + n, w) == X(k + n, w) = L.if_P(inn)
                                i2: Xr(n, w) == X(n, w) = L.if_P(inn)
                                es: abs(X(k + n, w) - X(n, w)) == abs(Xr(k + n, w) - Xr(n, w)) = by(i1, i2)
                            im: implies(w in C, abs(X(k + n, w) - X(n, w)) == abs(Xr(k + n, w) - Xr(n, w))) = auto
                        eqm: {w for w in a if abs(X(k + n, w) - X(n, w)) == abs(Xr(k + n, w) - Xr(n, w))} in M = L.rv_eq_event(hp, L.expect_rv(h1), rd)
                        pe: P({w for w in a if abs(X(k + n, w) - X(n, w)) == abs(Xr(k + n, w) - Xr(n, w))}) == 1 = L.mlim_ae_of(hp, cm, one, eqm, im)
                        h3: has_expect(M, P, lambda w: abs(Xr(k + n, w) - Xr(n, w)), q) = L.expect_ae_same(h1, rd, pe)
                        cj: has_expect(M, P, lambda w: abs(Xr(k + n, w) - Xr(n, w)), q) and (q <= t) = L.conjI(h3, h2)
                        ex2: any(has_expect(M, P, lambda w: abs(Xr(k + n, w) - Xr(n, w)), y) and (y <= t) for y in real) = by(cj, witness=q)
                    sk: any(all(has_expect(M, P, lambda w: abs(Xr(k + n, w) - Xr(n, w)), qs(k)) and (qs(k) <= t) for k in nat) for qs in mcoeffs) = by(L.skolem_thm, ex2)
                    qs, hqs = choose(sk)
                    for k in nat:
                        a1: has_expect(M, P, lambda w: abs(Xr(k + n, w) - Xr(n, w)), qs(k)) and (qs(k) <= t) = hqs
                        b1: has_expect(M, P, lambda w: abs(Xr(k + n, w) - Xr(n, w)), qs(k)) = L.conjD1(a1)
                        b2: qs(k) <= t = L.conjD2(a1)
                        for w in a:
                            pos: 0 <= abs(Xr(k + n, w) - Xr(n, w)) = L.real_abs_pos
                    for w in a:
                        full: seq_lim(lambda j: Xr(j, w), Lf(w)) = hLf
                        shf: seq_lim(lambda k: Xr(k + n, w), Lf(w)) == seq_lim(lambda k: Xr(k, w), Lf(w)) = L.mlim_seq_shift(u=lambda k: Xr(k, w), N0=n, l=Lf(w))
                        tail: seq_lim(lambda k: Xr(k + n, w), Lf(w)) = by(shf, full)
                        ab: seq_lim(lambda k: abs(Xr(k + n, w) - Xr(n, w)), abs(Lf(w) - Xr(n, w))) = L.mlim_abs_shift_lim(tail, c=Xr(n, w))
                    fa = L.mlim_fatou(hp, b1, pos, b2, ab, b=t)
                    fx: any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= t) for u in real) = fa
                imf: implies(N1 <= n, any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= t) for u in real)) = by(auto, fx)
            ev: any(all(implies(N <= n, any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= t) for u in real)) for n in nat) for N in nat) = by(imf, witness=N1)
        evi: implies(0 < t, any(all(implies(N <= n, any(has_expect(M, P, lambda w: abs(Lf(w) - Xr(n, w)), u) and (u <= t) for u in real)) for n in nat) for N in nat)) = by(auto, ev)

    res = L.mlim_reverse_finish(hz, sF, am, hc, hw, rvF, one, cm, hLf, evi, G=G, X=X, W=W, Lf=Lf)
    return res


@theorem(theory='martingale_limits')
def mlim_pm_low(d: real, u: real):
    h, k = given(0 <= d, d <= u)
    show(-u <= d - 0)
    return linarith(h, k)


@theorem(theory='martingale_limits')
def mlim_pm_up(d: real, u: real):
    h = given(d <= u)
    show(d - 0 <= u)
    return linarith(h)


@theorem(theory='martingale_limits')
def mlim_rv_patch(M: Set[Set[a]], C: Set[a], X: Fn[a, real], Y: Fn[a, real]):
    "A variable that is X on an event and Y off it."
    s, cm, rx, ry = given(sigma_algebra(M), C in M, random_var(M, X), random_var(M, Y))
    show(random_var(M, lambda w: X(w) if w in C else Y(w)))
    d: random_var(M, lambda w: X(w) - Y(w)) = L.rv_sub(s, rx, ry)
    r: random_var(M, lambda w: (X(w) - Y(w)) if w in C else real(0)) = L.rv_restrict(s, cm, d, X=lambda w: X(w) - Y(w))
    t: random_var(M, lambda w: ((X(w) - Y(w)) if w in C else real(0)) + Y(w)) = L.rv_add(s, r, ry)
    for w in a:
        if w in C:
            inn: w in C
            a1: ((X(w) - Y(w)) if w in C else real(0)) == X(w) - Y(w) = L.if_P(inn)
            a2: (X(w) if w in C else Y(w)) == X(w) = L.if_P(inn)
            e1: ((X(w) - Y(w)) if w in C else real(0)) + Y(w) == (X(w) if w in C else Y(w)) = linarith(a1, a2)
        else:
            nin: ~(w in C)
            b1: ((X(w) - Y(w)) if w in C else real(0)) == 0 = L.if_not_P(nin)
            b2: (X(w) if w in C else Y(w)) == Y(w) = L.if_not_P(nin)
            e2: ((X(w) - Y(w)) if w in C else real(0)) + Y(w) == (X(w) if w in C else Y(w)) = linarith(b1, b2)
        eq: ((X(w) - Y(w)) if w in C else real(0)) + Y(w) == (X(w) if w in C else Y(w)) = by(auto, e1, e2)
    return L.rv_same(t, eq)


@theorem(theory='martingale_limits')
def mlim_square_zero(d: Fn[nat, real]):
    h = given(seq_lim(d, 0))
    show(seq_lim(lambda k: d(k) * d(k), 0))
    for e in real:
        if 0 < e:
            pos: 0 < e
            m = min(e, real(1))
            mm: min(e, real(1)) == (e if e <= real(1) else real(1)) = L.real_min_def
            if e <= real(1):
                c1: e <= real(1)
                v1: min(e, real(1)) == e = by(mm, L.if_P(c1))
                a1x: 0 < min(e, real(1)) = linarith(v1, pos)
                a1y: min(e, real(1)) <= e = linarith(v1)
                a1z: min(e, real(1)) <= real(1) = linarith(v1, c1)
                a1: 0 < min(e, real(1)) and min(e, real(1)) <= e and min(e, real(1)) <= real(1) = L.conjI(a1x, L.conjI(a1y, a1z))
            else:
                c2: ~(e <= real(1))
                v2: min(e, real(1)) == real(1) = by(mm, L.if_not_P(c2))
                a2x: 0 < min(e, real(1)) = linarith(v2)
                a2y: min(e, real(1)) <= e = linarith(v2, c2)
                a2z: min(e, real(1)) <= real(1) = linarith(v2)
                a2: 0 < min(e, real(1)) and min(e, real(1)) <= e and min(e, real(1)) <= real(1) = L.conjI(a2x, L.conjI(a2y, a2z))
            mb: 0 < min(e, real(1)) and min(e, real(1)) <= e and min(e, real(1)) <= real(1) = by(auto, a1, a2)
            m1: 0 < min(e, real(1)) = L.conjD1(mb)
            m2: min(e, real(1)) <= e = L.conjD1(L.conjD2(mb))
            m3: min(e, real(1)) <= real(1) = L.conjD2(L.conjD2(mb))
            N1, near = choose(L.seq_lim_near(h, m1))
            for n in nat:
                if N1 <= n:
                    nr: abs(d(n) - 0) < min(e, real(1)) = near
                    z: d(n) - 0 == d(n) = by(ring)
                    zs: abs(d(n) - 0) == abs(d(n)) = L.mlim_abs_same(z)
                    sm: abs(d(n)) < min(e, real(1)) = linarith(nr, zs)
                    le1: abs(d(n)) <= real(1) = linarith(sm, m3)
                    ap: 0 <= abs(d(n)) = L.real_abs_pos
                    q1: abs(d(n)) * abs(d(n)) <= abs(d(n)) * real(1) = L.real_le_lmul(ap, le1)
                    q2: abs(d(n)) * real(1) == abs(d(n)) = by(ring)
                    sq: abs(d(n)) * abs(d(n)) == d(n) * d(n) = L.mlim_abs_square
                    dp: 0 <= d(n) * d(n) = L.real_le_square
                    ub: d(n) * d(n) < e = linarith(q1, q2, sq, sm, m2)
                    z2: d(n) * d(n) - 0 == d(n) * d(n) = by(ring)
                    zs2: abs(d(n) * d(n) - 0) == abs(d(n) * d(n)) = L.mlim_abs_same(z2)
                    ab: abs(d(n) * d(n)) == d(n) * d(n) = L.mlim_abs_of_nonneg(dp)
                    r: abs(d(n) * d(n) - 0) < e = linarith(zs2, ab, ub)
                imp: implies(N1 <= n, abs(d(n) * d(n) - 0) < e) = auto
            ex: any(all(implies(N <= n, abs(d(n) * d(n) - 0) < e) for n in nat) for N in nat) = by(imp, witness=N1)
        im: implies(0 < e, any(all(implies(N <= n, abs(d(n) * d(n) - 0) < e) for n in nat) for N in nat)) = auto
    return by(im, L.seq_lim_def(lambda k: d(k) * d(k), real(0)))


@theorem(theory='martingale_limits')
def mlim_square_lim(u: Fn[nat, real], l: real, c: real):
    h = given(seq_lim(u, l))
    show(seq_lim(lambda k: (u(k) - c) * (u(k) - c), (l - c) * (l - c)))
    d0: seq_lim(lambda k: u(k) + -l, l + -l) = L.seq_lim_add(h, L.seq_lim_const(c=-l))
    z: l + -l == 0 = by(ring)
    d: seq_lim(lambda k: u(k) + -l, 0) = by(z, d0)
    q: seq_lim(lambda k: (u(k) + -l) * (u(k) + -l), 0) = L.mlim_square_zero(d, d=lambda k: u(k) + -l)
    s1: seq_lim(lambda k: (2 * (l - c)) * (u(k) + -l), (2 * (l - c)) * 0) = L.seq_lim_scale(d, c=2 * (l - c))
    z1: (2 * (l - c)) * 0 == 0 = by(ring)
    s2: seq_lim(lambda k: (2 * (l - c)) * (u(k) + -l), 0) = by(z1, s1)
    a1: seq_lim(lambda k: (u(k) + -l) * (u(k) + -l) + (2 * (l - c)) * (u(k) + -l), 0 + 0) = L.seq_lim_add(q, s2)
    a2: seq_lim(lambda k: (u(k) + -l) * (u(k) + -l) + (2 * (l - c)) * (u(k) + -l) + (l - c) * (l - c), 0 + 0 + (l - c) * (l - c)) = L.seq_lim_add(a1, L.seq_lim_const(c=(l - c) * (l - c)))
    for k in nat:
        e: (u(k) + -l) * (u(k) + -l) + (2 * (l - c)) * (u(k) + -l) + (l - c) * (l - c) == (u(k) - c) * (u(k) - c) = by(ring)
    m: seq_lim(lambda k: (u(k) - c) * (u(k) - c), 0 + 0 + (l - c) * (l - c)) = L.seq_lim_same(a2, e)
    f: 0 + 0 + (l - c) * (l - c) == (l - c) * (l - c) = by(ring)
    return by(f, m)


@theorem(theory='martingale_limits')
def mlim_reverse_l2(M: Set[Set[a]], P: Fn[Set[a], real], G: Fn[nat, Set[Set[a]]], Z: Fn[a, real], X: Fn[nat, a, real], W: Fn[a, real], z: real, p: real):
    "Redig, Theorem 9.1: for a square integrable variable the convergence is also in L^2."
    hz, x2, sg, sub, hd, hc, hw = given(has_expect(M, P, Z, z), has_expect(M, P, lambda w: Z(w) * Z(w), p), all(sigma_algebra(G(k)) for k in nat),
        all(all(implies(B in G(k), B in M) for B in msets) for k in nat),
        all(all(implies(B in G(Suc(k)), B in G(k)) for B in msets) for k in nat),
        all(has_cond_expect(M, M, P, G(k), Z, X(k)) for k in nat),
        has_cond_expect(M, M, P, {A for A in msets if all(A in G(k) for k in nat)}, Z, W))
    show(any(all(has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), d(n)) for n in nat) and seq_lim(d, 0) for d in mcoeffs))
    hp: prob_space(M, P) = L.expect_space(hz)
    s: sigma_algebra(M) = L.prob_space_sigma(hp)
    l1 = L.mlim_reverse_l1(hz, sg, sub, hd, hc, hw, G=G, X=X, W=W)
    one: P({w for w in a if seq_lim(lambda n: X(n, w), W(w))}) == 1 = L.conjD1(l1)
    pw = L.cond_expect_parts(hw)
    am: all(implies(B in {A for A in msets if all(A in G(k) for k in nat)}, B in M) for B in msets) = L.conjD1(L.conjD2(pw))
    rWF: random_var({A for A in msets if all(A in G(k) for k in nat)}, W) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(pw)))))
    rW: random_var(M, W) = L.mlim_rv_up_sigma(rWF, am)
    for k in nat:
        cn0: has_cond_expect(M, M, P, G(k), Z, X(k)) = hc
        cp = L.cond_expect_parts(cn0)
        amk: all(implies(B in G(k), B in M) for B in msets) = L.conjD1(L.conjD2(cp))
        rkg: random_var(G(k), X(k)) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(cp)))))
        rvk: random_var(M, X(k)) = L.mlim_rv_up_sigma(rkg, amk)
    sq = L.mlim_square_means(hz, x2, sg, sub, hd, hc, G=G, X=X)
    e, h4 = choose(sq)
    hpair: all(all(implies(i <= j, has_expect(M, P, lambda w: (X(i, w) - X(j, w)) * (X(i, w) - X(j, w)), e(i) - e(j))) for i in nat) for j in nat) = L.conjD1(L.conjD2(h4))
    hl: any(seq_lim(e, l) and all(l <= e(n) for n in nat) for l in real) = L.conjD2(L.conjD2(h4))
    l, h5 = choose(hl)
    lim: seq_lim(e, l) = L.conjD1(h5)
    low: all(l <= e(n) for n in nat) = L.conjD2(h5)

    C = {w for w in a if seq_lim(lambda n: X(n, w), W(w))}
    for k in nat:
        rvk1: random_var(M, X(k)) = rvk
    cm: C in M = L.event_seq_lim(s, rvk1, rW)

    def Xr(n: nat, w: a):
        return X(n, w) if w in C else W(w)

    for k in nat:
        rr: random_var(M, lambda w: Xr(k, w)) = L.mlim_rv_patch(s, cm, rvk, rW)
    for w in a:
        mc: (w in C) == seq_lim(lambda n: X(n, w), W(w)) = L.member_collect
        if w in C:
            inn: w in C
            full: seq_lim(lambda n: X(n, w), W(w)) = by(mc, inn)
            for n in nat:
                i1: Xr(n, w) == X(n, w) = L.if_P(inn)
                ee: X(n, w) == Xr(n, w) = by(i1)
            r1: seq_lim(lambda n: Xr(n, w), W(w)) = L.seq_lim_same(full, ee)
        else:
            nin: ~(w in C)
            for n in nat:
                i0: Xr(n, w) == W(w) = L.if_not_P(nin)
                ez: W(w) == Xr(n, w) = by(i0)
            c0: seq_lim(lambda n: W(w), W(w)) = L.seq_lim_const
            r2: seq_lim(lambda n: Xr(n, w), W(w)) = L.seq_lim_same(c0, ez)
        conv: seq_lim(lambda n: Xr(n, w), W(w)) = by(auto, r1, r2)

    for n in nat:
        for k in nat:
            le_: n <= k + n = arith
            d0: has_expect(M, P, lambda w: (X(n, w) - X(k + n, w)) * (X(n, w) - X(k + n, w)), e(n) - e(k + n)) = by(hpair, le_)
            rk2: random_var(M, lambda w: Xr(k + n, w)) = rr
            rn2: random_var(M, lambda w: Xr(n, w)) = rr
            rd: random_var(M, lambda w: (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w))) = L.rv_square(s, L.rv_sub(s, rk2, rn2))
            for w in a:
                if w in C:
                    inn: w in C
                    i1: Xr(k + n, w) == X(k + n, w) = L.if_P(inn)
                    i2: Xr(n, w) == X(n, w) = L.if_P(inn)
                    es0: (X(n, w) - X(k + n, w)) * (X(n, w) - X(k + n, w)) == (X(k + n, w) - X(n, w)) * (X(k + n, w) - X(n, w)) = by(ring)
                    es: (X(n, w) - X(k + n, w)) * (X(n, w) - X(k + n, w)) == (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w)) = by(es0, i1, i2)
                im: implies(w in C, (X(n, w) - X(k + n, w)) * (X(n, w) - X(k + n, w)) == (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w))) = auto
            eqm: {w for w in a if (X(n, w) - X(k + n, w)) * (X(n, w) - X(k + n, w)) == (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w))} in M = L.rv_eq_event(hp, L.expect_rv(d0), rd)
            pe: P({w for w in a if (X(n, w) - X(k + n, w)) * (X(n, w) - X(k + n, w)) == (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w))}) == 1 = L.mlim_ae_of(hp, cm, one, eqm, im)
            h3: has_expect(M, P, lambda w: (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w)), e(n) - e(k + n)) = L.expect_ae_same(d0, rd, pe)
            lw: l <= e(k + n) = low
            bb: e(n) - e(k + n) <= e(n) - l = linarith(lw)
        for k in nat:
            for w in a:
                pos: 0 <= (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w)) = L.real_le_square
        for w in a:
            full: seq_lim(lambda j: Xr(j, w), W(w)) = conv
            shf: seq_lim(lambda k: Xr(k + n, w), W(w)) == seq_lim(lambda k: Xr(k, w), W(w)) = L.mlim_seq_shift(u=lambda k: Xr(k, w), N0=n, l=W(w))
            tail: seq_lim(lambda k: Xr(k + n, w), W(w)) = by(shf, full)
            ab: seq_lim(lambda k: (Xr(k + n, w) - Xr(n, w)) * (Xr(k + n, w) - Xr(n, w)), (W(w) - Xr(n, w)) * (W(w) - Xr(n, w))) = L.mlim_square_lim(tail, c=Xr(n, w))
        fa = L.mlim_fatou(hp, h3, pos, bb, ab, b=e(n) - l)
        fx: any(has_expect(M, P, lambda w: (W(w) - Xr(n, w)) * (W(w) - Xr(n, w)), q) and (q <= e(n) - l) for q in real) = fa
        q, hq = choose(fx)
        b1: has_expect(M, P, lambda w: (W(w) - Xr(n, w)) * (W(w) - Xr(n, w)), q) = L.conjD1(hq)
        b2: q <= e(n) - l = L.conjD2(hq)
        rXn: random_var(M, X(n)) = rvk
        rdx: random_var(M, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w))) = L.rv_square(s, L.rv_sub(s, rXn, rW))
        rb1: random_var(M, lambda w: (W(w) - Xr(n, w)) * (W(w) - Xr(n, w))) = L.expect_rv(b1)
        for w in a:
            if w in C:
                inn: w in C
                i3: Xr(n, w) == X(n, w) = L.if_P(inn)
                s0: (W(w) - X(n, w)) * (W(w) - X(n, w)) == (X(n, w) - W(w)) * (X(n, w) - W(w)) = by(ring)
                es: (W(w) - Xr(n, w)) * (W(w) - Xr(n, w)) == (X(n, w) - W(w)) * (X(n, w) - W(w)) = by(i3, s0)
            im2: implies(w in C, (W(w) - Xr(n, w)) * (W(w) - Xr(n, w)) == (X(n, w) - W(w)) * (X(n, w) - W(w))) = auto
        eqm2: {w for w in a if (W(w) - Xr(n, w)) * (W(w) - Xr(n, w)) == (X(n, w) - W(w)) * (X(n, w) - W(w))} in M = L.rv_eq_event(hp, rb1, rdx)
        pe2: P({w for w in a if (W(w) - Xr(n, w)) * (W(w) - Xr(n, w)) == (X(n, w) - W(w)) * (X(n, w) - W(w))}) == 1 = L.mlim_ae_of(hp, cm, one, eqm2, im2)
        res: has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), q) = L.expect_ae_same(b1, rdx, pe2)
        fin: has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), q) and (q <= e(n) - l) = L.conjI(res, b2)
        ex: any(has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), y) and (y <= e(n) - l) for y in real) = by(fin, witness=q)
    sk: any(all(has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), d(n)) and (d(n) <= e(n) - l) for n in nat) for d in mcoeffs) = by(L.skolem_thm, ex)
    d, hd2 = choose(sk)
    for n in nat:
        a1: has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), d(n)) and (d(n) <= e(n) - l) = hd2
        ds: has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), d(n)) = L.conjD1(a1)
        du: d(n) <= e(n) - l = L.conjD2(a1)
        for w in a:
            pos2: 0 <= (X(n, w) - W(w)) * (X(n, w) - W(w)) = L.real_le_square
        d0n: 0 <= d(n) = L.expect_nonneg(ds, pos2)
        dz: abs(d(n) - 0) <= e(n) + -1 * l = by(L.real_abs_bounds, L.conjI(L.mlim_pm_low(d0n, du), L.mlim_pm_up(du)))
    c1: seq_lim(lambda n: e(n) + -1 * l, l + -1 * l) = L.seq_lim_add(lim, L.seq_lim_const(c=-1 * l))
    z3: l + -1 * l == 0 = by(ring)
    c2: seq_lim(lambda n: e(n) + -1 * l, 0) = by(z3, c1)
    dl: seq_lim(d, 0) = L.cexp_squeeze(dz, c2)
    both: all(has_expect(M, P, lambda w: (X(n, w) - W(w)) * (X(n, w) - W(w)), d(n)) for n in nat) and seq_lim(d, 0) = by(auto, ds, dl)
    return by(both, witness=d)


@theorem(theory='martingale_limits')
def mlim_cylinders_add(Y: Fn[nat, a, real], S: Set[a], n: nat, j: nat):
    "A cylinder set of length n is one of every greater length."
    show(implies(S in mlim_cylinders(Y, n), S in mlim_cylinders(Y, n + j)))
    match j:
        case 0:
            e: n + 0 == n = arith
            if S in mlim_cylinders(Y, n):
                h: S in mlim_cylinders(Y, n)
                r0: S in mlim_cylinders(Y, n + 0) = by(e, h)
            r1: implies(S in mlim_cylinders(Y, n), S in mlim_cylinders(Y, n + 0)) = auto
        case Suc(k):
            ih0: implies(S in mlim_cylinders(Y, n), S in mlim_cylinders(Y, n + k)) = mlim_cylinders_add(Y, S, n, k)
            if S in mlim_cylinders(Y, n):
                h: S in mlim_cylinders(Y, n)
                ih: S in mlim_cylinders(Y, n + k) = by(ih0, h)
                st: S in mlim_cylinders(Y, Suc(n + k)) = L.mlim_cylinders_step(ih)
                e1: Suc(n + k) == n + Suc(k) = arith
                r: S in mlim_cylinders(Y, n + Suc(k)) = by(e1, st)
            r2: implies(S in mlim_cylinders(Y, n), S in mlim_cylinders(Y, n + Suc(k))) = auto


@theorem(theory='martingale_limits')
def mlim_past_add(Y: Fn[nat, a, real], S: Set[a], n: nat, j: nat):
    "The past only grows."
    show(implies(S in mlim_past(Y, n), S in mlim_past(Y, n + j)))
    match j:
        case 0:
            e: n + 0 == n = arith
            if S in mlim_past(Y, n):
                h: S in mlim_past(Y, n)
                r0: S in mlim_past(Y, n + 0) = by(e, h)
            r1: implies(S in mlim_past(Y, n), S in mlim_past(Y, n + 0)) = auto
        case Suc(k):
            ih0: implies(S in mlim_past(Y, n), S in mlim_past(Y, n + k)) = mlim_past_add(Y, S, n, k)
            if S in mlim_past(Y, n):
                h: S in mlim_past(Y, n)
                ih: S in mlim_past(Y, n + k) = by(ih0, h)
                st: S in mlim_past(Y, Suc(n + k)) = L.mlim_past_up(ih)
                e1: Suc(n + k) == n + Suc(k) = arith
                r: S in mlim_past(Y, n + Suc(k)) = by(e1, st)
            r2: implies(S in mlim_past(Y, n), S in mlim_past(Y, n + Suc(k))) = auto


@theorem(theory='martingale_limits')
def mlim_shift_cylinder(Y: Fn[nat, a, real], S: Set[a], n: nat, m: nat):
    "A cylinder set of the variables from time n on is a cylinder set of all variables."
    h = given(S in mlim_cylinders(lambda i: Y(n + i), m))
    show(S in mlim_cylinders(Y, n + m))
    B, hB = choose(L.mlim_cylinders_member(h, Y=lambda i: Y(n + i), n=m))
    ev: all(implies(i < m, event_of(Y(n + i), B(i))) for i in nat) = L.conjD1(hB)
    iff_: all((w in S) == all(implies(i < m, w in B(i)) for i in nat) for w in a) = L.conjD2(hB)

    def D(j: nat):
        return {w for w in a if True} if j < n else B(j - n)

    for w in a:
        u1: (w in {w for w in a if True}) == True = L.member_collect
        ut: w in {w for w in a if True} = by(auto, u1)
    for j in nat:
        if j < n + m:
            l: j < n + m
            if j < n:
                o: j < n
                v: D(j) == {w for w in a if True} = L.if_P(o)
                z: any(all((w in {w for w in a if True}) == (Y(j, w) <= c) for w in a) for c in real) or all(w in {w for w in a if True} for w in a) = by(auto, ut)
                e1: event_of(Y(j), {w for w in a if True}) = L.event_of_base(z)
                r1: event_of(Y(j), D(j)) = by(v, e1)
            else:
                o2: ~(j < n)
                v2: D(j) == B(j - n) = L.if_not_P(o2)
                lt: j - n < m = arith
                back: n + (j - n) == j = arith
                e2: event_of(Y(n + (j - n)), B(j - n)) = by(ev, lt)
                e3: event_of(Y(j), B(j - n)) = by(back, e2)
                r2: event_of(Y(j), D(j)) = by(v2, e3)
            r: event_of(Y(j), D(j)) = by(auto, r1, r2)
        ev2: implies(j < n + m, event_of(Y(j), D(j))) = auto
    for w in a:
        iw: (w in S) == all(implies(i < m, w in B(i)) for i in nat) = iff_
        utw: w in {w for w in a if True} = ut
        if w in S:
            y: w in S
            al: all(implies(i < m, w in B(i)) for i in nat) = by(iw, y)
            for j in nat:
                if j < n + m:
                    l2: j < n + m
                    if j < n:
                        o: j < n
                        v: D(j) == {w for w in a if True} = L.if_P(o)
                        q1: w in D(j) = by(v, utw)
                    else:
                        o2: ~(j < n)
                        v2: D(j) == B(j - n) = L.if_not_P(o2)
                        lt: j - n < m = arith
                        z: w in B(j - n) = by(al, lt)
                        q2: w in D(j) = by(v2, z)
                    q: w in D(j) = by(auto, q1, q2)
                imq: implies(j < n + m, w in D(j)) = auto
        fw: implies(w in S, all(implies(j < n + m, w in D(j)) for j in nat)) = auto
        if all(implies(j < n + m, w in D(j)) for j in nat):
            al2: all(implies(j < n + m, w in D(j)) for j in nat)
            for i in nat:
                if i < m:
                    o3: i < m
                    lt3: n + i < n + m = arith
                    d: w in D(n + i) = by(al2, lt3)
                    no: ~(n + i < n) = arith
                    v3: D(n + i) == B(n + i - n) = L.if_not_P(no)
                    e4: n + i - n == i = arith
                    v4: D(n + i) == B(i) = by(v3, e4)
                    z3: w in B(i) = by(v4, d)
                imi: implies(i < m, w in B(i)) = auto
            r3: w in S = by(iw, imi)
        bw: implies(all(implies(j < n + m, w in D(j)) for j in nat), w in S) = auto
        both: (w in S) == all(implies(j < n + m, w in D(j)) for j in nat) = by(auto, fw, bw)
    comp = {w for w in a if all(implies(j < n + m, w in D(j)) for j in nat)}
    c: comp in mlim_cylinders(Y, n + m) = L.mlim_cylinder(ev2, Y=Y, A=D, n=n + m)
    for w in a:
        mc: (w in comp) == all(implies(j < n + m, w in D(j)) for j in nat) = L.member_collect
        bw2: (w in S) == all(implies(j < n + m, w in D(j)) for j in nat) = both
        eq: (w in S) == (w in comp) = by(mc, bw2)
    se: S == comp = L.member_ext(eq)
    return by(se, c)


@theorem(theory='martingale_limits')
def mlim_inter_in(F: Set[Set[a]], A: Set[a], B: Set[a]):
    s, ha, hb = given(sigma_algebra(F), A in F, B in F)
    show({w for w in a if w in A and w in B} in F)
    a2: {w for w in a if w in A} in F = L.event_member(ha)
    b2: {w for w in a if w in B} in F = L.event_member(hb)
    return L.event_and(s, a2, b2)


@theorem(theory='martingale_limits')
def mlim_indep_cyl_zero(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], A: Set[a], n: nat):
    x, ha = given(indep(M, P, Y), A in mlim_past(Y, n))
    show(all(implies(B in mlim_cylinders(lambda i: Y(n + i), 0), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg: sigma_algebra(M) = L.prob_space_sigma(hp)
    am: A in M = L.mlim_past_in(sg, ry, ha)
    for B in msets:
        if B in mlim_cylinders(lambda i: Y(n + i), 0):
            hb: B in mlim_cylinders(lambda i: Y(n + i), 0)
            B0, hB0 = choose(L.mlim_cylinders_member(hb, Y=lambda i: Y(n + i), n=0))
            iff_: all((w in B) == all(implies(i < 0, w in B0(i)) for i in nat) for w in a) = L.conjD2(hB0)
            for w in a:
                iw: (w in B) == all(implies(i < 0, w in B0(i)) for i in nat) = iff_
                for i in nat:
                    no: ~(i < 0) = arith
                    vac: implies(i < 0, w in B0(i)) = by(auto, no)
                all_in: w in B = by(auto, iw, vac)
                mab: (w in {w for w in a if w in A and w in B}) == (w in A and w in B) = L.member_collect
                eq: (w in {w for w in a if w in A and w in B}) == (w in A) = by(auto, mab, all_in)
            same: {w for w in a if w in A and w in B} == A = L.member_ext(eq)
            pb: P(B) == 1 = L.prob_all(hp, all_in)
            q1: P({w for w in a if w in A and w in B}) == P(A) = by(same)
            q2: P(A) * P(B) == P(A) * 1 == P(A) = by(pb, ring)
            res: P({w for w in a if w in A and w in B}) == P(A) * P(B) = by(q1, q2)
        r0: implies(B in mlim_cylinders(lambda i: Y(n + i), 0), P({w for w in a if w in A and w in B}) == P(A) * P(B)) = auto


@theorem(theory='martingale_limits')
def mlim_indep_cyl_step(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], A: Set[a], n: nat, k: nat):
    x, ha, ih = given(indep(M, P, Y), A in mlim_past(Y, n), all(implies(B in mlim_cylinders(lambda i: Y(n + i), k), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets))
    show(all(implies(B in mlim_cylinders(lambda i: Y(n + i), Suc(k)), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg: sigma_algebra(M) = L.prob_space_sigma(hp)
    am: A in M = L.mlim_past_in(sg, ry, ha)
    for B in msets:
        if B in mlim_cylinders(lambda i: Y(n + i), Suc(k)):
            hb: B in mlim_cylinders(lambda i: Y(n + i), Suc(k))
            B1, hB1 = choose(L.mlim_cylinders_member(hb, Y=lambda i: Y(n + i), n=Suc(k)))
            ev: all(implies(i < Suc(k), event_of(Y(n + i), B1(i))) for i in nat) = L.conjD1(hB1)
            iff_: all((w in B) == all(implies(i < Suc(k), w in B1(i)) for i in nat) for w in a) = L.conjD2(hB1)
            B2 = {w for w in a if all(implies(i < k, w in B1(i)) for i in nat)}
            E = B1(k)
            for i in nat:
                if i < k:
                    o: i < k
                    os: i < Suc(k) = arith
                    e1: event_of(Y(n + i), B1(i)) = by(ev, os)
                imk: implies(i < k, event_of(Y(n + i), B1(i))) = auto
            for w in a:
                m2: (w in B2) == all(implies(i < k, w in B1(i)) for i in nat) = L.member_collect
            b2c: B2 in mlim_cylinders(lambda i: Y(n + i), k) = L.mlim_cylinder(imk, m2, Y=lambda i: Y(n + i), A=B1, S=B2, n=k)
            ks: k < Suc(k) = arith
            he: event_of(Y(n + k), B1(k)) = by(ev, ks)
            for w in a:
                iw: (w in B) == all(implies(i < Suc(k), w in B1(i)) for i in nat) = iff_
                m3: (w in B2) == all(implies(i < k, w in B1(i)) for i in nat) = L.member_collect
                if w in B:
                    y: w in B
                    al: all(implies(i < Suc(k), w in B1(i)) for i in nat) = by(iw, y)
                    for i in nat:
                        if i < k:
                            o: i < k
                            os: i < Suc(k) = arith
                            z: w in B1(i) = by(al, os)
                        imz: implies(i < k, w in B1(i)) = auto
                    a1: w in B2 = by(auto, m3, imz)
                    a2: w in B1(k) = by(al, ks)
                    a12: w in B2 and w in B1(k) = L.conjI(a1, a2)
                f1: implies(w in B, w in B2 and w in B1(k)) = auto
                if w in B2 and w in B1(k):
                    y2: w in B2 and w in B1(k)
                    y3: w in B2 = L.conjD1(y2)
                    y4: w in B1(k) = L.conjD2(y2)
                    al3: all(implies(i < k, w in B1(i)) for i in nat) = by(m3, y3)
                    for i in nat:
                        if i < Suc(k):
                            l: i < Suc(k)
                            if i < k:
                                o: i < k
                                z1: w in B1(i) = by(al3, o)
                            else:
                                o2: ~(i < k)
                                e: i == k = linarith(l, o2)
                                z2: w in B1(i) = by(e, y4)
                            z: w in B1(i) = by(auto, z1, z2)
                        imz2: implies(i < Suc(k), w in B1(i)) = auto
                    r: w in B = by(auto, iw, imz2)
                f2: implies(w in B2 and w in B1(k), w in B) = auto
                split: (w in B) == (w in B2 and w in B1(k)) = by(auto, f1, f2)
            b2y: B2 in mlim_cylinders(Y, n + k) = L.mlim_shift_cylinder(b2c)
            b2p: B2 in mlim_past(Y, n + k) = L.mlim_past_member(b2y)
            ap0: implies(A in mlim_past(Y, n), A in mlim_past(Y, n + k)) = L.mlim_past_add(Y=Y, S=A, n=n, j=k)
            ap: A in mlim_past(Y, n + k) = by(ap0, ha)
            AB = {w for w in a if w in A and w in B2}
            sp: sigma_algebra(mlim_past(Y, n + k)) = L.mlim_past_sigma
            abp: AB in mlim_past(Y, n + k) = L.mlim_inter_in(sp, ap, b2p)
            i1 = L.mlim_past_indep(x, abp, he, M=M, P=P, Y=Y, n=n + k)
            p1: P({w for w in a if w in AB and w in B1(k)}) == P(AB) * P(B1(k)) = L.conjD2(i1)
            i2 = L.mlim_past_indep(x, b2p, he, M=M, P=P, Y=Y, n=n + k)
            p2: P({w for w in a if w in B2 and w in B1(k)}) == P(B2) * P(B1(k)) = L.conjD2(i2)
            p0: P({w for w in a if w in A and w in B2}) == P(A) * P(B2) = by(ih, b2c)
            for w in a:
                m4: (w in AB) == (w in A and w in B2) = L.member_collect
                m5: (w in {w for w in a if w in A and w in B}) == (w in A and w in B) = L.member_collect
                m6: (w in {w for w in a if w in AB and w in B1(k)}) == (w in AB and w in B1(k)) = L.member_collect
                m7: (w in {w for w in a if w in B2 and w in B1(k)}) == (w in B2 and w in B1(k)) = L.member_collect
                sw: (w in B) == (w in B2 and w in B1(k)) = split
                s1: (w in {w for w in a if w in A and w in B}) == (w in {w for w in a if w in AB and w in B1(k)}) = by(auto, m4, m5, m6, sw)
                s2: (w in B) == (w in {w for w in a if w in B2 and w in B1(k)}) = by(auto, m7, sw)
            q1: {w for w in a if w in A and w in B} == {w for w in a if w in AB and w in B1(k)} = L.member_ext(s1)
            q2: B == {w for w in a if w in B2 and w in B1(k)} = L.member_ext(s2)
            r1: P({w for w in a if w in A and w in B}) == P(AB) * P(B1(k)) = by(q1, p1)
            r2: P(B) == P(B2) * P(B1(k)) = by(q2, p2)
            r3: P(AB) == P(A) * P(B2) = by(p0)
            r4: P(A) * P(B) == P(A) * (P(B2) * P(B1(k))) = by(r2)
            r5: P(A) * (P(B2) * P(B1(k))) == (P(A) * P(B2)) * P(B1(k)) = by(ring)
            r6: P(AB) * P(B1(k)) == (P(A) * P(B2)) * P(B1(k)) = by(r3)
            res: P({w for w in a if w in A and w in B}) == P(A) * P(B) = linarith(r1, r4, r5, r6)
        r7: implies(B in mlim_cylinders(lambda i: Y(n + i), Suc(k)), P({w for w in a if w in A and w in B}) == P(A) * P(B)) = auto




@theorem(theory='martingale_limits')
def mlim_indep_cylinders(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], A: Set[a], n: nat, m: nat):
    "The past at time n is independent of every cylinder set of the variables from time n on."
    x, ha = given(indep(M, P, Y), A in mlim_past(Y, n))
    show(all(implies(B in mlim_cylinders(lambda i: Y(n + i), m), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets))
    match m:
        case 0:
            r0: all(implies(B in mlim_cylinders(lambda i: Y(n + i), 0), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets) = L.mlim_indep_cyl_zero(x, ha, M=M, P=P, Y=Y, A=A, n=n)
        case Suc(k):
            ih: all(implies(B in mlim_cylinders(lambda i: Y(n + i), k), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets) = mlim_indep_cylinders(M, P, Y, A, n, k)
            r1: all(implies(B in mlim_cylinders(lambda i: Y(n + i), Suc(k)), P({w for w in a if w in A and w in B}) == P(A) * P(B)) for B in msets) = L.mlim_indep_cyl_step(x, ha, ih, M=M, P=P, Y=Y, A=A, n=n, k=k)


@theorem(theory='martingale_limits')
def mlim_cylinder_union_inter(Y: Fn[nat, a, real], S: Set[a], T: Set[a]):
    "The cylinder sets of all lengths together are closed under intersection."
    hs, ht = given(any(S in mlim_cylinders(Y, m) for m in nat), any(T in mlim_cylinders(Y, m) for m in nat))
    show(any({w for w in a if w in S and w in T} in mlim_cylinders(Y, m) for m in nat))
    m1, h1 = choose(hs)
    m2, h2 = choose(ht)
    a1: implies(S in mlim_cylinders(Y, m1), S in mlim_cylinders(Y, m1 + m2)) = L.mlim_cylinders_add(Y=Y, S=S, n=m1, j=m2)
    b1: S in mlim_cylinders(Y, m1 + m2) = by(a1, h1)
    a2: implies(T in mlim_cylinders(Y, m2), T in mlim_cylinders(Y, m2 + m1)) = L.mlim_cylinders_add(Y=Y, S=T, n=m2, j=m1)
    b2: T in mlim_cylinders(Y, m2 + m1) = by(a2, h2)
    e: m2 + m1 == m1 + m2 = arith
    b3: T in mlim_cylinders(Y, m1 + m2) = by(e, b2)
    c: {w for w in a if w in S and w in T} in mlim_cylinders(Y, m1 + m2) = L.mlim_cylinders_inter(b1, b3)
    return by(c, witness=m1 + m2)


@theorem(theory='martingale_limits')
def mlim_inter_comm(A: Set[a], B: Set[a]):
    show({w for w in a if w in A and w in B} == {w for w in a if w in B and w in A})
    for w in a:
        m1: (w in {w for w in a if w in A and w in B}) == (w in A and w in B) = L.member_collect
        m2: (w in {w for w in a if w in B and w in A}) == (w in B and w in A) = L.member_collect
        e: (w in {w for w in a if w in A and w in B}) == (w in {w for w in a if w in B and w in A}) = by(auto, m1, m2)
    return L.member_ext(e)


@theorem(theory='martingale_limits')
def mlim_future_in(M: Set[Set[a]], Y: Fn[nat, a, real], A: Set[a], n: nat):
    s, ry, h = given(sigma_algebra(M), all(random_var(M, Y(i)) for i in nat), A in mlim_future(Y, n))
    show(A in M)
    for i in nat:
        r: random_var(M, Y(n + i)) = ry
    G1 = {B for B in msets if any(B in mlim_cylinders(lambda i: Y(n + i), k) for k in nat)}
    for B in msets:
        if B in G1:
            hb: B in G1
            kb: (B in G1) == any(B in mlim_cylinders(lambda i: Y(n + i), k) for k in nat) = L.member_collect
            ex: any(B in mlim_cylinders(lambda i: Y(n + i), k) for k in nat) = by(kb, hb)
            k, hk = choose(ex)
            res: B in M = L.mlim_cylinder_in(s, r, hk, Y=lambda i: Y(n + i), S=B, n=k)
        c: implies(B in G1, B in M) = auto
    d: mlim_future(Y, n) == generated({B for B in msets if any(B in mlim_cylinders(lambda i: Y(n + i), k) for k in nat)}) = L.mlim_future_def
    g: A in generated(G1) = by(d, h)
    return L.generated_least(s, c, g)


@theorem(theory='martingale_limits')
def mlim_tail_in(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], A: Set[a]):
    x, ht = given(indep(M, P, Y), A in mlim_tail(Y))
    show(A in M)
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg: sigma_algebra(M) = L.prob_space_sigma(hp)
    td: mlim_tail(Y) == {B for B in msets if all(B in mlim_future(Y, n) for n in nat)} = L.mlim_tail_def
    t1: A in {B for B in msets if all(B in mlim_future(Y, n) for n in nat)} = by(td, ht)
    tm: (A in {B for B in msets if all(B in mlim_future(Y, n) for n in nat)}) == all(A in mlim_future(Y, n) for n in nat) = L.member_collect
    fut: all(A in mlim_future(Y, n) for n in nat) = by(tm, t1)
    f0: A in mlim_future(Y, 0) = fut
    return L.mlim_future_in(sg, ry, f0)


@theorem(theory='martingale_limits')
def mlim_zero_one(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], A: Set[a]):
    "Redig, Theorem 8.2: Kolmogorov's zero-one law."
    x, ht = given(indep(M, P, Y), A in mlim_tail(Y))
    show(A in M and (P(A) == 0 or P(A) == 1))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    ry: all(random_var(M, Y(i)) for i in nat) = L.conjD2(px)
    sg: sigma_algebra(M) = L.prob_space_sigma(hp)
    td: mlim_tail(Y) == {B for B in msets if all(B in mlim_future(Y, n) for n in nat)} = L.mlim_tail_def
    t1: A in {B for B in msets if all(B in mlim_future(Y, n) for n in nat)} = by(td, ht)
    tm: (A in {B for B in msets if all(B in mlim_future(Y, n) for n in nat)}) == all(A in mlim_future(Y, n) for n in nat) = L.member_collect
    fut: all(A in mlim_future(Y, n) for n in nat) = by(tm, t1)
    K = {B for B in msets if any(B in mlim_cylinders(Y, m) for m in nat)}
    for B in msets:
        kb: (B in K) == any(B in mlim_cylinders(Y, m) for m in nat) = L.member_collect

    # K is closed under intersection and contains the whole space
    u0: Set[a].univ in mlim_cylinders(Y, 0) = L.mlim_cylinders_univ
    ux: any(Set[a].univ in mlim_cylinders(Y, m) for m in nat) = by(u0, witness=0)
    ku_: (Set[a].univ in K) == any(Set[a].univ in mlim_cylinders(Y, m) for m in nat) = L.member_collect
    g0: Set[a].univ in K = by(auto, ku_, ux)
    for S in msets:
        for T in msets:
            if S in K and T in K:
                st: S in K and T in K
                ks_: (S in K) == any(S in mlim_cylinders(Y, m) for m in nat) = L.member_collect
                kt_: (T in K) == any(T in mlim_cylinders(Y, m) for m in nat) = L.member_collect
                sk1: S in K = L.conjD1(st)
                tk1: T in K = L.conjD2(st)
                h1: any(S in mlim_cylinders(Y, m) for m in nat) = by(ks_, sk1)
                h2: any(T in mlim_cylinders(Y, m) for m in nat) = by(kt_, tk1)
                r: any({w for w in a if w in S and w in T} in mlim_cylinders(Y, m) for m in nat) = L.mlim_cylinder_union_inter(h1, h2)
                ki_: ({w for w in a if w in S and w in T} in K) == any({w for w in a if w in S and w in T} in mlim_cylinders(Y, m) for m in nat) = L.member_collect
                r2: {w for w in a if w in S and w in T} in K = by(auto, ki_, r)
            gi: implies(S in K and T in K, {w for w in a if w in S and w in T} in K) = auto

    # A is independent of every cylinder set
    for S in msets:
        if S in K:
            hs: S in K
            ks2: (S in K) == any(S in mlim_cylinders(Y, m) for m in nat) = L.member_collect
            ex: any(S in mlim_cylinders(Y, m) for m in nat) = by(ks2, hs)
            m, hm = choose(ex)
            sm: S in M = L.mlim_cylinder_in(sg, ry, hm)
            sp_: S in mlim_past(Y, m) = L.mlim_past_member(hm)

            G1 = {B for B in msets if any(B in mlim_cylinders(lambda i: Y(m + i), k) for k in nat)}
            for B in msets:
                g1b: (B in G1) == any(B in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.member_collect
            v0: Set[a].univ in mlim_cylinders(lambda i: Y(m + i), 0) = L.mlim_cylinders_univ
            vx: any(Set[a].univ in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = by(v0, witness=0)
            gu_: (Set[a].univ in G1) == any(Set[a].univ in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.member_collect
            h0: Set[a].univ in G1 = by(auto, gu_, vx)
            for U in msets:
                for V in msets:
                    if U in G1 and V in G1:
                        uv: U in G1 and V in G1
                        ku1: (U in G1) == any(U in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.member_collect
                        kv1: (V in G1) == any(V in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.member_collect
                        ug: U in G1 = L.conjD1(uv)
                        vg: V in G1 = L.conjD2(uv)
                        q1: any(U in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = by(ku1, ug)
                        q2: any(V in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = by(kv1, vg)
                        q3: any({w for w in a if w in U and w in V} in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.mlim_cylinder_union_inter(q1, q2, Y=lambda i: Y(m + i), S=U, T=V)
                        ki2: ({w for w in a if w in U and w in V} in G1) == any({w for w in a if w in U and w in V} in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.member_collect
                        q4: {w for w in a if w in U and w in V} in G1 = by(auto, ki2, q3)
                    g1i: implies(U in G1 and V in G1, {w for w in a if w in U and w in V} in G1) = auto
            for B in msets:
                if B in G1:
                    hb: B in G1
                    kb2: (B in G1) == any(B in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = L.member_collect
                    exb: any(B in mlim_cylinders(lambda i: Y(m + i), k) for k in nat) = by(kb2, hb)
                    k, hk = choose(exb)
                    all_: all(implies(C in mlim_cylinders(lambda i: Y(m + i), k), P({w for w in a if w in S and w in C}) == P(S) * P(C)) for C in msets) = L.mlim_indep_cylinders(x, sp_, M=M, P=P, Y=Y, A=S, n=m, m=k)
                    ind: P({w for w in a if w in S and w in B}) == P(S) * P(B) = by(all_, hk)
                    hk2: B in mlim_cylinders(Y, m + k) = L.mlim_shift_cylinder(hk)
                    bm: B in M = L.mlim_cylinder_in(sg, ry, hk2)
                    swap: {w for w in a if w in B and w in S} == {w for w in a if w in S and w in B} = L.mlim_inter_comm
                    pr: P(B) * P(S) == P(S) * P(B) = by(ring)
                    sw: P({w for w in a if w in B and w in S}) == P(B) * P(S) = by(swap, ind, pr)
                    both: B in M and P({w for w in a if w in B and w in S}) == P(B) * P(S) = L.conjI(bm, sw)
                gk_: implies(B in G1, B in M and P({w for w in a if w in B and w in S}) == P(B) * P(S)) = auto
            fm: A in mlim_future(Y, m) = fut
            fd: mlim_future(Y, m) == generated({B for B in msets if any(B in mlim_cylinders(lambda i: Y(m + i), k) for k in nat)}) = L.mlim_future_def
            ag: A in generated(G1) = by(fd, fm)
            for C in mclasses:
                if sigma_algebra(C) and all(implies(B in G1, B in C) for B in msets):
                    hc: sigma_algebra(C) and all(implies(B in G1, B in C) for B in msets)
                    r3: A in C = L.generated_least(L.conjD1(hc), L.conjD2(hc), ag)
                gen_: implies(sigma_algebra(C), implies(all(implies(B in G1, B in C) for B in msets), A in C)) = auto
            res = L.mlim_indep_class(hp, sm, h0, g1i, gk_, gen_, M=M, P=P, G=G1, E=S, A=A)
            am: A in M = L.conjD1(res)
            pe: P({w for w in a if w in A and w in S}) == P(A) * P(S) = L.conjD2(res)
            swap2: {w for w in a if w in S and w in A} == {w for w in a if w in A and w in S} = L.mlim_inter_comm
            pr2: P(S) * P(A) == P(A) * P(S) = by(ring)
            sw2: P({w for w in a if w in S and w in A}) == P(S) * P(A) = by(swap2, pe, pr2)
            both2: S in M and P({w for w in a if w in S and w in A}) == P(S) * P(A) = L.conjI(sm, sw2)
        gkK: implies(S in K, S in M and P({w for w in a if w in S and w in A}) == P(S) * P(A)) = auto

    # hence of the sigma algebra they generate, which holds A itself
    fm0: A in mlim_future(Y, 0) = fut
    fd0: mlim_future(Y, 0) == generated({B for B in msets if any(B in mlim_cylinders(lambda i: Y(0 + i), k) for k in nat)}) = L.mlim_future_def
    for i in nat:
        z: 0 + i == i = arith
        yz: Y(0 + i) == Y(i) = by(z)
    ye: (lambda i: Y(0 + i)) == Y = L.extension(yz)
    ag0: A in generated(K) = by(fd0, ye, fm0)
    am0: A in M = L.mlim_tail_in(x, ht, M=M, P=P, Y=Y, A=A)
    for C in mclasses:
        if sigma_algebra(C) and all(implies(B in K, B in C) for B in msets):
            hc0: sigma_algebra(C) and all(implies(B in K, B in C) for B in msets)
            r4: A in C = L.generated_least(L.conjD1(hc0), L.conjD2(hc0), ag0)
        genK: implies(sigma_algebra(C), implies(all(implies(B in K, B in C) for B in msets), A in C)) = auto
    fin = L.mlim_indep_class(hp, am0, g0, gi, gkK, genK, M=M, P=P, G=K, E=A, A=A)
    pp: P({w for w in a if w in A and w in A}) == P(A) * P(A) = L.conjD2(fin)
    for w in a:
        mm_: (w in {w for w in a if w in A and w in A}) == (w in A and w in A) = L.member_collect
        se_: (w in {w for w in a if w in A and w in A}) == (w in A) = by(auto, mm_)
    sa: {w for w in a if w in A and w in A} == A = L.member_ext(se_)
    sq: P(A) == P(A) * P(A) = by(sa, pp)
    q: P(A) * (1 - P(A)) == P(A) - P(A) * P(A) = by(ring)
    z: P(A) * (1 - P(A)) == 0 = linarith(q, sq)
    ent: P(A) == 0 or 1 - P(A) == 0 = by(L.real_entire, z)
    if P(A) == 0:
        c1: P(A) == 0
        r5: P(A) == 0 or P(A) == 1 = by(auto, c1)
    else:
        c2: ~(P(A) == 0)
        o: 1 - P(A) == 0 = by(auto, ent, c2)
        o2: P(A) == 1 = linarith(o)
        r6: P(A) == 0 or P(A) == 1 = by(auto, o2)
    r7: P(A) == 0 or P(A) == 1 = by(auto, r5, r6)
    return L.conjI(am0, r7)


@theorem(theory='martingale_limits')
def mlim_not_near_one(x: real):
    h = given(abs(x - 1) < real(1) / 2)
    show(~(x == 0))
    if x == 0:
        z: x == 0
        np: x - 1 <= 0 = linarith(z)
        av: abs(x - 1) == -(x - 1) = L.mlim_abs_of_nonpos(np)
        f: False = linarith(h, av, z)
    return auto


@theorem(theory='martingale_limits')
def mlim_compl_collect(c: real, Z: Fn[a, real]):
    show({w for w in a if ~(w in {w1 for w1 in a if Z(w1) == c})} == {w for w in a if ~(Z(w) == c)})
    for w in a:
        m1: (w in {w for w in a if ~(w in {w1 for w1 in a if Z(w1) == c})}) == ~(w in {w1 for w1 in a if Z(w1) == c}) = L.member_collect
        m2: (w in {w1 for w1 in a if Z(w1) == c}) == (Z(w) == c) = L.member_collect
        m3: (w in {w for w in a if ~(Z(w) == c)}) == ~(Z(w) == c) = L.member_collect
        e: (w in {w for w in a if ~(w in {w1 for w1 in a if Z(w1) == c})}) == (w in {w for w in a if ~(Z(w) == c)}) = by(auto, m1, m2, m3)
    return L.member_ext(e)


@theorem(theory='martingale_limits')
def mlim_null_union(M: Set[Set[a]], P: Fn[Set[a], real], B: Fn[nat, Set[a]], C: Set[a]):
    "A countable union of null events is null."
    hp, bm, mc, z = given(prob_space(M, P), all(B(k) in M for k in nat), all((w in C) == any(w in B(k) for k in nat) for w in a), all(P(B(k)) == 0 for k in nat))
    show(P(C) <= 0)
    for n in nat:
        z0: psum(lambda i: P(B(i)), n) == 0 = L.psum_zero(z, u=lambda i: P(B(i)))
        s0: psum(lambda i: P(B(i)), n) <= 0 = linarith(z0)
    return L.prob_union_bound(hp, bm, mc, s0)


@theorem(theory='martingale_limits')
def mlim_almost_constant(M: Set[Set[a]], P: Fn[Set[a], real], Z: Fn[a, real]):
    "A variable whose level sets all have probability 0 or 1 is almost surely constant."
    hp, rz, zo = given(prob_space(M, P), random_var(M, Z), all(P({w for w in a if Z(w) <= c}) == 0 or P({w for w in a if Z(w) <= c}) == 1 for c in real))
    show(any(P({w for w in a if Z(w) == c}) == 1 for c in real))
    sg: sigma_algebra(M) = L.prob_space_sigma(hp)

    def E(c: real):
        return {w for w in a if Z(w) <= c}

    for c in real:
        em: E(c) in M = L.rv_le(rz)
    for c in real:
        ewm: {w for w in a if w in E(c)} in M = L.event_member(em)
    for c in real:
        for d in real:
            if c <= d:
                cd: c <= d
                for w in a:
                    m1: (w in E(c)) == (Z(w) <= c) = L.member_collect
                    m2: (w in E(d)) == (Z(w) <= d) = L.member_collect
                    if w in E(c):
                        y: w in E(c)
                        y1: Z(w) <= c = by(m1, y)
                        y2: Z(w) <= d = linarith(y1, cd)
                        y3: w in E(d) = by(m2, y2)
                    sb: implies(w in E(c), w in E(d)) = auto
                e1: E(c) in M = em
                e2: E(d) in M = em
                mono: P(E(c)) <= P(E(d)) = L.prob_mono(hp, e1, e2, sb)
            pm: implies(c <= d, P(E(c)) <= P(E(d))) = auto

    Lv = {c for c in real if P({w for w in a if Z(w) <= c}) == 1}
    for c in real:
        ms: (c in Lv) == (P({w for w in a if Z(w) <= c}) == 1) = L.member_collect

    # some level has probability one
    for k in nat:
        ek: E(real(k)) in M = em
    for k in nat:
        for w in a:
            kk: real(k) <= real(Suc(k)) = by(L.real_of_nat_le, linarith)
            m1: (w in E(real(k))) == (Z(w) <= real(k)) = L.member_collect
            m2: (w in E(real(Suc(k)))) == (Z(w) <= real(Suc(k))) = L.member_collect
            if w in E(real(k)):
                y: w in E(real(k))
                y1: Z(w) <= real(k) = by(m1, y)
                y2: Z(w) <= real(Suc(k)) = linarith(y1, kk)
                y3: w in E(real(Suc(k))) = by(m2, y2)
            up: implies(w in E(real(k)), w in E(real(Suc(k)))) = auto
    for w in a:
        mu_: (w in Set[a].univ) == True = by(auto, L.member_univ)
        K1, hK1 = choose(L.real_arch_simple(x=Z(w)))
        m1: (w in E(real(K1))) == (Z(w) <= real(K1)) = L.member_collect
        in1: w in E(real(K1)) = by(m1, hK1)
        ex1: any(w in E(real(k)) for k in nat) = by(in1, witness=K1)
        both: (w in Set[a].univ) == any(w in E(real(k)) for k in nat) = by(auto, mu_, ex1)
    lim1: seq_lim(lambda k: P(E(real(k))), P(Set[a].univ)) = L.prob_increasing(hp, ek, up, both, A=lambda k: E(real(k)), C=Set[a].univ)
    for w in a:
        iu: w in Set[a].univ = L.member_univ
    one: P(Set[a].univ) == 1 = L.prob_all(hp, iu)
    lim1b: seq_lim(lambda k: P(E(real(k))), 1) = by(one, lim1)
    hf: 0 < real(1) / 2 = linarith
    N1, near = choose(L.seq_lim_near(lim1b, hf))
    nn: N1 <= N1 = linarith
    nr: abs(P(E(real(N1))) - 1) < real(1) / 2 = near
    zn: P(E(real(N1))) == 0 or P(E(real(N1))) == 1 = zo
    nz1: ~(P(E(real(N1))) == 0) = L.mlim_not_near_one(nr)
    p1: P(E(real(N1))) == 1 = by(auto, zn, nz1)
    ms1: (real(N1) in Lv) == (P(E(real(N1))) == 1) = L.member_collect
    mem1: real(N1) in Lv = by(L.member_collect, p1)
    ne: ~(Lv == Set[real]()) = by(auto, L.member_nonempty(mem1))

    # and some level does not
    for k in nat:
        ek2: E(-real(k)) in M = em
        ak: {w for w in a if ~(w in E(-real(k)))} in M = L.event_not(sg, L.event_member(ek2))
    def F(k: nat):
        return {w for w in a if ~(w in E(-real(k)))}
    for k in nat:
        fk: F(k) in M = ak
        for w in a:
            kk: real(k) <= real(Suc(k)) = by(L.real_of_nat_le, linarith)
            f1: (w in F(k)) == ~(w in E(-real(k))) = L.member_collect
            f2: (w in F(Suc(k))) == ~(w in E(-real(Suc(k)))) = L.member_collect
            e1: (w in E(-real(k))) == (Z(w) <= -real(k)) = L.member_collect
            e2: (w in E(-real(Suc(k)))) == (Z(w) <= -real(Suc(k))) = L.member_collect
            if w in F(k):
                y: w in F(k)
                y1: ~(Z(w) <= -real(k)) = by(auto, f1, e1, y)
                y2: ~(Z(w) <= -real(Suc(k))) = linarith(y1, kk)
                y3: w in F(Suc(k)) = by(auto, f2, e2, y2)
            up2: implies(w in F(k), w in F(Suc(k))) = auto
    for w in a:
        mu_: (w in Set[a].univ) == True = by(auto, L.member_univ)
        K2, hK2 = choose(L.real_arch_simple(x=1 - Z(w)))
        f1: (w in F(K2)) == ~(w in E(-real(K2))) = L.member_collect
        e1: (w in E(-real(K2))) == (Z(w) <= -real(K2)) = L.member_collect
        gt: ~(Z(w) <= -real(K2)) = linarith(hK2)
        in2: w in F(K2) = by(auto, f1, e1, gt)
        ex2: any(w in F(k) for k in nat) = by(in2, witness=K2)
        both2: (w in Set[a].univ) == any(w in F(k) for k in nat) = by(auto, mu_, ex2)
    lim2: seq_lim(lambda k: P(F(k)), P(Set[a].univ)) = L.prob_increasing(hp, fk, up2, both2, A=F, C=Set[a].univ)
    lim2b: seq_lim(lambda k: P(F(k)), 1) = by(one, lim2)
    N2, near2 = choose(L.seq_lim_near(lim2b, hf))
    nn2: N2 <= N2 = linarith
    nr2: abs(P(F(N2)) - 1) < real(1) / 2 = near2
    en2: E(-real(N2)) in M = em
    cf: P(F(N2)) == 1 - P(E(-real(N2))) = L.prob_compl(hp, en2)
    zn2: P(E(-real(N2))) == 0 or P(E(-real(N2))) == 1 = zo
    nzf: ~(P(F(N2)) == 0) = L.mlim_not_near_one(nr2)
    if P(E(-real(N2))) == 0:
        z0: P(E(-real(N2))) == 0
    else:
        nz0: ~(P(E(-real(N2))) == 0)
        c1_: P(E(-real(N2))) == 1 = by(auto, zn2, nz0)
        d2: P(F(N2)) == 0 = linarith(cf, c1_)
        fl: False = by(auto, d2, nzf)
        z0: P(E(-real(N2))) == 0 = by(auto, fl)
    for c in Lv:
        ms2: (c in Lv) == (P(E(c)) == 1) = L.member_collect
        cs: c in Lv
        pc: P(E(c)) == 1 = by(ms2, cs)
        if c <= -real(N2):
            le_: c <= -real(N2)
            mm: P(E(c)) <= P(E(-real(N2))) = by(pm, le_)
            fl: False = linarith(mm, pc, z0)
            lo: -real(N2) <= c = by(auto, fl)
        else:
            nle: ~(c <= -real(N2))
            lo: -real(N2) <= c = linarith(nle)
    bdd: any(all(b <= x for x in Lv) for b in real) = by(lo, witness=-real(N2))
    inf_: (all(inf(Lv) <= x for x in Lv)) and all(implies(all(b <= x for x in Lv), b <= inf(Lv)) for b in real) = L.inf_conj(L.conjI(ne, bdd))
    low_: all(inf(Lv) <= x for x in Lv) = L.conjD1(inf_)
    great: all(implies(all(b <= x for x in Lv), b <= inf(Lv)) for b in real) = L.conjD2(inf_)
    c0 = inf(Lv)

    def e_(k: nat):
        return real(1) / (real(k) + 1)

    # above the infimum
    for k in nat:
        ep: 0 < e_(k) = L.small_inverse_pos
        if P(E(c0 + e_(k))) != 1:
            ne1: P(E(c0 + e_(k))) != 1
            for x in Lv:
                xs: x in Lv
                ms3: (x in Lv) == (P(E(x)) == 1) = L.member_collect
                px: P(E(x)) == 1 = by(ms3, xs)
                if x <= c0 + e_(k):
                    le_: x <= c0 + e_(k)
                    mm: P(E(x)) <= P(E(c0 + e_(k))) = by(pm, le_)
                    em2: E(c0 + e_(k)) in M = em
                    u1: P(E(c0 + e_(k))) <= 1 = L.prob_le_1(hp, em2)
                    eq1: P(E(c0 + e_(k))) == 1 = linarith(mm, px, u1)
                    fl: False = by(auto, eq1, ne1)
                    gt2: c0 + e_(k) <= x = by(auto, fl)
                else:
                    nle: ~(x <= c0 + e_(k))
                    gt2: c0 + e_(k) <= x = linarith(nle)
            gg: c0 + e_(k) <= inf(Lv) = by(great, gt2)
            fl2: False = linarith(gg, ep)
            up1: P(E(c0 + e_(k))) == 1 = by(auto, fl2)
        else:
            up1: P(E(c0 + e_(k))) == 1 = auto
    for k in nat:
        ek3: E(c0 + e_(k)) in M = em
        g1: {w for w in a if ~(w in E(c0 + e_(k)))} in M = L.event_not(sg, L.event_member(ek3))
    def H(k: nat):
        return {w for w in a if ~(w in E(c0 + e_(k)))}
    for k in nat:
        hm: H(k) in M = g1
        ek4: E(c0 + e_(k)) in M = em
        hc: P(H(k)) == 1 - P(E(c0 + e_(k))) = L.prob_compl(hp, ek4)
        u11: P(E(c0 + e_(k))) == 1 = up1
        hz: P(H(k)) == 0 = linarith(hc, u11)
    above = {w for w in a if any(w in H(k) for k in nat)}
    for w in a:
        ma: (w in above) == any(w in H(k) for k in nat) = L.member_collect
    for k in nat:
        hmm: {w for w in a if w in H(k)} in M = L.event_member(hm)
    am_: above in M = L.event_ex(sg, hmm)
    pa: P(above) <= 0 = L.mlim_null_union(hp, hm, ma, hz, B=H, C=above)

    # below the infimum
    for k in nat:
        ep: 0 < e_(k) = L.small_inverse_pos
        zl: P(E(c0 - e_(k))) == 0 or P(E(c0 - e_(k))) == 1 = zo
        if P(E(c0 - e_(k))) == 1:
            o1: P(E(c0 - e_(k))) == 1
            ms4: (c0 - e_(k) in Lv) == (P(E(c0 - e_(k))) == 1) = L.member_collect
            ins: c0 - e_(k) in Lv = by(L.member_collect, o1)
            lw: inf(Lv) <= c0 - e_(k) = by(low_, ins)
            fl: False = linarith(lw, ep)
            dn: P(E(c0 - e_(k))) == 0 = by(auto, fl)
        else:
            no1: P(E(c0 - e_(k))) != 1
            dn: P(E(c0 - e_(k))) == 0 = by(auto, zl, no1)
    below = {w for w in a if any(w in E(c0 - e_(k)) for k in nat)}
    for w in a:
        mb: (w in below) == any(w in E(c0 - e_(k)) for k in nat) = L.member_collect
    for k in nat:
        bk: E(c0 - e_(k)) in M = em
        bkm: {w for w in a if w in E(c0 - e_(k))} in M = L.event_member(bk)
    bm_: below in M = L.event_ex(sg, bkm)
    pb: P(below) <= 0 = L.mlim_null_union(hp, bk, mb, dn, B=lambda k: E(c0 - e_(k)), C=below)

    eqm: {w for w in a if Z(w) == c0} in M = L.rv_eq_event(hp, rz, L.rv_const(sg, c=c0))
    none = {w for w in a if ~(Z(w) == c0)}
    nm: none in M = L.event_not(sg, eqm)
    either = {w for w in a if w in above or w in below}
    emm: either in M = L.event_or(sg, L.event_member(am_), L.event_member(bm_))
    for w in a:
        m0: (w in none) == ~(Z(w) == c0) = L.member_collect
        m9: (w in either) == (w in above or w in below) = L.member_collect
        ma: (w in above) == any(w in H(k) for k in nat) = L.member_collect
        mb: (w in below) == any(w in E(c0 - e_(k)) for k in nat) = L.member_collect
        if w in none:
            y: w in none
            ney: ~(Z(w) == c0) = by(m0, y)
            if c0 < Z(w):
                gt: c0 < Z(w)
                dp: 0 < Z(w) - c0 = linarith(gt)
                k, hk = choose(L.small_inverse(dp))
                kk0: k <= k = linarith
                sm: e_(k) < Z(w) - c0 = by(hk, kk0)
                hh: ~(Z(w) <= c0 + e_(k)) = linarith(sm)
                q1: (w in H(k)) == ~(w in E(c0 + e_(k))) = L.member_collect
                q2: (w in E(c0 + e_(k))) == (Z(w) <= c0 + e_(k)) = L.member_collect
                inh: w in H(k) = by(auto, q1, q2, hh)
                exa: any(w in H(j) for j in nat) = by(inh, witness=k)
                o1: w in above or w in below = by(auto, ma, exa)
            else:
                ng: ~(c0 < Z(w))
                dp2: 0 < c0 - Z(w) = linarith(ng, ney)
                k, hk = choose(L.small_inverse(dp2))
                kk0: k <= k = linarith
                sm2: e_(k) < c0 - Z(w) = by(hk, kk0)
                lv: Z(w) <= c0 - e_(k) = linarith(sm2)
                q3: (w in E(c0 - e_(k))) == (Z(w) <= c0 - e_(k)) = L.member_collect
                ine: w in E(c0 - e_(k)) = by(q3, lv)
                exb: any(w in E(c0 - e_(j)) for j in nat) = by(ine, witness=k)
                o2: w in above or w in below = by(auto, mb, exb)
            o: w in above or w in below = by(auto, o1, o2)
            r: w in either = by(m9, o)
        sbn: implies(w in none, w in either) = auto
    le1: P(none) <= P(either) = L.prob_mono(hp, nm, emm, sbn)
    for w in a:
        m9: (w in either) == (w in above or w in below) = L.member_collect
        sbe: implies(w in either, w in above or w in below) = by(auto, m9)
    le2: P(either) <= P(above) + P(below) = L.prob_union_le(hp, am_, bm_, emm, sbe)
    cq: P(none) == 1 - P({w for w in a if Z(w) == c0}) = by(auto, L.prob_compl(hp, eqm), L.mlim_compl_collect(c=c0, Z=Z))
    up3: P({w for w in a if Z(w) == c0}) <= 1 = L.prob_le_1(hp, eqm)
    res: P({w for w in a if Z(w) == c0}) == 1 = linarith(le1, le2, pa, pb, cq, up3)
    return by(res, witness=c0)


@theorem(theory='martingale_limits')
def mlim_tail_constant(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[nat, a, real], Z: Fn[a, real]):
    "A variable measurable for the tail of an independent sequence is almost surely constant."
    x, tz = given(indep(M, P, Y), random_var(mlim_tail(Y), Z))
    show(any(P({w for w in a if Z(w) == c}) == 1 for c in real))
    px = L.mlim_indep_parts(x)
    hp: prob_space(M, P) = L.conjD1(px)
    for c in real:
        tl: {w for w in a if Z(w) <= c} in mlim_tail(Y) = L.rv_le(tz)
        zo0: {w for w in a if Z(w) <= c} in M and (P({w for w in a if Z(w) <= c}) == 0 or P({w for w in a if Z(w) <= c}) == 1) = L.mlim_zero_one(x, tl, M=M, P=P, Y=Y, A={w for w in a if Z(w) <= c})
        em: {w for w in a if Z(w) <= c} in M = L.conjD1(zo0)
        zo: P({w for w in a if Z(w) <= c}) == 0 or P({w for w in a if Z(w) <= c}) == 1 = L.conjD2(zo0)
    rz: random_var(M, Z) = by(auto, L.random_var_def(M, Z), em)
    return L.mlim_almost_constant(hp, rz, zo)
