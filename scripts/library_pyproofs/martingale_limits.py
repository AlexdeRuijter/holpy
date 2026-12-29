# ruff: noqa
"""Proofs of ``martingale_limits``: Redig, Martingales in Discrete Time, sections 8 and 9.

Everything is for a probability ``P`` on ``M``."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
SET = TConst('set', TVar('a'))
register_domain('msets')(lambda _c, _e: Domain(SET))
register_domain('mfuns')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('mcoeffs')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('msetseqs')(lambda _c, _e: Domain(TFun(NatType, SET)))
register_domain('mclasses')(lambda _c, _e: Domain(TConst('set', SET)))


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
