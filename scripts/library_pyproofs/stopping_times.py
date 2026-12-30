# ruff: noqa
"""Proofs of ``stopping_times``: stopping times in discrete time, the events up to a stopping
time, the martingale transform, stopped martingales and Doob's optional sampling theorem.

The numbering follows Redig, *Martingales in Discrete Time*, sections 3 and 4."""

from __future__ import annotations

from typing import TypeVar
from holpy.kernel.type import TVar, TFun, RealType, NatType, TConst
from holpy.pyproof import *
from holpy.pyproof.library import *
from holpy.pyproof import Domain, register_domain

a = TypeVar('a')
stop_time = TConst('stop_time')
register_domain('stsets')(lambda _c, _e: Domain(TConst('set', TVar('a'))))
register_domain('stfams')(lambda _c, _e: Domain(TConst('set', TConst('set', TVar('a')))))
register_domain('stfuns')(lambda _c, _e: Domain(TFun(TVar('a'), RealType)))
register_domain('stprocs')(lambda _c, _e: Domain(TFun(NatType, TFun(TVar('a'), RealType))))
register_domain('stseqs')(lambda _c, _e: Domain(TFun(NatType, TConst('set', TVar('a')))))


# The values of a stopping time.

@theorem(theory='stopping_times')
def stop_le_at(m: nat, n: nat):
    show(stop_le(at(m), at(n)) == (m <= n))
    d: stop_le(at(m), at(n)) == all(implies(at(n) == at(k), any(j <= k and at(m) == at(j) for j in nat)) for k in nat) = L.stop_le_def
    if stop_le(at(m), at(n)):
        h: stop_le(at(m), at(n))
        u: all(implies(at(n) == at(k), any(j <= k and at(m) == at(j) for j in nat)) for k in nat) = by(d, h)
        e: at(n) == at(n) = L.eq_refl
        ex: any(j <= n and at(m) == at(j) for j in nat) = by(u, e)
        j, hj = choose(ex)
        q: m == j = L.stop_time_at_inject(L.conjD2(hj))
        one: m <= n = by(auto, q, L.conjD1(hj))
    if m <= n:
        h: m <= n
        for k in nat:
            if at(n) == at(k):
                e: at(n) == at(k)
                q: n == k = L.stop_time_at_inject(e)
                mk: m <= k = by(q, h)
                r: at(m) == at(m) = L.eq_refl
                ex: any(j <= k and at(m) == at(j) for j in nat) = by(L.conjI(mk, r), witness=m)
            al: implies(at(n) == at(k), any(j <= k and at(m) == at(j) for j in nat)) = auto
        two: stop_le(at(m), at(n)) = by(auto, d, al)
    return by(auto, one, two)

@theorem(theory='stopping_times')
def stop_by_mem(T: Fn[a, stop_time], n: nat, w: a):
    show((w in stopped_by(T, n)) == any(k <= n and T(w) == at(k) for k in nat))
    d: stopped_by(T, n) == {v for v in a if any(k <= n and T(v) == at(k) for k in nat)} = L.stopped_by_def
    m: (w in {v for v in a if any(k <= n and T(v) == at(k) for k in nat)}) == any(k <= n and T(w) == at(k) for k in nat) = L.member_collect
    return by(auto, d, m)

# The order of the values.

@theorem(theory='stopping_times')
def stop_le_by(s: stop_time, n: nat):
    show(stop_le(s, at(n)) == any(j <= n and s == at(j) for j in nat))
    d: stop_le(s, at(n)) == all(implies(at(n) == at(k), any(j <= k and s == at(j) for j in nat)) for k in nat) = L.stop_le_def
    if stop_le(s, at(n)):
        h: stop_le(s, at(n))
        u: all(implies(at(n) == at(k), any(j <= k and s == at(j) for j in nat)) for k in nat) = by(d, h)
        e: at(n) == at(n) = L.eq_refl
        one: any(j <= n and s == at(j) for j in nat) = by(u, e)
    if any(j <= n and s == at(j) for j in nat):
        ex: any(j <= n and s == at(j) for j in nat)
        j, hj = choose(ex)
        for k in nat:
            if at(n) == at(k):
                e: at(n) == at(k)
                q: n == k = L.stop_time_at_inject(e)
                jk: j <= k = by(auto, q, L.conjD1(hj))
                r: any(i <= k and s == at(i) for i in nat) = by(L.conjI(jk, L.conjD2(hj)), witness=j)
            al: implies(at(n) == at(k), any(i <= k and s == at(i) for i in nat)) = auto
        two: stop_le(s, at(n)) = by(auto, d, al)
    return L.iffI(one, two)

@theorem(theory='stopping_times')
def stop_le_never(s: stop_time):
    show(stop_le(s, never))
    d: stop_le(s, never) == all(implies(never == at(k), any(j <= k and s == at(j) for j in nat)) for k in nat) = L.stop_le_def
    for k in nat:
        if never == at(k):
            e: never == at(k)
            e2: at(k) == never = by(auto, e)
            bad: False = by(auto, e2, L.stop_time_at_never_neq(n=k))
        al: implies(never == at(k), any(j <= k and s == at(j) for j in nat)) = auto
    return by(auto, d, al)

@theorem(theory='stopping_times')
def stop_le_trans(s: stop_time, t: stop_time, n: nat):
    h, k = given(stop_le(s, t), stop_le(t, at(n)))
    show(stop_le(s, at(n)))
    u: any(j <= n and t == at(j) for j in nat) = by(L.stop_le_by(s=t, n=n), k)
    j, hj = choose(u)
    e: t == at(j) = L.conjD2(hj)
    h2: stop_le(s, at(j)) = by(e, h)
    v: any(i <= j and s == at(i) for i in nat) = by(L.stop_le_by(s=s, n=j), h2)
    i, hi = choose(v)
    l: i <= n = linarith(L.conjD1(hi), L.conjD1(hj))
    w: any(i <= n and s == at(i) for i in nat) = by(L.conjI(l, L.conjD2(hi)), witness=i)
    return by(L.stop_le_by(s=s, n=n), w)

@theorem(theory='stopping_times')
def stop_le_total(s: stop_time, t: stop_time):
    show(stop_le(s, t) or stop_le(t, s))
    match t:
        case stop_time.never:
            x: stop_le(s, never) = L.stop_le_never
            r: stop_le(s, never) or stop_le(never, s) = by(auto, x)
        case at(n):
            match s:
                case stop_time.never:
                    x: stop_le(at(n), never) = L.stop_le_never
                    r: stop_le(never, at(n)) or stop_le(at(n), never) = by(auto, x)
                case at(m):
                    if m <= n:
                        l: m <= n
                        x: stop_le(at(m), at(n)) = by(L.stop_le_at, l)
                        r: stop_le(at(m), at(n)) or stop_le(at(n), at(m)) = auto
                    else:
                        l: n <= m = linarith
                        y: stop_le(at(n), at(m)) = by(L.stop_le_at, l)
                        r: stop_le(at(m), at(n)) or stop_le(at(n), at(m)) = auto

# Events of the values.

@theorem(theory='stopping_times')
def stop_by_le(T: Fn[a, stop_time], n: nat, w: a):
    show((w in stopped_by(T, n)) == stop_le(T(w), at(n)))
    return by(auto, L.stop_by_mem(T=T, n=n, w=w), L.stop_le_by(s=T(w), n=n))

# Least natural numbers.

@theorem(theory='stopping_times')
def stop_least(Q: Fn[nat, bool], n: nat):
    show(implies(Q(n), any(Q(m) and all(implies(Q(k), m <= k) for k in nat) for m in nat)))
    decreasing(n)
    if Q(n):
        h: Q(n)
        if any((k < n) and Q(k) for k in nat):
            i, hi = choose(any((k < n) and Q(k) for k in nat))
            lt: i < n = L.conjD1(hi)
            ih = stop_least(Q, i)
            qi: Q(i) = L.conjD2(hi)
            r: any(Q(m) and all(implies(Q(j), m <= j) for j in nat) for m in nat) = by(ih, qi)
        else:
            no: ~any((k < n) and Q(k) for k in nat)
            for x in nat:
                if Q(x):
                    q: Q(x)
                    if x < n:
                        l: x < n
                        e: any((k < n) and Q(k) for k in nat) = by(L.conjI(l, q), witness=x)
                        bad: False = by(auto, e, no)
                    nl: ~(x < n) = auto
                    g: n <= x = linarith(nl)
                al: implies(Q(x), n <= x) = auto
            r: any(Q(m) and all(implies(Q(j), m <= j) for j in nat) for m in nat) = by(L.conjI(h, al), witness=n)
    return auto

@theorem(theory='stopping_times')
def stop_the_least(Q: Fn[nat, bool], n: nat):
    h = given(Q(n))
    show(Q(The(lambda m: Q(m) and all(implies(Q(k), m <= k) for k in nat)))
         and all(implies(Q(k), The(lambda m: Q(m) and all(implies(Q(j), m <= j) for j in nat)) <= k) for k in nat))

    def P(m: nat):
        return Q(m) and all(implies(Q(k), m <= k) for k in nat)

    lem = L.stop_least(Q=Q, n=n)
    ex: any(P(m) for m in nat) = by(lem, h)
    m, hm = choose(ex)
    mq: Q(m) = L.conjD1(hm)
    mb: all(implies(Q(k), m <= k) for k in nat) = L.conjD2(hm)
    for x in nat:
        if P(x):
            hx: P(x)
            xq: Q(x) = L.conjD1(hx)
            xb: all(implies(Q(k), x <= k) for k in nat) = L.conjD2(hx)
            l1: x <= m = by(xb, mq)
            l2: m <= x = by(mb, xq)
            e: x == m = linarith(l1, l2)
        u: implies(P(x), x == m) = auto
    t: The(lambda x: P(x)) == m = L.the_equality(hm, u)
    return by(t, hm)

@theorem(theory='stopping_times')
def stop_time_cases(t: stop_time):
    show(any(t == at(n) for n in nat) or (t == never))
    match t:
        case stop_time.never:
            e: never == never = L.eq_refl
            r: any(never == at(n) for n in nat) or (never == never) = by(auto, e)
        case at(k):
            e: at(k) == at(k) = L.eq_refl
            x: any(at(k) == at(n) for n in nat) = by(e, witness=k)
            r: any(at(k) == at(n) for n in nat) or (at(k) == never) = by(auto, x)

# Proposition 3.1: the events ``T <= n``.

@theorem(theory='stopping_times')
def stop_event(M: Set[Set[a]], Q: Fn[a, bool], A: Set[a]):
    h, e = given({w for w in a if Q(w)} in M, all((w in A) == Q(w) for w in a))
    show(A in M)
    for w in a:
        m: (w in {v for v in a if Q(v)}) == Q(w) = L.member_collect
        g: (w in A) == Q(w) = e
        r: (w in {v for v in a if Q(v)}) == (w in A) = by(auto, m, g)
    return L.event_eq(h, r)

@theorem(theory='stopping_times')
def stop_value_events(F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time]):
    "``T`` is a stopping time when every event ``T = n`` is known at time ``n``."
    show(is_stopping(F, T) == all({w for w in a if T(w) == at(n)} in F(n) for n in nat))
    return L.is_stopping_def

@theorem(theory='stopping_times')
def stop_by_events(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time], n: nat):
    fl, h = given(filtration(M, F), is_stopping(F, T))
    show(stopped_by(T, n) in F(n))
    st: all({w for w in a if T(w) == at(k)} in F(k) for k in nat) = by(L.stop_value_events(F=F, T=T), h)
    sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
    for k in nat:
        if k <= n:
            le: k <= n
            e0: {w for w in a if T(w) == at(k)} in F(k) = st
            e1: {w for w in a if T(w) == at(k)} in F(n) = L.filtration_later(fl, e0, le)
            c: {w for w in a if k <= n} in F(n) = L.event_const(sg, c=k <= n)
            r: {w for w in a if (k <= n) and (T(w) == at(k))} in F(n) = L.event_and(sg, c, e1)
        else:
            no: ~(k <= n)
            z: {w for w in a if False} in F(n) = L.event_const(sg, c=False)
            for w in a:
                f: False == ((k <= n) and (T(w) == at(k))) = by(auto, no)
            r: {w for w in a if (k <= n) and (T(w) == at(k))} in F(n) = L.event_same(z, f)
        q: {w for w in a if (k <= n) and (T(w) == at(k))} in F(n) = auto
    u: {w for w in a if any((k <= n) and (T(w) == at(k)) for k in nat)} in F(n) = L.event_ex(sg, q)
    for w in a:
        m: (w in stopped_by(T, n)) == any((k <= n) and (T(w) == at(k)) for k in nat) = L.stop_by_mem
    return L.stop_event(u, m)

@theorem(theory='stopping_times')
def stop_by_step(T: Fn[a, stop_time], m: nat, w: a):
    show(((w in stopped_by(T, Suc(m))) and ~(w in stopped_by(T, m))) == (T(w) == at(Suc(m))))
    d1: (w in stopped_by(T, Suc(m))) == any((k <= Suc(m)) and (T(w) == at(k)) for k in nat) = L.stop_by_mem
    d0: (w in stopped_by(T, m)) == any((k <= m) and (T(w) == at(k)) for k in nat) = L.stop_by_mem
    if (w in stopped_by(T, Suc(m))) and ~(w in stopped_by(T, m)):
        h: (w in stopped_by(T, Suc(m))) and ~(w in stopped_by(T, m))
        h1: w in stopped_by(T, Suc(m)) = L.conjD1(h)
        ex: any((k <= Suc(m)) and (T(w) == at(k)) for k in nat) = by(d1, h1)
        k, hk = choose(ex)
        kl: k <= Suc(m) = L.conjD1(hk)
        ke: T(w) == at(k) = L.conjD2(hk)
        if k <= m:
            l: k <= m
            e: any((j <= m) and (T(w) == at(j)) for j in nat) = by(L.conjI(l, ke), witness=k)
            i: w in stopped_by(T, m) = by(d0, e)
            n0: ~(w in stopped_by(T, m)) = L.conjD2(h)
            bad: False = by(auto, i, n0)
        nl: ~(k <= m) = auto
        km: k == Suc(m) = linarith(nl, kl)
        one: T(w) == at(Suc(m)) = by(km, ke)
    if T(w) == at(Suc(m)):
        h: T(w) == at(Suc(m))
        rl: Suc(m) <= Suc(m) = linarith
        e: any((k <= Suc(m)) and (T(w) == at(k)) for k in nat) = by(L.conjI(rl, h), witness=Suc(m))
        i: w in stopped_by(T, Suc(m)) = by(d1, e)
        if w in stopped_by(T, m):
            x: w in stopped_by(T, m)
            ex: any((k <= m) and (T(w) == at(k)) for k in nat) = by(d0, x)
            k, hk = choose(ex)
            kl: k <= m = L.conjD1(hk)
            ke: T(w) == at(k) = L.conjD2(hk)
            q: at(Suc(m)) == at(k) = by(auto, h, ke)
            q2: Suc(m) == k = L.stop_time_at_inject(q)
            bad: False = linarith(q2, kl)
        no: ~(w in stopped_by(T, m)) = auto
        two: (w in stopped_by(T, Suc(m))) and ~(w in stopped_by(T, m)) = L.conjI(i, no)
    return L.iffI(one, two)

@theorem(theory='stopping_times')
def stop_value_of_by(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time], n: nat):
    fl, h = given(filtration(M, F), all(stopped_by(T, k) in F(k) for k in nat))
    show({w for w in a if T(w) == at(n)} in F(n))
    match n:
        case 0:
            b: stopped_by(T, 0) in F(0) = h
            for w in a:
                m: (w in stopped_by(T, 0)) == any((k <= 0) and (T(w) == at(k)) for k in nat) = L.stop_by_mem
                if w in stopped_by(T, 0):
                    x: w in stopped_by(T, 0)
                    ex: any((k <= 0) and (T(w) == at(k)) for k in nat) = by(m, x)
                    k, hk = choose(ex)
                    kl: k <= 0 = L.conjD1(hk)
                    ke: T(w) == at(k) = L.conjD2(hk)
                    z: k == 0 = linarith(kl)
                    one: T(w) == at(0) = by(z, ke)
                if T(w) == at(0):
                    y: T(w) == at(0)
                    rl: 0 <= 0 = linarith
                    e: any((k <= 0) and (T(w) == at(k)) for k in nat) = by(L.conjI(rl, y), witness=0)
                    two: w in stopped_by(T, 0) = by(m, e)
                q: (w in stopped_by(T, 0)) == (T(w) == at(0)) = L.iffI(one, two)
                p: (w in {v for v in a if T(v) == at(0)}) == (T(w) == at(0)) = L.member_collect
                r: (w in stopped_by(T, 0)) == (w in {v for v in a if T(v) == at(0)}) = by(auto, p, q)
            return L.event_eq(b, r)
        case Suc(m):
            sg: sigma_algebra(F(Suc(m))) = L.filtration_sigma(fl)
            b1: stopped_by(T, Suc(m)) in F(Suc(m)) = h
            b0: stopped_by(T, m) in F(m) = h
            l: m <= Suc(m) = linarith
            b2: stopped_by(T, m) in F(Suc(m)) = L.filtration_later(fl, b0, l)
            d: diff(stopped_by(T, Suc(m)), stopped_by(T, m)) in F(Suc(m)) = L.measure_sigma_diff(sg, b1, b2)
            for w in a:
                c: (w in diff(stopped_by(T, Suc(m)), stopped_by(T, m))) == ((w in stopped_by(T, Suc(m))) and ~(w in stopped_by(T, m))) = L.member_diff
                s: ((w in stopped_by(T, Suc(m))) and ~(w in stopped_by(T, m))) == (T(w) == at(Suc(m))) = L.stop_by_step
                p: (w in {v for v in a if T(v) == at(Suc(m))}) == (T(w) == at(Suc(m))) = L.member_collect
                r: (w in diff(stopped_by(T, Suc(m)), stopped_by(T, m))) == (w in {v for v in a if T(v) == at(Suc(m))}) = by(auto, c, s, p)
            res: {v for v in a if T(v) == at(Suc(m))} in F(Suc(m)) = L.event_eq(d, r)
            n1: Suc(m) == m + 1 = linarith
            return by(n1, res)

@theorem(theory='stopping_times')
def stop_by_iff(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time]):
    "Proposition 3.1: ``T`` is a stopping time when every event ``T <= n`` is known at time ``n``."
    fl = given(filtration(M, F))
    show(is_stopping(F, T) == all(stopped_by(T, n) in F(n) for n in nat))
    if is_stopping(F, T):
        h: is_stopping(F, T)
        for n in nat:
            e: stopped_by(T, n) in F(n) = L.stop_by_events(fl, h)
        one: all(stopped_by(T, n) in F(n) for n in nat) = e
    if all(stopped_by(T, n) in F(n) for n in nat):
        g: all(stopped_by(T, n) in F(n) for n in nat)
        for n in nat:
            e: {w for w in a if T(w) == at(n)} in F(n) = L.stop_value_of_by(fl, g)
        two: is_stopping(F, T) = by(L.stop_value_events(F=F, T=T), e)
    return L.iffI(one, two)

@theorem(theory='stopping_times')
def stop_after_iff(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time]):
    "Proposition 3.1: the same with the events ``T > n``."
    fl = given(filtration(M, F))
    show(is_stopping(F, T) == all({w for w in a if ~(w in stopped_by(T, n))} in F(n) for n in nat))
    d: is_stopping(F, T) == all(stopped_by(T, n) in F(n) for n in nat) = L.stop_by_iff(fl)
    if is_stopping(F, T):
        h: is_stopping(F, T)
        for n in nat:
            sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
            b: all(stopped_by(T, k) in F(k) for k in nat) = by(d, h)
            bn: stopped_by(T, n) in F(n) = b
            e: {w for w in a if ~(w in stopped_by(T, n))} in F(n) = L.event_not(sg, L.event_member(bn))
        one: all({w for w in a if ~(w in stopped_by(T, n))} in F(n) for n in nat) = e
    if all({w for w in a if ~(w in stopped_by(T, n))} in F(n) for n in nat):
        g: all({w for w in a if ~(w in stopped_by(T, n))} in F(n) for n in nat)
        for n in nat:
            sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
            gn: {w for w in a if ~(w in stopped_by(T, n))} in F(n) = g
            u: {w for w in a if ~(~(w in stopped_by(T, n)))} in F(n) = L.event_not(sg, gn)
            for w in a:
                m: (w in stopped_by(T, n)) == (~(~(w in stopped_by(T, n)))) = auto
            e: stopped_by(T, n) in F(n) = L.stop_event(u, m)
        two: is_stopping(F, T) = by(d, e)
    return L.iffI(one, two)

# Finite stopping times ``at(S(w))``.

@theorem(theory='stopping_times')
def stop_finite_mem(S: Fn[a, nat], n: nat, w: a):
    show((w in stopped_by(lambda v: at(S(v)), n)) == (S(w) <= n))
    d: (w in stopped_by(lambda v: at(S(v)), n)) == stop_le(at(S(w)), at(n)) = L.stop_by_le
    e: stop_le(at(S(w)), at(n)) == (S(w) <= n) = L.stop_le_at
    return by(auto, d, e)

@theorem(theory='stopping_times')
def stop_finite_iff(F: Fn[nat, Set[Set[a]]], S: Fn[a, nat]):
    "A finite time is a stopping time when every event ``S = n`` is known at time ``n``."
    show(is_stopping(F, lambda v: at(S(v))) == all({w for w in a if S(w) == n} in F(n) for n in nat))
    d: is_stopping(F, lambda v: at(S(v))) == all({w for w in a if at(S(w)) == at(n)} in F(n) for n in nat) = L.stop_value_events
    for n in nat:
        for w in a:
            if at(S(w)) == at(n):
                h: at(S(w)) == at(n)
                x: S(w) == n = L.stop_time_at_inject(h)
            if S(w) == n:
                g: S(w) == n
                y: at(S(w)) == at(n) = by(auto, g)
            q: (at(S(w)) == at(n)) == (S(w) == n) = L.iffI(x, y)
            m1: (w in {v for v in a if at(S(v)) == at(n)}) == (at(S(w)) == at(n)) = L.member_collect
            m2: (w in {v for v in a if S(v) == n}) == (S(w) == n) = L.member_collect
            r: (w in {v for v in a if at(S(v)) == at(n)}) == (w in {v for v in a if S(v) == n}) = by(auto, q, m1, m2)
        e: {v for v in a if at(S(v)) == at(n)} == {v for v in a if S(v) == n} = L.member_ext(r)
    if all({w for w in a if at(S(w)) == at(n)} in F(n) for n in nat):
        h: all({w for w in a if at(S(w)) == at(n)} in F(n) for n in nat)
        for n in nat:
            one0: {w for w in a if at(S(w)) == at(n)} in F(n) = h
            one1: {w for w in a if S(w) == n} in F(n) = by(e, one0)
        one: all({w for w in a if S(w) == n} in F(n) for n in nat) = one1
    if all({w for w in a if S(w) == n} in F(n) for n in nat):
        g: all({w for w in a if S(w) == n} in F(n) for n in nat)
        for n in nat:
            two0: {w for w in a if S(w) == n} in F(n) = g
            two1: {w for w in a if at(S(w)) == at(n)} in F(n) = by(e, two0)
        two: all({w for w in a if at(S(w)) == at(n)} in F(n) for n in nat) = two1
    k: all({w for w in a if at(S(w)) == at(n)} in F(n) for n in nat) == all({w for w in a if S(w) == n} in F(n) for n in nat) = L.iffI(one, two)
    return by(auto, d, k)

@theorem(theory='stopping_times')
def stop_finite_by_iff(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, nat]):
    "A finite time is a stopping time when every event ``S <= n`` is known at time ``n``."
    fl = given(filtration(M, F))
    show(is_stopping(F, lambda v: at(S(v))) == all({w for w in a if S(w) <= n} in F(n) for n in nat))
    d: is_stopping(F, lambda v: at(S(v))) == all(stopped_by(lambda v: at(S(v)), n) in F(n) for n in nat) = L.stop_by_iff(fl)
    for n in nat:
        for w in a:
            m1: (w in stopped_by(lambda v: at(S(v)), n)) == (S(w) <= n) = L.stop_finite_mem
            m2: (w in {v for v in a if S(v) <= n}) == (S(w) <= n) = L.member_collect
            r: (w in stopped_by(lambda v: at(S(v)), n)) == (w in {v for v in a if S(v) <= n}) = by(auto, m1, m2)
        e: stopped_by(lambda v: at(S(v)), n) == {v for v in a if S(v) <= n} = L.member_ext(r)
    if all(stopped_by(lambda v: at(S(v)), n) in F(n) for n in nat):
        h: all(stopped_by(lambda v: at(S(v)), n) in F(n) for n in nat)
        for n in nat:
            one0: stopped_by(lambda v: at(S(v)), n) in F(n) = h
            one1: {w for w in a if S(w) <= n} in F(n) = by(e, one0)
        one: all({w for w in a if S(w) <= n} in F(n) for n in nat) = one1
    if all({w for w in a if S(w) <= n} in F(n) for n in nat):
        g: all({w for w in a if S(w) <= n} in F(n) for n in nat)
        for n in nat:
            two0: {w for w in a if S(w) <= n} in F(n) = g
            two1: stopped_by(lambda v: at(S(v)), n) in F(n) = by(e, two0)
        two: all(stopped_by(lambda v: at(S(v)), n) in F(n) for n in nat) = two1
    k: all(stopped_by(lambda v: at(S(v)), n) in F(n) for n in nat) == all({w for w in a if S(w) <= n} in F(n) for n in nat) = L.iffI(one, two)
    return by(auto, d, k)

# Proposition 3.2: constants, infima, suprema, the smaller, the larger and sums.

@theorem(theory='stopping_times')
def stop_const(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], t: stop_time):
    "A constant time, finite or not, is a stopping time."
    fl = given(filtration(M, F))
    show(is_stopping(F, lambda v: t))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        e: {w for w in a if t == at(n)} in F(n) = L.event_const(sg, c=t == at(n))
    return by(L.stop_value_events(F=F, T=Fn[a, stop_time](lambda v: t)), e)

@theorem(theory='stopping_times')
def stop_least_value(Q: Fn[nat, bool], x: stop_time):
    "The value at the least ``n`` with ``Q(n)``, and ``never`` when there is none."
    d = given(x == (at(The(lambda m: Q(m) and all(implies(Q(k), m <= k) for k in nat))) if any(Q(n) for n in nat) else never))
    show((any(Q(n) for n in nat) and any(Q(m) and all(implies(Q(k), m <= k) for k in nat) and x == at(m) for m in nat))
         or (~any(Q(n) for n in nat) and x == never))
    if any(Q(n) for n in nat):
        ex: any(Q(n) for n in nat)
        n, hn = choose(ex)
        e: x == at(The(lambda m: Q(m) and all(implies(Q(k), m <= k) for k in nat))) = by(L.if_P1(ex), d)
        least = L.stop_the_least(Q=Q, n=n)
        t: Q(The(lambda m: Q(m) and all(implies(Q(k), m <= k) for k in nat))) and all(implies(Q(k), The(lambda m: Q(m) and all(implies(Q(j), m <= j) for j in nat)) <= k) for k in nat) = by(least, hn)
        t1: Q(The(lambda m: Q(m) and all(implies(Q(k), m <= k) for k in nat))) = L.conjD1(t)
        t2: all(implies(Q(k), The(lambda m: Q(m) and all(implies(Q(j), m <= j) for j in nat)) <= k) for k in nat) = L.conjD2(t)
        c: any(Q(m) and all(implies(Q(k), m <= k) for k in nat) and x == at(m) for m in nat) = by(L.conjI(t1, L.conjI(t2, e)), witness=The(lambda m: Q(m) and all(implies(Q(k), m <= k) for k in nat)))
        r: (any(Q(n) for n in nat) and any(Q(m) and all(implies(Q(k), m <= k) for k in nat) and x == at(m) for m in nat)) or (~any(Q(n) for n in nat) and x == never) = by(auto, ex, c)
    else:
        nx: ~any(Q(n) for n in nat)
        e: x == never = by(L.if_not_P1(nx), d)
        r: (any(Q(n) for n in nat) and any(Q(m) and all(implies(Q(k), m <= k) for k in nat) and x == at(m) for m in nat)) or (~any(Q(n) for n in nat) and x == never) = by(auto, nx, e)

@theorem(theory='stopping_times')
def stop_inf_by(T: Fn[nat, a, stop_time], n: nat, w: a):
    "The infimum is at most ``n`` when one of the times is."
    show((w in stopped_by(stop_inf(T), n)) == any(w in stopped_by(T(k), n) for k in nat))

    def Q(m: nat):
        return any(T(k, w) == at(m) for k in nat)

    d: stop_inf(T, w) == (at(The(lambda m: Q(m) and all(implies(Q(j), m <= j) for j in nat))) if any(Q(m) for m in nat) else never) = by(L.stop_inf_def)
    v = L.stop_least_value(d, Q=Q, x=stop_inf(T, w))
    u: (w in stopped_by(stop_inf(T), n)) == stop_le(stop_inf(T, w), at(n)) = L.stop_by_le
    for k in nat:
        vk: (w in stopped_by(T(k), n)) == stop_le(T(k, w), at(n)) = L.stop_by_le
    if w in stopped_by(stop_inf(T), n):
        h: w in stopped_by(stop_inf(T), n)
        h2: stop_le(stop_inf(T, w), at(n)) = by(u, h)
        h3: any(j <= n and stop_inf(T, w) == at(j) for j in nat) = by(L.stop_le_by(s=stop_inf(T, w), n=n), h2)
        j, hj = choose(h3)
        jl: j <= n = L.conjD1(hj)
        je: stop_inf(T, w) == at(j) = L.conjD2(hj)
        if any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_inf(T, w) == at(m) for m in nat):
            c: any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_inf(T, w) == at(m) for m in nat)
            ex: any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_inf(T, w) == at(m) for m in nat) = L.conjD2(c)
            m, hm = choose(ex)
            qm: Q(m) = L.conjD1(hm)
            tm: stop_inf(T, w) == at(m) = L.conjD2(L.conjD2(hm))
            jm: at(m) == at(j) = by(auto, tm, je)
            mj: m == j = L.stop_time_at_inject(jm)
            k, hk = choose(qm)
            mn: m <= n = by(mj, jl)
            e3: any(i <= n and T(k, w) == at(i) for i in nat) = by(L.conjI(mn, hk), witness=m)
            le: stop_le(T(k, w), at(n)) = by(L.stop_le_by(s=T(k, w), n=n), e3)
            r: w in stopped_by(T(k), n) = by(vk, le)
            one: any(w in stopped_by(T(i), n) for i in nat) = by(r, witness=k)
        else:
            nx: ~(any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_inf(T, w) == at(m) for m in nat))
            z: ~any(Q(m) for m in nat) and stop_inf(T, w) == never = by(auto, v, nx)
            en: stop_inf(T, w) == never = L.conjD2(z)
            bad: False = by(auto, en, je, L.stop_time_at_never_neq(n=j))
            one: any(w in stopped_by(T(i), n) for i in nat) = auto
    if any(w in stopped_by(T(k), n) for k in nat):
        g: any(w in stopped_by(T(k), n) for k in nat)
        k, hk = choose(g)
        le: stop_le(T(k, w), at(n)) = by(vk, hk)
        h3: any(j <= n and T(k, w) == at(j) for j in nat) = by(L.stop_le_by(s=T(k, w), n=n), le)
        j, hj = choose(h3)
        jl: j <= n = L.conjD1(hj)
        je: T(k, w) == at(j) = L.conjD2(hj)
        qj: Q(j) = by(je, witness=k)
        ex: any(Q(m) for m in nat) = by(qj, witness=j)
        c: any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_inf(T, w) == at(m) for m in nat) = by(auto, v, ex)
        c2: any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_inf(T, w) == at(m) for m in nat) = L.conjD2(c)
        m, hm = choose(c2)
        mb: all(implies(Q(i), m <= i) for i in nat) = L.conjD1(L.conjD2(hm))
        mj: m <= j = by(mb, qj)
        mn: m <= n = linarith(mj, jl)
        tm: stop_inf(T, w) == at(m) = L.conjD2(L.conjD2(hm))
        e3: any(i <= n and stop_inf(T, w) == at(i) for i in nat) = by(L.conjI(mn, tm), witness=m)
        le2: stop_le(stop_inf(T, w), at(n)) = by(L.stop_le_by(s=stop_inf(T, w), n=n), e3)
        two: w in stopped_by(stop_inf(T), n) = by(u, le2)
    return L.iffI(one, two)

@theorem(theory='stopping_times')
def stop_sup_by(T: Fn[nat, a, stop_time], n: nat, w: a):
    "The supremum is at most ``n`` when all the times are."
    show((w in stopped_by(stop_sup(T), n)) == all(w in stopped_by(T(k), n) for k in nat))

    def Q(m: nat):
        return all(stop_le(T(k, w), at(m)) for k in nat)

    d: stop_sup(T, w) == (at(The(lambda m: Q(m) and all(implies(Q(j), m <= j) for j in nat))) if any(Q(m) for m in nat) else never) = by(L.stop_sup_def)
    v = L.stop_least_value(d, Q=Q, x=stop_sup(T, w))
    u: (w in stopped_by(stop_sup(T), n)) == stop_le(stop_sup(T, w), at(n)) = L.stop_by_le
    for k in nat:
        vk: (w in stopped_by(T(k), n)) == stop_le(T(k, w), at(n)) = L.stop_by_le
    if w in stopped_by(stop_sup(T), n):
        h: w in stopped_by(stop_sup(T), n)
        h2: stop_le(stop_sup(T, w), at(n)) = by(u, h)
        h3: any(j <= n and stop_sup(T, w) == at(j) for j in nat) = by(L.stop_le_by(s=stop_sup(T, w), n=n), h2)
        j, hj = choose(h3)
        jl: j <= n = L.conjD1(hj)
        je: stop_sup(T, w) == at(j) = L.conjD2(hj)
        if any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_sup(T, w) == at(m) for m in nat):
            c: any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_sup(T, w) == at(m) for m in nat)
            ex: any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_sup(T, w) == at(m) for m in nat) = L.conjD2(c)
            m, hm = choose(ex)
            qm: Q(m) = L.conjD1(hm)
            tm: stop_sup(T, w) == at(m) = L.conjD2(L.conjD2(hm))
            jm: at(m) == at(j) = by(auto, tm, je)
            mj: m == j = L.stop_time_at_inject(jm)
            mn: m <= n = by(mj, jl)
            for k in nat:
                le1: stop_le(T(k, w), at(m)) = qm
                am: stop_le(at(m), at(n)) = by(L.stop_le_at, mn)
                le: stop_le(T(k, w), at(n)) = L.stop_le_trans(le1, am)
                r: w in stopped_by(T(k), n) = by(vk, le)
            one: all(w in stopped_by(T(i), n) for i in nat) = r
        else:
            nx: ~(any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_sup(T, w) == at(m) for m in nat))
            z: ~any(Q(m) for m in nat) and stop_sup(T, w) == never = by(auto, v, nx)
            en: stop_sup(T, w) == never = L.conjD2(z)
            bad: False = by(auto, en, je, L.stop_time_at_never_neq(n=j))
            one: all(w in stopped_by(T(i), n) for i in nat) = auto
    if all(w in stopped_by(T(k), n) for k in nat):
        g: all(w in stopped_by(T(k), n) for k in nat)
        for k in nat:
            gk: w in stopped_by(T(k), n) = g
            le: stop_le(T(k, w), at(n)) = by(vk, gk)
        qn: Q(n) = le
        ex: any(Q(m) for m in nat) = by(qn, witness=n)
        c: any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_sup(T, w) == at(m) for m in nat) = by(auto, v, ex)
        c2: any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_sup(T, w) == at(m) for m in nat) = L.conjD2(c)
        m, hm = choose(c2)
        mb: all(implies(Q(i), m <= i) for i in nat) = L.conjD1(L.conjD2(hm))
        mn: m <= n = by(mb, qn)
        tm: stop_sup(T, w) == at(m) = L.conjD2(L.conjD2(hm))
        e3: any(i <= n and stop_sup(T, w) == at(i) for i in nat) = by(L.conjI(mn, tm), witness=m)
        le2: stop_le(stop_sup(T, w), at(n)) = by(L.stop_le_by(s=stop_sup(T, w), n=n), e3)
        two: w in stopped_by(stop_sup(T), n) = by(u, le2)
    return L.iffI(one, two)

@theorem(theory='stopping_times')
def stop_first_by(S: Fn[a, stop_time], T: Fn[a, stop_time], n: nat, w: a):
    "The smaller of two times is at most ``n`` when one of them is."
    show((w in stopped_by(stop_first(S, T), n)) == ((w in stopped_by(S, n)) or (w in stopped_by(T, n))))
    u: (w in stopped_by(stop_first(S, T), n)) == stop_le(stop_first(S, T, w), at(n)) = L.stop_by_le
    s: (w in stopped_by(S, n)) == stop_le(S(w), at(n)) = L.stop_by_le
    t: (w in stopped_by(T, n)) == stop_le(T(w), at(n)) = L.stop_by_le
    d: stop_first(S, T, w) == (S(w) if stop_le(S(w), T(w)) else T(w)) = by(L.stop_first_def)
    if stop_le(S(w), T(w)):
        c: stop_le(S(w), T(w))
        e: stop_first(S, T, w) == S(w) = by(L.if_P1(c), d)
        if stop_le(T(w), at(n)):
            y: stop_le(T(w), at(n))
            z: stop_le(S(w), at(n)) = L.stop_le_trans(c, y)
        k: stop_le(stop_first(S, T, w), at(n)) == (stop_le(S(w), at(n)) or stop_le(T(w), at(n))) = by(auto, e, z)
    else:
        c: ~stop_le(S(w), T(w))
        tot: stop_le(S(w), T(w)) or stop_le(T(w), S(w)) = L.stop_le_total
        ts: stop_le(T(w), S(w)) = by(auto, tot, c)
        e: stop_first(S, T, w) == T(w) = by(L.if_not_P1(c), d)
        if stop_le(S(w), at(n)):
            y: stop_le(S(w), at(n))
            z: stop_le(T(w), at(n)) = L.stop_le_trans(ts, y)
        k: stop_le(stop_first(S, T, w), at(n)) == (stop_le(S(w), at(n)) or stop_le(T(w), at(n))) = by(auto, e, z)
    return by(auto, u, s, t, k)

@theorem(theory='stopping_times')
def stop_last_by(S: Fn[a, stop_time], T: Fn[a, stop_time], n: nat, w: a):
    "The larger of two times is at most ``n`` when both are."
    show((w in stopped_by(stop_last(S, T), n)) == ((w in stopped_by(S, n)) and (w in stopped_by(T, n))))
    u: (w in stopped_by(stop_last(S, T), n)) == stop_le(stop_last(S, T, w), at(n)) = L.stop_by_le
    s: (w in stopped_by(S, n)) == stop_le(S(w), at(n)) = L.stop_by_le
    t: (w in stopped_by(T, n)) == stop_le(T(w), at(n)) = L.stop_by_le
    d: stop_last(S, T, w) == (T(w) if stop_le(S(w), T(w)) else S(w)) = by(L.stop_last_def)
    if stop_le(S(w), T(w)):
        c: stop_le(S(w), T(w))
        e: stop_last(S, T, w) == T(w) = by(L.if_P1(c), d)
        if stop_le(T(w), at(n)):
            y: stop_le(T(w), at(n))
            z: stop_le(S(w), at(n)) = L.stop_le_trans(c, y)
        k: stop_le(stop_last(S, T, w), at(n)) == (stop_le(S(w), at(n)) and stop_le(T(w), at(n))) = by(auto, e, z)
    else:
        c: ~stop_le(S(w), T(w))
        tot: stop_le(S(w), T(w)) or stop_le(T(w), S(w)) = L.stop_le_total
        ts: stop_le(T(w), S(w)) = by(auto, tot, c)
        e: stop_last(S, T, w) == S(w) = by(L.if_not_P1(c), d)
        if stop_le(S(w), at(n)):
            y: stop_le(S(w), at(n))
            z: stop_le(T(w), at(n)) = L.stop_le_trans(ts, y)
        k: stop_le(stop_last(S, T, w), at(n)) == (stop_le(S(w), at(n)) and stop_le(T(w), at(n))) = by(auto, e, z)
    return by(auto, u, s, t, k)

@theorem(theory='stopping_times')
def stop_hit_by(E: Fn[nat, Set[a]], n: nat, w: a):
    "The first time one of the events occurs is at most ``n`` when one of the first ones does."
    show((w in stopped_by(stop_hit(E), n)) == any((k <= n) and (w in E(k)) for k in nat))

    def Q(m: nat):
        return w in E(m)

    d: stop_hit(E, w) == (at(The(lambda m: Q(m) and all(implies(Q(j), m <= j) for j in nat))) if any(Q(m) for m in nat) else never) = by(L.stop_hit_def)
    v = L.stop_least_value(d, Q=Q, x=stop_hit(E, w))
    u: (w in stopped_by(stop_hit(E), n)) == stop_le(stop_hit(E, w), at(n)) = L.stop_by_le
    if w in stopped_by(stop_hit(E), n):
        h: w in stopped_by(stop_hit(E), n)
        h2: stop_le(stop_hit(E, w), at(n)) = by(u, h)
        h3: any(j <= n and stop_hit(E, w) == at(j) for j in nat) = by(L.stop_le_by(s=stop_hit(E, w), n=n), h2)
        j, hj = choose(h3)
        jl: j <= n = L.conjD1(hj)
        je: stop_hit(E, w) == at(j) = L.conjD2(hj)
        if any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_hit(E, w) == at(m) for m in nat):
            c: any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_hit(E, w) == at(m) for m in nat)
            ex: any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_hit(E, w) == at(m) for m in nat) = L.conjD2(c)
            m, hm = choose(ex)
            qm: Q(m) = L.conjD1(hm)
            tm: stop_hit(E, w) == at(m) = L.conjD2(L.conjD2(hm))
            jm: at(m) == at(j) = by(auto, tm, je)
            mj: m == j = L.stop_time_at_inject(jm)
            mn: m <= n = by(mj, jl)
            one: any((k <= n) and (w in E(k)) for k in nat) = by(L.conjI(mn, qm), witness=m)
        else:
            nx: ~(any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_hit(E, w) == at(m) for m in nat))
            z: ~any(Q(m) for m in nat) and stop_hit(E, w) == never = by(auto, v, nx)
            en: stop_hit(E, w) == never = L.conjD2(z)
            bad: False = by(auto, en, je, L.stop_time_at_never_neq(n=j))
            one: any((k <= n) and (w in E(k)) for k in nat) = auto
    if any((k <= n) and (w in E(k)) for k in nat):
        g: any((k <= n) and (w in E(k)) for k in nat)
        k, hk = choose(g)
        kl: k <= n = L.conjD1(hk)
        qk: Q(k) = L.conjD2(hk)
        ex: any(Q(m) for m in nat) = by(qk, witness=k)
        c: any(Q(m) for m in nat) and any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_hit(E, w) == at(m) for m in nat) = by(auto, v, ex)
        c2: any(Q(m) and all(implies(Q(i), m <= i) for i in nat) and stop_hit(E, w) == at(m) for m in nat) = L.conjD2(c)
        m, hm = choose(c2)
        mb: all(implies(Q(i), m <= i) for i in nat) = L.conjD1(L.conjD2(hm))
        mk: m <= k = by(mb, qk)
        mn: m <= n = linarith(mk, kl)
        tm: stop_hit(E, w) == at(m) = L.conjD2(L.conjD2(hm))
        e3: any(i <= n and stop_hit(E, w) == at(i) for i in nat) = by(L.conjI(mn, tm), witness=m)
        le2: stop_le(stop_hit(E, w), at(n)) = by(L.stop_le_by(s=stop_hit(E, w), n=n), e3)
        two: w in stopped_by(stop_hit(E), n) = by(u, le2)
    return L.iffI(one, two)

# Stopping times made from stopping times.

@theorem(theory='stopping_times')
def stop_inf_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[nat, a, stop_time]):
    fl, h = given(filtration(M, F), all(is_stopping(F, T(k)) for k in nat))
    show(is_stopping(F, stop_inf(T)))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for k in nat:
            hk: is_stopping(F, T(k)) = h
            e: stopped_by(T(k), n) in F(n) = L.stop_by_events(fl, hk)
            q: {w for w in a if w in stopped_by(T(k), n)} in F(n) = L.event_member(e)
        u: {w for w in a if any(w in stopped_by(T(k), n) for k in nat)} in F(n) = L.event_ex(sg, q)
        for w in a:
            m: (w in stopped_by(stop_inf(T), n)) == any(w in stopped_by(T(k), n) for k in nat) = L.stop_inf_by
        r: stopped_by(stop_inf(T), n) in F(n) = L.stop_event(u, m)
    return by(L.stop_by_iff(fl, T=stop_inf(T)), r)

@theorem(theory='stopping_times')
def stop_sup_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[nat, a, stop_time]):
    fl, h = given(filtration(M, F), all(is_stopping(F, T(k)) for k in nat))
    show(is_stopping(F, stop_sup(T)))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for k in nat:
            hk: is_stopping(F, T(k)) = h
            e: stopped_by(T(k), n) in F(n) = L.stop_by_events(fl, hk)
            q: {w for w in a if w in stopped_by(T(k), n)} in F(n) = L.event_member(e)
        u: {w for w in a if all(w in stopped_by(T(k), n) for k in nat)} in F(n) = L.event_all(sg, q)
        for w in a:
            m: (w in stopped_by(stop_sup(T), n)) == all(w in stopped_by(T(k), n) for k in nat) = L.stop_sup_by
        r: stopped_by(stop_sup(T), n) in F(n) = L.stop_event(u, m)
    return by(L.stop_by_iff(fl, T=stop_sup(T)), r)

@theorem(theory='stopping_times')
def stop_first_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, stop_time], T: Fn[a, stop_time]):
    fl, hs, ht = given(filtration(M, F), is_stopping(F, S), is_stopping(F, T))
    show(is_stopping(F, stop_first(S, T)))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        e1: stopped_by(S, n) in F(n) = L.stop_by_events(fl, hs)
        e2: stopped_by(T, n) in F(n) = L.stop_by_events(fl, ht)
        u: {w for w in a if (w in stopped_by(S, n)) or (w in stopped_by(T, n))} in F(n) = L.event_or(sg, L.event_member(e1), L.event_member(e2))
        for w in a:
            m: (w in stopped_by(stop_first(S, T), n)) == ((w in stopped_by(S, n)) or (w in stopped_by(T, n))) = L.stop_first_by
        r: stopped_by(stop_first(S, T), n) in F(n) = L.stop_event(u, m)
    return by(L.stop_by_iff(fl, T=stop_first(S, T)), r)

@theorem(theory='stopping_times')
def stop_last_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, stop_time], T: Fn[a, stop_time]):
    fl, hs, ht = given(filtration(M, F), is_stopping(F, S), is_stopping(F, T))
    show(is_stopping(F, stop_last(S, T)))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        e1: stopped_by(S, n) in F(n) = L.stop_by_events(fl, hs)
        e2: stopped_by(T, n) in F(n) = L.stop_by_events(fl, ht)
        u: {w for w in a if (w in stopped_by(S, n)) and (w in stopped_by(T, n))} in F(n) = L.event_and(sg, L.event_member(e1), L.event_member(e2))
        for w in a:
            m: (w in stopped_by(stop_last(S, T), n)) == ((w in stopped_by(S, n)) and (w in stopped_by(T, n))) = L.stop_last_by
        r: stopped_by(stop_last(S, T), n) in F(n) = L.stop_event(u, m)
    return by(L.stop_by_iff(fl, T=stop_last(S, T)), r)

@theorem(theory='stopping_times')
def stop_hit_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], E: Fn[nat, Set[a]]):
    "The first time one of an adapted sequence of events occurs is a stopping time."
    fl, h = given(filtration(M, F), all(E(n) in F(n) for n in nat))
    show(is_stopping(F, stop_hit(E)))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for k in nat:
            if k <= n:
                le: k <= n
                e0: E(k) in F(k) = h
                e1: E(k) in F(n) = L.filtration_later(fl, e0, le)
                c: {w for w in a if k <= n} in F(n) = L.event_const(sg, c=k <= n)
                r: {w for w in a if (k <= n) and (w in E(k))} in F(n) = L.event_and(sg, c, L.event_member(e1))
            else:
                no: ~(k <= n)
                z: {w for w in a if False} in F(n) = L.event_const(sg, c=False)
                for w in a:
                    f: False == ((k <= n) and (w in E(k))) = by(auto, no)
                r: {w for w in a if (k <= n) and (w in E(k))} in F(n) = L.event_same(z, f)
            q: {w for w in a if (k <= n) and (w in E(k))} in F(n) = auto
        u: {w for w in a if any((k <= n) and (w in E(k)) for k in nat)} in F(n) = L.event_ex(sg, q)
        for w in a:
            m: (w in stopped_by(stop_hit(E), n)) == any((k <= n) and (w in E(k)) for k in nat) = L.stop_hit_by
        res: stopped_by(stop_hit(E), n) in F(n) = L.stop_event(u, m)
    return by(L.stop_by_iff(fl, T=stop_hit(E)), res)

@theorem(theory='stopping_times')
def stop_level_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], c: real):
    "The first time an adapted process is at most ``c`` is a stopping time."
    fl, h = given(filtration(M, F), all(random_var(F(n), X(n)) for n in nat))
    show(is_stopping(F, stop_hit(lambda n: {w for w in a if X(n, w) <= c})))
    for n in nat:
        hn: random_var(F(n), X(n)) = h
        e: {w for w in a if X(n, w) <= c} in F(n) = L.rv_le(hn, c=c)
    return L.stop_hit_stopping(fl, e)

# Sums.

@theorem(theory='stopping_times')
def stop_plus_split(s: stop_time, t: stop_time, n: nat):
    h = given(stop_plus(s, t) == at(n))
    show(any((k <= n) and (s == at(k)) and (t == at(n - k)) for k in nat))
    match s:
        case stop_time.never:
            d: stop_plus(never, t) == never = L.stop_plus_def_2
            bad: False = by(auto, d, h, L.stop_time_at_never_neq(n=n))
            one: any((k <= n) and (never == at(k)) and (t == at(n - k)) for k in nat) = auto
        case at(m):
            d: stop_plus(at(m), t) == stop_shift(m, t) = L.stop_plus_def_1
            sh: stop_shift(m, t) == at(n) = by(auto, d, h)
            match t:
                case stop_time.never:
                    d2: stop_shift(m, never) == never = L.stop_shift_def_2
                    bad: False = by(auto, d2, sh, L.stop_time_at_never_neq(n=n))
                    one: any((k <= n) and (at(m) == at(k)) and (never == at(n - k)) for k in nat) = auto
                case at(j):
                    d3: stop_shift(m, at(j)) == at(m + j) = L.stop_shift_def_1
                    q: at(m + j) == at(n) = by(auto, d3, sh)
                    e: m + j == n = L.stop_time_at_inject(q)
                    ml: m <= n = linarith(e)
                    jn: j == n - m = linarith(e)
                    r1: at(m) == at(m) = L.eq_refl
                    r2: at(j) == at(n - m) = by(auto, jn)
                    one: any((k <= n) and (at(m) == at(k)) and (at(j) == at(n - k)) for k in nat) = by(L.conjI(ml, L.conjI(r1, r2)), witness=m)

@theorem(theory='stopping_times')
def stop_plus_at(s: stop_time, t: stop_time, n: nat):
    show((stop_plus(s, t) == at(n)) == any((k <= n) and (s == at(k)) and (t == at(n - k)) for k in nat))
    if stop_plus(s, t) == at(n):
        h: stop_plus(s, t) == at(n)
        one: any((k <= n) and (s == at(k)) and (t == at(n - k)) for k in nat) = L.stop_plus_split(h)
    if any((k <= n) and (s == at(k)) and (t == at(n - k)) for k in nat):
        g: any((k <= n) and (s == at(k)) and (t == at(n - k)) for k in nat)
        k, hk = choose(g)
        kl: k <= n = L.conjD1(hk)
        rest: (s == at(k)) and (t == at(n - k)) = L.conjD2(hk)
        ks: s == at(k) = L.conjD1(rest)
        kt: t == at(n - k) = L.conjD2(rest)
        d4: stop_plus(at(k), at(n - k)) == stop_shift(k, at(n - k)) = L.stop_plus_def_1
        d5: stop_shift(k, at(n - k)) == at(k + (n - k)) = L.stop_shift_def_1
        a1: k + (n - k) == n = linarith(kl)
        two: stop_plus(s, t) == at(n) = by(auto, ks, kt, d4, d5, a1)
    return L.iffI(one, two)

@theorem(theory='stopping_times')
def stop_plus_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, stop_time], T: Fn[a, stop_time]):
    fl, hs, ht = given(filtration(M, F), is_stopping(F, S), is_stopping(F, T))
    show(is_stopping(F, lambda w: stop_plus(S(w), T(w))))
    vs: all({w for w in a if S(w) == at(n)} in F(n) for n in nat) = by(L.stop_value_events(F=F, T=S), hs)
    vt: all({w for w in a if T(w) == at(n)} in F(n) for n in nat) = by(L.stop_value_events(F=F, T=T), ht)
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for k in nat:
            if k <= n:
                le: k <= n
                e0: {w for w in a if S(w) == at(k)} in F(k) = vs
                e1: {w for w in a if S(w) == at(k)} in F(n) = L.filtration_later(fl, e0, le)
                ne: n - k <= n = linarith(le)
                f0: {w for w in a if T(w) == at(n - k)} in F(n - k) = vt
                f1: {w for w in a if T(w) == at(n - k)} in F(n) = L.filtration_later(fl, f0, ne)
                both: {w for w in a if (S(w) == at(k)) and (T(w) == at(n - k))} in F(n) = L.event_and(sg, e1, f1)
                c: {w for w in a if k <= n} in F(n) = L.event_const(sg, c=k <= n)
                r: {w for w in a if (k <= n) and ((S(w) == at(k)) and (T(w) == at(n - k)))} in F(n) = L.event_and(sg, c, both)
            else:
                no: ~(k <= n)
                z: {w for w in a if False} in F(n) = L.event_const(sg, c=False)
                for w in a:
                    f: False == ((k <= n) and ((S(w) == at(k)) and (T(w) == at(n - k)))) = by(auto, no)
                r: {w for w in a if (k <= n) and ((S(w) == at(k)) and (T(w) == at(n - k)))} in F(n) = L.event_same(z, f)
            q: {w for w in a if (k <= n) and ((S(w) == at(k)) and (T(w) == at(n - k)))} in F(n) = auto
        u: {w for w in a if any((k <= n) and ((S(w) == at(k)) and (T(w) == at(n - k))) for k in nat)} in F(n) = L.event_ex(sg, q)
        for w in a:
            m: (stop_plus(S(w), T(w)) == at(n)) == any((k <= n) and (S(w) == at(k)) and (T(w) == at(n - k)) for k in nat) = L.stop_plus_at
            g: any((k <= n) and ((S(w) == at(k)) and (T(w) == at(n - k))) for k in nat) == (stop_plus(S(w), T(w)) == at(n)) = by(auto, m)
        res: {w for w in a if stop_plus(S(w), T(w)) == at(n)} in F(n) = L.event_same(u, g)
    return by(L.stop_value_events(F=F, T=lambda w: stop_plus(S(w), T(w))), res)

@theorem(theory='stopping_times')
def stop_sum_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[nat, a, stop_time], n: nat):
    fl, h = given(filtration(M, F), all(is_stopping(F, T(k)) for k in nat))
    show(is_stopping(F, stop_sum(T, n)))
    match n:
        case 0:
            z: is_stopping(F, lambda v: at(0)) = L.stop_const(fl, t=at(0))
            for w in a:
                d: stop_sum(T, 0, w) == at(0) = L.stop_sum_def_1
                e: at(0) == stop_sum(T, 0, w) = by(auto, d)
            g: (lambda v: at(0)) == stop_sum(T, 0) = L.extension(e)
            return by(g, z)
        case Suc(m):
            ih: is_stopping(F, stop_sum(T, m)) = stop_sum_stopping(M, F, T, m)
            hm: is_stopping(F, T(m)) = h
            z: is_stopping(F, lambda w: stop_plus(stop_sum(T, m, w), T(m, w))) = L.stop_plus_stopping(fl, ih, hm)
            for w in a:
                d: stop_sum(T, Suc(m), w) == stop_plus(stop_sum(T, m, w), T(m, w)) = L.stop_sum_def_2
                e: stop_plus(stop_sum(T, m, w), T(m, w)) == stop_sum(T, Suc(m), w) = by(auto, d)
            g: (lambda w: stop_plus(stop_sum(T, m, w), T(m, w))) == stop_sum(T, Suc(m)) = L.extension(e)
            res: is_stopping(F, stop_sum(T, Suc(m))) = by(g, z)
            n1: Suc(m) == m + 1 = linarith
            return by(n1, res)

@theorem(theory='stopping_times')
def stop_series_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[nat, a, stop_time]):
    "The sum of a sequence of stopping times is a stopping time."
    fl, h = given(filtration(M, F), all(is_stopping(F, T(k)) for k in nat))
    show(is_stopping(F, stop_series(T)))
    for n in nat:
        e: is_stopping(F, stop_sum(T, n)) = L.stop_sum_stopping(fl, h)
    z: is_stopping(F, stop_sup(stop_sum(T))) = L.stop_sup_stopping(fl, e)
    d: stop_series(T) == stop_sup(stop_sum(T)) = L.stop_series_def
    return by(auto, z, d)

# Definition 3.2 and Theorem 3.1: the events up to a stopping time.

@theorem(theory='stopping_times')
def stop_F_inf_iff(F: Fn[nat, Set[Set[a]]], A: Set[a]):
    show((A in F_inf(F)) == all(implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), A in G)) for G in stfams))
    d: F_inf(F) == {E for E in stsets if all(implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), E in G)) for G in stfams)} = L.F_inf_def
    m: (A in {E for E in stsets if all(implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), E in G)) for G in stfams)}) == all(implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), A in G)) for G in stfams) = L.member_collect
    return by(auto, d, m)

@theorem(theory='stopping_times')
def stop_F_inf_member(F: Fn[nat, Set[Set[a]]], A: Set[a], k: nat):
    "``F_inf`` contains every ``F(k)``."
    h = given(A in F(k))
    show(A in F_inf(F))
    for G in stfams:
        if sigma_algebra(G):
            if all(implies(B in F(n), B in G) for n in nat for B in stsets):
                c: all(implies(B in F(n), B in G) for n in nat for B in stsets)
                e: A in G = c
            two: implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), A in G) = auto
        al: implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), A in G)) = auto
    return by(L.stop_F_inf_iff(F=F, A=A), al)

@theorem(theory='stopping_times')
def stop_F_inf_least(F: Fn[nat, Set[Set[a]]], G: Set[Set[a]], A: Set[a]):
    "``F_inf`` is the smallest sigma-algebra that contains every ``F(n)``."
    sg, sub, h = given(sigma_algebra(G), all(implies(B in F(n), B in G) for n in nat for B in stsets), A in F_inf(F))
    show(A in G)
    u: all(implies(sigma_algebra(H), implies(all(implies(B in F(n), B in H) for n in nat for B in stsets), A in H)) for H in stfams) = by(L.stop_F_inf_iff(F=F, A=A), h)
    return by(u, sg, sub)

@theorem(theory='stopping_times')
def stop_F_inf_sigma(F: Fn[nat, Set[Set[a]]]):
    show(sigma_algebra(F_inf(F)))
    for G in stfams:
        if sigma_algebra(G):
            sg: sigma_algebra(G)
            p = L.conjD1(L.sigma_algebra_def(sg))
            if all(implies(B in F(n), B in G) for n in nat for B in stsets):
                e: Set[a].univ in G = p
            two: implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), Set[a].univ in G) = auto
        al: implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), Set[a].univ in G)) = auto
    u: Set[a].univ in F_inf(F) = by(L.stop_F_inf_iff(F=F, A=Set[a].univ), al)
    for A in stsets:
        if A in F_inf(F):
            h: A in F_inf(F)
            for G in stfams:
                if sigma_algebra(G):
                    sg: sigma_algebra(G)
                    if all(implies(B in F(n), B in G) for n in nat for B in stsets):
                        c: all(implies(B in F(n), B in G) for n in nat for B in stsets)
                        a1: A in G = L.stop_F_inf_least(sg, c, h)
                        p = L.conjD1(L.conjD2(L.sigma_algebra_def(sg)))
                        e: diff(Set[a].univ, A) in G = by(p, a1)
                    two: implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), diff(Set[a].univ, A) in G) = auto
                al: implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), diff(Set[a].univ, A) in G)) = auto
            r: diff(Set[a].univ, A) in F_inf(F) = by(L.stop_F_inf_iff(F=F, A=diff(Set[a].univ, A)), al)
        cl: implies(A in F_inf(F), diff(Set[a].univ, A) in F_inf(F)) = auto
    for A in stseqs:
        if all(A(k) in F_inf(F) for k in nat):
            h: all(A(k) in F_inf(F) for k in nat)
            for G in stfams:
                if sigma_algebra(G):
                    sg: sigma_algebra(G)
                    if all(implies(B in F(n), B in G) for n in nat for B in stsets):
                        c: all(implies(B in F(n), B in G) for n in nat for B in stsets)
                        for k in nat:
                            hk: A(k) in F_inf(F) = h
                            ak: A(k) in G = L.stop_F_inf_least(sg, c, hk)
                        p = L.conjD2(L.conjD2(L.sigma_algebra_def(sg)))
                        e: {w for w in a if any(w in A(k) for k in nat)} in G = by(p, ak)
                    two: implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), {w for w in a if any(w in A(k) for k in nat)} in G) = auto
                al: implies(sigma_algebra(G), implies(all(implies(B in F(n), B in G) for n in nat for B in stsets), {w for w in a if any(w in A(k) for k in nat)} in G)) = auto
            r: {w for w in a if any(w in A(k) for k in nat)} in F_inf(F) = by(L.stop_F_inf_iff(F=F, A={w for w in a if any(w in A(k) for k in nat)}), al)
        cu: implies(all(A(k) in F_inf(F) for k in nat), {w for w in a if any(w in A(k) for k in nat)} in F_inf(F)) = auto
    return by(L.sigma_algebra_def, u, cl, cu)

@theorem(theory='stopping_times')
def stop_F_inf_events(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], A: Set[a]):
    "``F_inf`` consists of events."
    fl, h = given(filtration(M, F), A in F_inf(F))
    show(A in M)
    sg: sigma_algebra(M) = L.conjD1(L.filtration_def(fl))
    for n in nat:
        for B in stsets:
            if B in F(n):
                b: B in F(n)
                e: B in M = L.filtration_sub(fl, b)
            al: implies(B in F(n), B in M) = auto
    return L.stop_F_inf_least(sg, al, h)

@theorem(theory='stopping_times')
def stop_events_iff(F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time], A: Set[a]):
    show((A in stopped_events(F, T)) == ((A in F_inf(F)) and all(A & {w for w in a if T(w) == at(n)} in F(n) for n in nat)))
    d: stopped_events(F, T) == {E for E in stsets if (E in F_inf(F)) and all(E & {w for w in a if T(w) == at(n)} in F(n) for n in nat)} = L.stopped_events_def
    m: (A in {E for E in stsets if (E in F_inf(F)) and all(E & {w for w in a if T(w) == at(n)} in F(n) for n in nat)}) == ((A in F_inf(F)) and all(A & {w for w in a if T(w) == at(n)} in F(n) for n in nat)) = L.member_collect
    return by(auto, d, m)

@theorem(theory='stopping_times')
def stop_events_sigma(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time]):
    "Theorem 3.1: the events up to a stopping time form a sigma-algebra."
    fl, st = given(filtration(M, F), is_stopping(F, T))
    show(sigma_algebra(stopped_events(F, T)))
    vs: all({w for w in a if T(w) == at(n)} in F(n) for n in nat) = by(L.stop_value_events(F=F, T=T), st)
    fs: sigma_algebra(F_inf(F)) = L.stop_F_inf_sigma
    fu: Set[a].univ in F_inf(F) = L.conjD1(L.sigma_algebra_def(fs))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        e: {w for w in a if T(w) == at(n)} in F(n) = vs
        for w in a:
            c1: (w in Set[a].univ & {v for v in a if T(v) == at(n)}) == ((w in Set[a].univ) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
            c2: w in Set[a].univ = L.member_univ
            r: (w in {v for v in a if T(v) == at(n)}) == (w in Set[a].univ & {v for v in a if T(v) == at(n)}) = by(auto, c1, c2)
        u1: Set[a].univ & {v for v in a if T(v) == at(n)} in F(n) = L.event_eq(e, r)
    uni: (Set[a].univ in F_inf(F)) and all(Set[a].univ & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = L.conjI(fu, u1)
    u: Set[a].univ in stopped_events(F, T) = by(L.stop_events_iff(F=F, T=T, A=Set[a].univ), uni)
    for A in stsets:
        if A in stopped_events(F, T):
            h: A in stopped_events(F, T)
            p: (A in F_inf(F)) and all(A & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = by(L.stop_events_iff(F=F, T=T, A=A), h)
            p1: A in F_inf(F) = L.conjD1(p)
            p2: all(A & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = L.conjD2(p)
            q = L.conjD1(L.conjD2(L.sigma_algebra_def(fs)))
            d1: diff(Set[a].univ, A) in F_inf(F) = by(q, p1)
            for n in nat:
                sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
                e: {w for w in a if T(w) == at(n)} in F(n) = vs
                i: A & {v for v in a if T(v) == at(n)} in F(n) = p2
                d: diff({v for v in a if T(v) == at(n)}, A & {v for v in a if T(v) == at(n)}) in F(n) = L.measure_sigma_diff(sg, e, i)
                for w in a:
                    c1: (w in diff(Set[a].univ, A) & {v for v in a if T(v) == at(n)}) == ((w in diff(Set[a].univ, A)) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
                    c2: (w in diff(Set[a].univ, A)) == ((w in Set[a].univ) and ~(w in A)) = L.member_diff
                    c3: w in Set[a].univ = L.member_univ
                    c4: (w in diff({v for v in a if T(v) == at(n)}, A & {v for v in a if T(v) == at(n)})) == ((w in {v for v in a if T(v) == at(n)}) and ~(w in A & {v for v in a if T(v) == at(n)})) = L.member_diff
                    c5: (w in A & {v for v in a if T(v) == at(n)}) == ((w in A) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
                    r: (w in diff({v for v in a if T(v) == at(n)}, A & {v for v in a if T(v) == at(n)})) == (w in diff(Set[a].univ, A) & {v for v in a if T(v) == at(n)}) = by(auto, c1, c2, c3, c4, c5)
                d2: diff(Set[a].univ, A) & {v for v in a if T(v) == at(n)} in F(n) = L.event_eq(d, r)
            both: (diff(Set[a].univ, A) in F_inf(F)) and all(diff(Set[a].univ, A) & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = L.conjI(d1, d2)
            res: diff(Set[a].univ, A) in stopped_events(F, T) = by(L.stop_events_iff(F=F, T=T, A=diff(Set[a].univ, A)), both)
        cl: implies(A in stopped_events(F, T), diff(Set[a].univ, A) in stopped_events(F, T)) = auto
    for A in stseqs:
        if all(A(k) in stopped_events(F, T) for k in nat):
            h: all(A(k) in stopped_events(F, T) for k in nat)
            for k in nat:
                hk: A(k) in stopped_events(F, T) = h
                p: (A(k) in F_inf(F)) and all(A(k) & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = by(L.stop_events_iff(F=F, T=T, A=A(k)), hk)
                p1: A(k) in F_inf(F) = L.conjD1(p)
                p2: all(A(k) & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = L.conjD2(p)
            f1: all(A(k) in F_inf(F) for k in nat) = p1
            q = L.conjD2(L.conjD2(L.sigma_algebra_def(fs)))
            d1: {w for w in a if any(w in A(k) for k in nat)} in F_inf(F) = by(q, f1)
            for n in nat:
                sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
                for k in nat:
                    i: A(k) & {v for v in a if T(v) == at(n)} in F(n) = p2
                    im: {w for w in a if w in A(k) & {v for v in a if T(v) == at(n)}} in F(n) = L.event_member(i)
                un: {w for w in a if any(w in A(k) & {v for v in a if T(v) == at(n)} for k in nat)} in F(n) = L.event_ex(sg, im)
                for w in a:
                    c1: (w in {v for v in a if any(v in A(k) for k in nat)} & {v for v in a if T(v) == at(n)}) == ((w in {v for v in a if any(v in A(k) for k in nat)}) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
                    c2: (w in {v for v in a if any(v in A(k) for k in nat)}) == any(w in A(k) for k in nat) = L.member_collect
                    if any(w in A(k) & {v for v in a if T(v) == at(n)} for k in nat):
                        ex: any(w in A(k) & {v for v in a if T(v) == at(n)} for k in nat)
                        k, hk = choose(ex)
                        x: (w in A(k)) and (w in {v for v in a if T(v) == at(n)}) = by(L.member_inter_iff, hk)
                        y: any(w in A(j) for j in nat) = by(L.conjD1(x), witness=k)
                        one: (w in {v for v in a if any(v in A(k) for k in nat)}) and (w in {v for v in a if T(v) == at(n)}) = by(auto, c2, y, L.conjD2(x))
                    if (w in {v for v in a if any(v in A(k) for k in nat)}) and (w in {v for v in a if T(v) == at(n)}):
                        g: (w in {v for v in a if any(v in A(k) for k in nat)}) and (w in {v for v in a if T(v) == at(n)})
                        g1: w in {v for v in a if any(v in A(k) for k in nat)} = L.conjD1(g)
                        g2: w in {v for v in a if T(v) == at(n)} = L.conjD2(g)
                        y: any(w in A(k) for k in nat) = by(c2, g1)
                        k, hk = choose(y)
                        x: w in A(k) & {v for v in a if T(v) == at(n)} = by(L.member_inter_iff, L.conjI(hk, g2))
                        two: any(w in A(j) & {v for v in a if T(v) == at(n)} for j in nat) = by(x, witness=k)
                    eq: any(w in A(k) & {v for v in a if T(v) == at(n)} for k in nat) == ((w in {v for v in a if any(v in A(k) for k in nat)}) and (w in {v for v in a if T(v) == at(n)})) = L.iffI(one, two)
                    c0: (w in {v for v in a if any(v in A(k) & {u for u in a if T(u) == at(n)} for k in nat)}) == any(w in A(k) & {u for u in a if T(u) == at(n)} for k in nat) = L.member_collect
                    r: (w in {v for v in a if any(v in A(k) & {u for u in a if T(u) == at(n)} for k in nat)}) == (w in {v for v in a if any(v in A(k) for k in nat)} & {v for v in a if T(v) == at(n)}) = by(auto, c0, eq, c1)
                d2: {v for v in a if any(v in A(k) for k in nat)} & {v for v in a if T(v) == at(n)} in F(n) = L.event_eq(un, r)
            both: ({v for v in a if any(v in A(k) for k in nat)} in F_inf(F)) and all({v for v in a if any(v in A(k) for k in nat)} & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = L.conjI(d1, d2)
            res: {v for v in a if any(v in A(k) for k in nat)} in stopped_events(F, T) = by(L.stop_events_iff(F=F, T=T, A={v for v in a if any(v in A(k) for k in nat)}), both)
        cu: implies(all(A(k) in stopped_events(F, T) for k in nat), {v for v in a if any(v in A(k) for k in nat)} in stopped_events(F, T)) = auto
    return by(L.sigma_algebra_def, u, cl, cu)

@theorem(theory='stopping_times')
def stop_events_mono(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, stop_time], T: Fn[a, stop_time], A: Set[a]):
    "Theorem 3.1: a later stopping time knows more."
    fl, st, le, h = given(filtration(M, F), is_stopping(F, T), all(stop_le(S(w), T(w)) for w in a), A in stopped_events(F, S))
    show(A in stopped_events(F, T))
    p: (A in F_inf(F)) and all(A & {v for v in a if S(v) == at(n)} in F(n) for n in nat) = by(L.stop_events_iff(F=F, T=S, A=A), h)
    p1: A in F_inf(F) = L.conjD1(p)
    p2: all(A & {v for v in a if S(v) == at(n)} in F(n) for n in nat) = L.conjD2(p)
    vt: all({w for w in a if T(w) == at(n)} in F(n) for n in nat) = by(L.stop_value_events(F=F, T=T), st)
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for k in nat:
            if k <= n:
                kn: k <= n
                e0: A & {v for v in a if S(v) == at(k)} in F(k) = p2
                e1: A & {v for v in a if S(v) == at(k)} in F(n) = L.filtration_later(fl, e0, kn)
                c: {w for w in a if k <= n} in F(n) = L.event_const(sg, c=k <= n)
                r: {w for w in a if (k <= n) and (w in A & {v for v in a if S(v) == at(k)})} in F(n) = L.event_and(sg, c, L.event_member(e1))
            else:
                no: ~(k <= n)
                z: {w for w in a if False} in F(n) = L.event_const(sg, c=False)
                for w in a:
                    f: False == ((k <= n) and (w in A & {v for v in a if S(v) == at(k)})) = by(auto, no)
                r: {w for w in a if (k <= n) and (w in A & {v for v in a if S(v) == at(k)})} in F(n) = L.event_same(z, f)
            q: {w for w in a if (k <= n) and (w in A & {v for v in a if S(v) == at(k)})} in F(n) = auto
        u: {w for w in a if any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat)} in F(n) = L.event_ex(sg, q)
        et: {w for w in a if T(w) == at(n)} in F(n) = vt
        both: {w for w in a if any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat) and (T(w) == at(n))} in F(n) = L.event_and(sg, u, et)
        for w in a:
            c1: (w in A & {v for v in a if T(v) == at(n)}) == ((w in A) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
            c2: (w in {v for v in a if T(v) == at(n)}) == (T(w) == at(n)) = L.member_collect
            if any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat) and (T(w) == at(n)):
                g: any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat) and (T(w) == at(n))
                ex: any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat) = L.conjD1(g)
                k, hk = choose(ex)
                x: (w in A) and (w in {v for v in a if S(v) == at(k)}) = by(L.member_inter_iff, L.conjD2(hk))
                y1: w in A = L.conjD1(x)
                y2: T(w) == at(n) = L.conjD2(g)
                one: (w in A) and (T(w) == at(n)) = L.conjI(y1, y2)
            if (w in A) and (T(w) == at(n)):
                g: (w in A) and (T(w) == at(n))
                wa: w in A = L.conjD1(g)
                tn: T(w) == at(n) = L.conjD2(g)
                lw: stop_le(S(w), T(w)) = le
                l2: stop_le(S(w), at(n)) = by(tn, lw)
                h3: any(j <= n and S(w) == at(j) for j in nat) = by(L.stop_le_by(s=S(w), n=n), l2)
                k, hk = choose(h3)
                kl: k <= n = L.conjD1(hk)
                sk: S(w) == at(k) = L.conjD2(hk)
                m: (w in {v for v in a if S(v) == at(k)}) == (S(w) == at(k)) = L.member_collect
                i: w in {v for v in a if S(v) == at(k)} = by(auto, m, sk)
                x: w in A & {v for v in a if S(v) == at(k)} = by(L.member_inter_iff, L.conjI(wa, i))
                two1: any((j <= n) and (w in A & {v for v in a if S(v) == at(j)}) for j in nat) = by(L.conjI(kl, x), witness=k)
                two: any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat) and (T(w) == at(n)) = L.conjI(two1, tn)
            eq: (any((k <= n) and (w in A & {v for v in a if S(v) == at(k)}) for k in nat) and (T(w) == at(n))) == ((w in A) and (T(w) == at(n))) = L.iffI(one, two)
            c0: (w in {v for v in a if any((k <= n) and (v in A & {u for u in a if S(u) == at(k)}) for k in nat) and (T(v) == at(n))}) == (any((k <= n) and (w in A & {u for u in a if S(u) == at(k)}) for k in nat) and (T(w) == at(n))) = L.member_collect
            r: (w in {v for v in a if any((k <= n) and (v in A & {u for u in a if S(u) == at(k)}) for k in nat) and (T(v) == at(n))}) == (w in A & {v for v in a if T(v) == at(n)}) = by(auto, c0, eq, c1, c2)
        d2: A & {v for v in a if T(v) == at(n)} in F(n) = L.event_eq(both, r)
    res: (A in F_inf(F)) and all(A & {v for v in a if T(v) == at(n)} in F(n) for n in nat) = L.conjI(p1, d2)
    return by(L.stop_events_iff(F=F, T=T, A=A), res)

@theorem(theory='stopping_times')
def stop_events_value(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time], t: stop_time):
    "Proposition 3.3: the events ``T = t`` are known at ``T``."
    fl, st = given(filtration(M, F), is_stopping(F, T))
    show({w for w in a if T(w) == t} in stopped_events(F, T))
    vs: all({w for w in a if T(w) == at(n)} in F(n) for n in nat) = by(L.stop_value_events(F=F, T=T), st)
    fs: sigma_algebra(F_inf(F)) = L.stop_F_inf_sigma
    match t:
        case stop_time.never:
            for n in nat:
                e: {w for w in a if T(w) == at(n)} in F(n) = vs
                i: {w for w in a if T(w) == at(n)} in F_inf(F) = L.stop_F_inf_member(e)
                im: {w for w in a if w in {v for v in a if T(v) == at(n)}} in F_inf(F) = L.event_member(i)
            un: {w for w in a if any(w in {v for v in a if T(v) == at(n)} for n in nat)} in F_inf(F) = L.event_ex(fs, im)
            no: {w for w in a if ~any(w in {v for v in a if T(v) == at(n)} for n in nat)} in F_inf(F) = L.event_not(fs, un)
            for w in a:
                for n in nat:
                    m: (w in {v for v in a if T(v) == at(n)}) == (T(w) == at(n)) = L.member_collect
                if ~any(w in {v for v in a if T(v) == at(n)} for n in nat):
                    g: ~any(w in {v for v in a if T(v) == at(n)} for n in nat)
                    cs: any(T(w) == at(n) for n in nat) or (T(w) == never) = L.stop_time_cases
                    if any(T(w) == at(n) for n in nat):
                        ex: any(T(w) == at(n) for n in nat)
                        n, hn = choose(ex)
                        i: w in {v for v in a if T(v) == at(n)} = by(auto, m, hn)
                        ex2: any(w in {v for v in a if T(v) == at(k)} for k in nat) = by(i, witness=n)
                        bad: False = by(auto, ex2, g)
                    nx: ~any(T(w) == at(n) for n in nat) = auto
                    one: T(w) == never = by(auto, cs, nx)
                if T(w) == never:
                    y: T(w) == never
                    if any(w in {v for v in a if T(v) == at(n)} for n in nat):
                        ex: any(w in {v for v in a if T(v) == at(n)} for n in nat)
                        n, hn = choose(ex)
                        x: T(w) == at(n) = by(auto, m, hn)
                        q: at(n) == never = by(auto, x, y)
                        bad: False = by(auto, q, L.stop_time_at_never_neq(n=n))
                    two: ~any(w in {v for v in a if T(v) == at(n)} for n in nat) = auto
                eq: ~any(w in {v for v in a if T(v) == at(n)} for n in nat) == (T(w) == never) = L.iffI(one, two)
                c0: (w in {v for v in a if ~any(v in {u for u in a if T(u) == at(n)} for n in nat)}) == ~any(w in {u for u in a if T(u) == at(n)} for n in nat) = L.member_collect
                c2: (w in {v for v in a if T(v) == never}) == (T(w) == never) = L.member_collect
                r: (w in {v for v in a if ~any(v in {u for u in a if T(u) == at(n)} for n in nat)}) == (w in {v for v in a if T(v) == never}) = by(auto, c0, eq, c2)
            fi: {w for w in a if T(w) == never} in F_inf(F) = L.event_eq(no, r)
            for n in nat:
                sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
                z: {w for w in a if False} in F(n) = L.event_const(sg, c=False)
                for w in a:
                    c1: (w in {v for v in a if T(v) == never} & {v for v in a if T(v) == at(n)}) == ((w in {v for v in a if T(v) == never}) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
                    c2: (w in {v for v in a if T(v) == never}) == (T(w) == never) = L.member_collect
                    c3: (w in {v for v in a if T(v) == at(n)}) == (T(w) == at(n)) = L.member_collect
                    if (T(w) == never) and (T(w) == at(n)):
                        g: (T(w) == never) and (T(w) == at(n))
                        g1: T(w) == never = L.conjD1(g)
                        g2: T(w) == at(n) = L.conjD2(g)
                        q: at(n) == never = by(auto, g1, g2)
                        bad: False = by(auto, q, L.stop_time_at_never_neq(n=n))
                    nb: ~((T(w) == never) and (T(w) == at(n))) = auto
                    c4: (w in {v for v in a if False}) == False = L.member_collect
                    r: (w in {v for v in a if False}) == (w in {v for v in a if T(v) == never} & {v for v in a if T(v) == at(n)}) = by(auto, c1, c2, c3, c4, nb)
                i: {w for w in a if T(w) == never} & {w for w in a if T(w) == at(n)} in F(n) = L.event_eq(z, r)
            res: ({w for w in a if T(w) == never} in F_inf(F)) and all({w for w in a if T(w) == never} & {w for w in a if T(w) == at(n)} in F(n) for n in nat) = L.conjI(fi, i)
            return by(L.stop_events_iff(F=F, T=T, A={w for w in a if T(w) == never}), res)
        case at(k):
            ek: {w for w in a if T(w) == at(k)} in F(k) = vs
            fi: {w for w in a if T(w) == at(k)} in F_inf(F) = L.stop_F_inf_member(ek)
            for n in nat:
                sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
                en: {w for w in a if T(w) == at(n)} in F(n) = vs
                c: {w for w in a if at(k) == at(n)} in F(n) = L.event_const(sg, c=at(k) == at(n))
                both: {w for w in a if (at(k) == at(n)) and (T(w) == at(n))} in F(n) = L.event_and(sg, c, en)
                for w in a:
                    c1: (w in {v for v in a if T(v) == at(k)} & {v for v in a if T(v) == at(n)}) == ((w in {v for v in a if T(v) == at(k)}) and (w in {v for v in a if T(v) == at(n)})) = L.member_inter_iff
                    c2: (w in {v for v in a if T(v) == at(k)}) == (T(w) == at(k)) = L.member_collect
                    c3: (w in {v for v in a if T(v) == at(n)}) == (T(w) == at(n)) = L.member_collect
                    c4: (w in {v for v in a if (at(k) == at(n)) and (T(v) == at(n))}) == ((at(k) == at(n)) and (T(w) == at(n))) = L.member_collect
                    if (at(k) == at(n)) and (T(w) == at(n)):
                        g: (at(k) == at(n)) and (T(w) == at(n))
                        g1: at(k) == at(n) = L.conjD1(g)
                        g2: T(w) == at(n) = L.conjD2(g)
                        g3: T(w) == at(k) = by(auto, g1, g2)
                        one: (T(w) == at(k)) and (T(w) == at(n)) = L.conjI(g3, g2)
                    if (T(w) == at(k)) and (T(w) == at(n)):
                        g: (T(w) == at(k)) and (T(w) == at(n))
                        g1: T(w) == at(k) = L.conjD1(g)
                        g2: T(w) == at(n) = L.conjD2(g)
                        g3: at(k) == at(n) = by(auto, g1, g2)
                        two: (at(k) == at(n)) and (T(w) == at(n)) = L.conjI(g3, g2)
                    eq: ((at(k) == at(n)) and (T(w) == at(n))) == ((T(w) == at(k)) and (T(w) == at(n))) = L.iffI(one, two)
                    r: (w in {v for v in a if (at(k) == at(n)) and (T(v) == at(n))}) == (w in {v for v in a if T(v) == at(k)} & {v for v in a if T(v) == at(n)}) = by(auto, c1, c2, c3, c4, eq)
                i: {w for w in a if T(w) == at(k)} & {w for w in a if T(w) == at(n)} in F(n) = L.event_eq(both, r)
            res: ({w for w in a if T(w) == at(k)} in F_inf(F)) and all({w for w in a if T(w) == at(k)} & {w for w in a if T(w) == at(n)} in F(n) for n in nat) = L.conjI(fi, i)
            return by(L.stop_events_iff(F=F, T=T, A={w for w in a if T(w) == at(k)}), res)

@theorem(theory='stopping_times')
def stop_events_const(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], c: nat, A: Set[a]):
    "Theorem 3.1: at a constant time ``c`` the events known are those of ``F(c)``."
    fl = given(filtration(M, F))
    show((A in stopped_events(F, lambda v: at(c))) == (A in F(c)))
    d: (A in stopped_events(F, lambda v: at(c))) == ((A in F_inf(F)) and all(A & {w for w in a if at(c) == at(n)} in F(n) for n in nat)) = L.stop_events_iff
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        for w in a:
            c1: (w in A & {v for v in a if at(c) == at(n)}) == ((w in A) and (w in {v for v in a if at(c) == at(n)})) = L.member_inter_iff
            c2: (w in {v for v in a if at(c) == at(n)}) == (at(c) == at(n)) = L.member_collect
    if A in stopped_events(F, lambda v: at(c)):
        h: A in stopped_events(F, lambda v: at(c))
        p: (A in F_inf(F)) and all(A & {w for w in a if at(c) == at(n)} in F(n) for n in nat) = by(d, h)
        p2: all(A & {w for w in a if at(c) == at(n)} in F(n) for n in nat) = L.conjD2(p)
        ic: A & {w for w in a if at(c) == at(c)} in F(c) = p2
        for w in a:
            d1: (w in A & {v for v in a if at(c) == at(c)}) == ((w in A) and (w in {v for v in a if at(c) == at(c)})) = L.member_inter_iff
            d2: (w in {v for v in a if at(c) == at(c)}) == (at(c) == at(c)) = L.member_collect
            rr: at(c) == at(c) = L.eq_refl
            r: (w in A & {v for v in a if at(c) == at(c)}) == (w in A) = by(auto, d1, d2, rr)
        one: A in F(c) = L.event_eq(ic, r)
    if A in F(c):
        h: A in F(c)
        fi: A in F_inf(F) = L.stop_F_inf_member(h)
        for n in nat:
            sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
            if at(c) == at(n):
                e: at(c) == at(n)
                cn: c == n = L.stop_time_at_inject(e)
                an: A in F(n) = by(cn, h)
                for w in a:
                    d1: (w in A & {v for v in a if at(c) == at(n)}) == ((w in A) and (w in {v for v in a if at(c) == at(n)})) = L.member_inter_iff
                    d2: (w in {v for v in a if at(c) == at(n)}) == (at(c) == at(n)) = L.member_collect
                    r: (w in A) == (w in A & {v for v in a if at(c) == at(n)}) = by(auto, d1, d2, e)
                res: A & {w for w in a if at(c) == at(n)} in F(n) = L.event_eq(an, r)
            else:
                ne: ~(at(c) == at(n))
                z: {w for w in a if False} in F(n) = L.event_const(sg, c=False)
                for w in a:
                    d1: (w in A & {v for v in a if at(c) == at(n)}) == ((w in A) and (w in {v for v in a if at(c) == at(n)})) = L.member_inter_iff
                    d2: (w in {v for v in a if at(c) == at(n)}) == (at(c) == at(n)) = L.member_collect
                    d3: (w in {v for v in a if False}) == False = L.member_collect
                    r: (w in {v for v in a if False}) == (w in A & {v for v in a if at(c) == at(n)}) = by(auto, d1, d2, d3, ne)
                res: A & {w for w in a if at(c) == at(n)} in F(n) = L.event_eq(z, r)
            q: A & {w for w in a if at(c) == at(n)} in F(n) = auto
        both: (A in F_inf(F)) and all(A & {w for w in a if at(c) == at(n)} in F(n) for n in nat) = L.conjI(fi, q)
        two: A in stopped_events(F, lambda v: at(c)) = by(d, both)
    return L.iffI(one, two)



# Theorem 4.3: the martingale transform.

@theorem(theory='stopping_times')
def stop_transform_zero(V: Fn[nat, a, real], X: Fn[nat, a, real], w: a):
    show(stop_transform(V, X, 0, w) == V(0, w) * X(0, w))

    def u(i: nat):
        return V(i, w) * (X(i, w) - (real(0) if i == 0 else X(i - 1, w)))

    d: stop_transform(V, X, 0, w) == psum(u, Suc(0)) = L.stop_transform_def
    s: psum(u, Suc(0)) == psum(u, 0) + u(0) = L.psum_def_2
    z: psum(u, 0) == 0 = L.psum_def_1
    c: (real(0) if nat(0) == 0 else X(nat(0) - 1, w)) == real(0) = L.if_P1
    e1: X(0, w) - (real(0) if nat(0) == 0 else X(nat(0) - 1, w)) == X(0, w) = linarith(c)
    e: u(0) == V(0, w) * X(0, w) = by(auto, e1)
    return by(auto, d, s, z, e)

@theorem(theory='stopping_times')
def stop_transform_next(V: Fn[nat, a, real], X: Fn[nat, a, real], n: nat, w: a):
    show(stop_transform(V, X, Suc(n), w) == stop_transform(V, X, n, w) + V(Suc(n), w) * (X(Suc(n), w) - X(n, w)))

    def u(i: nat):
        return V(i, w) * (X(i, w) - (real(0) if i == 0 else X(i - 1, w)))

    d1: stop_transform(V, X, Suc(n), w) == psum(u, Suc(Suc(n))) = L.stop_transform_def
    d0: stop_transform(V, X, n, w) == psum(u, Suc(n)) = L.stop_transform_def
    s: psum(u, Suc(Suc(n))) == psum(u, Suc(n)) + u(Suc(n)) = L.psum_def_2
    nz: ~(Suc(n) == 0) = linarith
    p: Suc(n) - 1 == n = linarith
    c: (real(0) if Suc(n) == 0 else X(Suc(n) - 1, w)) == X(Suc(n) - 1, w) = L.if_not_P1(nz)
    c2: (real(0) if Suc(n) == 0 else X(Suc(n) - 1, w)) == X(n, w) = by(c, p)
    e: u(Suc(n)) == V(Suc(n), w) * (X(Suc(n), w) - X(n, w)) = by(auto, c2)
    return by(auto, d1, d0, s, e)

@theorem(theory='stopping_times')
def stop_cond_parts(M: Set[Set[a]], P: "'a set ⇒ real", F: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real]):
    "What a conditional expectation on a probability space says of the two variables."
    h = given(has_cond_expect(M, M, P, F, X, Y))
    show(sigma_algebra(F) and all(implies(A in F, A in M) for A in stsets)
         and any(has_integral_on(M, M, P, X, r) for r in real)
         and any(has_integral_on(M, M, P, Y, r) for r in real) and random_var(F, Y))
    p = L.cond_expect_parts(h)
    return by(auto, L.conjD1(p), L.conjD1(L.conjD2(p)), L.conjD1(L.conjD2(L.conjD2(p))), L.conjD1(L.conjD2(L.conjD2(L.conjD2(p)))), L.conjD1(L.conjD2(L.conjD2(L.conjD2(L.conjD2(p))))))

@theorem(theory='stopping_times')
def stop_space(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real]):
    "The space of a martingale is a probability space."
    mg = given(martingale(M, P, F, X))
    show(prob_space(M, P))
    d = L.martingale_def(mg)
    e0: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(d)))
    e: any(has_expect(M, P, X(0), r) for r in real) = e0
    r, hr = choose(e)
    return L.expect_space(hr)

@theorem(theory='stopping_times')
def stop_univ(M: Set[Set[a]], P: "'a set ⇒ real"):
    h = given(prob_space(M, P))
    show(P(Set[a].univ) == 1)
    for w in a:
        u: w in Set[a].univ = L.member_univ
    return L.prob_all(h, u)

@theorem(theory='stopping_times')
def stop_transform_cond(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], V: Fn[nat, a, real], W: Fn[a, real], n: nat, K: real):
    "The conditional expectation of the transform one step ahead."
    ct, cx, cw, rv, bd = given(
        has_cond_expect(M, M, P, F(n), stop_transform(V, X, n), stop_transform(V, X, n)),
        has_cond_expect(M, M, P, F(n), X(n), X(n)),
        has_cond_expect(M, M, P, F(n), X(Suc(n)), W),
        random_var(F(n), V(Suc(n))), all(abs(V(Suc(n), w)) <= K for w in a))
    show(has_cond_expect(M, M, P, F(n), stop_transform(V, X, Suc(n)),
                         lambda w: stop_transform(V, X, n, w) + V(Suc(n), w) * (W(w) - X(n, w))))
    m1: has_cond_expect(M, M, P, F(n), lambda w: -real(1) * X(n, w), lambda w: -real(1) * X(n, w)) = L.cond_expect_scale(cx)
    d0: has_cond_expect(M, M, P, F(n), lambda w: X(Suc(n), w) + -real(1) * X(n, w), lambda w: W(w) + -real(1) * X(n, w)) = L.cond_expect_add(cw, m1)
    d1: has_cond_expect(M, M, P, F(n), lambda w: V(Suc(n), w) * (X(Suc(n), w) + -real(1) * X(n, w)), lambda w: V(Suc(n), w) * (W(w) + -real(1) * X(n, w))) = L.cond_expect_pull(d0, rv, bd)
    d2: has_cond_expect(M, M, P, F(n), lambda w: stop_transform(V, X, n, w) + V(Suc(n), w) * (X(Suc(n), w) + -real(1) * X(n, w)), lambda w: stop_transform(V, X, n, w) + V(Suc(n), w) * (W(w) + -real(1) * X(n, w))) = L.cond_expect_add(ct, d1)
    for w in a:
        s: stop_transform(V, X, Suc(n), w) == stop_transform(V, X, n, w) + V(Suc(n), w) * (X(Suc(n), w) - X(n, w)) = L.stop_transform_next
        a1: X(Suc(n), w) + -real(1) * X(n, w) == X(Suc(n), w) - X(n, w) = ring
        a2: W(w) + -real(1) * X(n, w) == W(w) - X(n, w) = ring
        e1: stop_transform(V, X, n, w) + V(Suc(n), w) * (X(Suc(n), w) + -real(1) * X(n, w)) == stop_transform(V, X, Suc(n), w) = by(auto, s, a1)
        e2: stop_transform(V, X, n, w) + V(Suc(n), w) * (W(w) + -real(1) * X(n, w)) == stop_transform(V, X, n, w) + V(Suc(n), w) * (W(w) - X(n, w)) = by(auto, a2)
    return L.cond_expect_same(d2, e1, e2)

@theorem(theory='stopping_times')
def stop_events_in(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], k: nat):
    fl = given(filtration(M, F))
    show(all(implies(A in F(k), A in M) for A in stsets))
    for A in stsets:
        if A in F(k):
            hA: A in F(k)
            am: A in M = L.filtration_sub(fl, hA)
        sm: implies(A in F(k), A in M) = auto
    return sm

@theorem(theory='stopping_times')
def stop_values_self(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], k: nat):
    "An adapted integrable value is its own conditional expectation."
    fl, rx, ex = given(filtration(M, F), all(random_var(F(j), X(j)) for j in nat), all(any(has_expect(M, P, X(j), r) for r in real) for j in nat))
    show(has_cond_expect(M, M, P, F(k), X(k), X(k)))
    sg: sigma_algebra(F(k)) = L.filtration_sigma(fl)
    sm: all(implies(A in F(k), A in M) for A in stsets) = L.stop_events_in(fl)
    xr: random_var(F(k), X(k)) = rx
    xe: any(has_expect(M, P, X(k), r) for r in real) = ex
    r, hr = choose(xe)
    xi: has_integral_on(M, M, P, X(k), r) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M=M, P=P, X=X(k), r=r), hr)
    return L.cond_expect_self(sg, sm, L.conjD1(xi), xr)

@theorem(theory='stopping_times')
def stop_transform_self(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], V: Fn[nat, a, real], n: nat):
    "The transform of an integrable adapted process by bounded predictable factors is adapted and integrable."
    fl, rx, ex, r0, rv, bd = given(filtration(M, F), all(random_var(F(k), X(k)) for k in nat),
        all(any(has_expect(M, P, X(k), r) for r in real) for k in nat),
        random_var(F(0), V(0)), all(random_var(F(k), V(Suc(k))) for k in nat),
        all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat))
    show(has_cond_expect(M, M, P, F(n), stop_transform(V, X, n), stop_transform(V, X, n)))
    match n:
        case 0:
            cx0: has_cond_expect(M, M, P, F(0), X(0), X(0)) = L.stop_values_self(fl, rx, ex)
            b0: any(all(abs(V(0, w)) <= K for w in a) for K in real) = bd
            K, bk = choose(b0)
            p: has_cond_expect(M, M, P, F(0), lambda w: V(0, w) * X(0, w), lambda w: V(0, w) * X(0, w)) = L.cond_expect_pull(cx0, r0, bk)
            for w in a:
                z: stop_transform(V, X, 0, w) == V(0, w) * X(0, w) = L.stop_transform_zero
                e: V(0, w) * X(0, w) == stop_transform(V, X, 0, w) = by(auto, z)
            res: has_cond_expect(M, M, P, F(0), stop_transform(V, X, 0), stop_transform(V, X, 0)) = L.cond_expect_same(p, e, e)
            return res
        case Suc(m):
            ih: has_cond_expect(M, M, P, F(m), stop_transform(V, X, m), stop_transform(V, X, m)) = stop_transform_self(M, P, F, X, V, m)
            x1: any(has_expect(M, P, X(Suc(m)), r) for r in real) = ex
            r1, h1 = choose(x1)
            sgm: sigma_algebra(F(m)) = L.filtration_sigma(fl)
            smm: all(implies(A in F(m), A in M) for A in stsets) = L.stop_events_in(fl)
            exw: any(has_cond_expect(M, M, P, F(m), X(Suc(m)), W) for W in stfuns) = L.cond_expect_exists(h1, sgm, smm)
            W, cw = choose(exw)
            bm: any(all(abs(V(Suc(m), w)) <= K for w in a) for K in real) = bd
            K, bk = choose(bm)
            vr0: random_var(F(m), V(m + 1)) = rv
            ns: Suc(m) == m + 1 = linarith
            vr: random_var(F(m), V(Suc(m))) = by(ns, vr0)
            cxm: has_cond_expect(M, M, P, F(m), X(m), X(m)) = L.stop_values_self(fl, rx, ex)
            st: has_cond_expect(M, M, P, F(m), stop_transform(V, X, Suc(m)), lambda w: stop_transform(V, X, m, w) + V(Suc(m), w) * (W(w) - X(m, w))) = L.stop_transform_cond(ih, cxm, cw, vr, bk)
            parts = L.stop_cond_parts(st)
            integ: any(has_integral_on(M, M, P, stop_transform(V, X, Suc(m)), r) for r in real) = L.conjD1(L.conjD2(L.conjD2(parts)))
            r2, hi = choose(integ)
            sg1: sigma_algebra(F(Suc(m))) = L.filtration_sigma(fl)
            sm1: all(implies(A in F(Suc(m)), A in M) for A in stsets) = L.stop_events_in(fl)
            ml: m <= Suc(m) = linarith
            for A in stsets:
                if A in F(m):
                    hA: A in F(m)
                    am: A in F(Suc(m)) = L.filtration_later(fl, hA, ml)
                up: implies(A in F(m), A in F(Suc(m))) = auto
            partsm = L.stop_cond_parts(ih)
            tm: random_var(F(m), stop_transform(V, X, m)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(partsm))))
            t1: random_var(F(Suc(m)), stop_transform(V, X, m)) = L.cond_rv_larger(tm, up)
            v1: random_var(F(Suc(m)), V(Suc(m))) = L.cond_rv_larger(vr, up)
            xm: random_var(F(m), X(m)) = rx
            x2: random_var(F(Suc(m)), X(m)) = L.cond_rv_larger(xm, up)
            x3: random_var(F(Suc(m)), X(Suc(m))) = rx
            diff_: random_var(F(Suc(m)), lambda w: X(Suc(m), w) - X(m, w)) = L.rv_sub(sg1, x3, x2)
            prod_: random_var(F(Suc(m)), lambda w: V(Suc(m), w) * (X(Suc(m), w) - X(m, w))) = L.rv_mult(sg1, v1, diff_)
            sum_: random_var(F(Suc(m)), lambda w: stop_transform(V, X, m, w) + V(Suc(m), w) * (X(Suc(m), w) - X(m, w))) = L.rv_add(sg1, t1, prod_)
            for w in a:
                s: stop_transform(V, X, Suc(m), w) == stop_transform(V, X, m, w) + V(Suc(m), w) * (X(Suc(m), w) - X(m, w)) = L.stop_transform_next
                e: stop_transform(V, X, m, w) + V(Suc(m), w) * (X(Suc(m), w) - X(m, w)) == stop_transform(V, X, Suc(m), w) = by(auto, s)
            rn: random_var(F(Suc(m)), stop_transform(V, X, Suc(m))) = L.rv_same(sum_, e)
            res: has_cond_expect(M, M, P, F(Suc(m)), stop_transform(V, X, Suc(m)), stop_transform(V, X, Suc(m))) = L.cond_expect_self(sg1, sm1, hi, rn)
            n1: Suc(m) == m + 1 = linarith
            return by(n1, res)

@theorem(theory='stopping_times')
def stop_transform_martingale(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], V: Fn[nat, a, real]):
    "Theorem 4.3: the transform of a martingale by bounded predictable factors is a martingale."
    mg, r0, rv, bd = given(martingale(M, P, F, X), random_var(F(0), V(0)), all(random_var(F(k), V(Suc(k))) for k in nat),
        all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat))
    show(martingale(M, P, F, stop_transform(V, X)))
    d: filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat) = by(L.martingale_cond_expect(M, P, F, X), mg)
    fl: filtration(M, F) = L.conjD1(d)
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(d))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(d)))
    cs: all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat) = L.conjD2(L.conjD2(L.conjD2(d)))
    for n in nat:
        ct: has_cond_expect(M, M, P, F(n), stop_transform(V, X, n), stop_transform(V, X, n)) = L.stop_transform_self(fl, rx, ex, r0, rv, bd)
        cx: has_cond_expect(M, M, P, F(n), X(n), X(n)) = L.stop_values_self(fl, rx, ex)
        cw: has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) = cs
        bm: any(all(abs(V(Suc(n), w)) <= K for w in a) for K in real) = bd
        K, bk = choose(bm)
        vr: random_var(F(n), V(Suc(n))) = rv
        st: has_cond_expect(M, M, P, F(n), stop_transform(V, X, Suc(n)), lambda w: stop_transform(V, X, n, w) + V(Suc(n), w) * (X(n, w) - X(n, w))) = L.stop_transform_cond(ct, cx, cw, vr, bk)
        for w in a:
            e1: stop_transform(V, X, Suc(n), w) == stop_transform(V, X, Suc(n), w) = L.eq_refl
            z: X(n, w) - X(n, w) == real(0) = ring
            e2: stop_transform(V, X, n, w) + V(Suc(n), w) * (X(n, w) - X(n, w)) == stop_transform(V, X, n, w) = by(auto, z)
        step: has_cond_expect(M, M, P, F(n), stop_transform(V, X, Suc(n)), stop_transform(V, X, n)) = L.cond_expect_same(st, e1, e2)
        parts = L.stop_cond_parts(ct)
        yr: random_var(F(n), stop_transform(V, X, n)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(parts))))
        yi: any(has_integral_on(M, M, P, stop_transform(V, X, n), r) for r in real) = L.conjD1(L.conjD2(L.conjD2(parts)))
        r, hr = choose(yi)
        sp: prob_space(M, P) = L.stop_space(mg)
        u: P(Set[a].univ) == 1 = L.stop_univ(sp)
        hi: has_expect(M, P, stop_transform(V, X, n), r) = by(L.has_expect_integral_on(M=M, P=P, X=stop_transform(V, X, n), r=r), L.conjI(hr, u))
        yint: any(has_expect(M, P, stop_transform(V, X, n), s) for s in real) = by(hi, witness=r)
    all4: filtration(M, F) and all(random_var(F(n), stop_transform(V, X, n)) for n in nat) and all(any(has_expect(M, P, stop_transform(V, X, n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), stop_transform(V, X, Suc(n)), stop_transform(V, X, n)) for n in nat) = by(auto, fl, yr, yint, step)
    return by(L.martingale_cond_expect(M, P, F, stop_transform(V, X)), all4)

@theorem(theory='stopping_times')
def stop_transform_submartingale(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], V: Fn[nat, a, real]):
    "Theorem 4.3: the transform of a submartingale by non-negative bounded predictable factors is a submartingale."
    mg, r0, rv, bd, pos = given(submartingale(M, P, F, X), random_var(F(0), V(0)), all(random_var(F(k), V(Suc(k))) for k in nat),
        all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat), all(all(0 <= V(k, w) for w in a) for k in nat))
    show(submartingale(M, P, F, stop_transform(V, X)))
    d = L.submartingale_def(mg)
    fl: filtration(M, F) = L.conjD1(d)
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(d))
    ex: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(d)))
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        sm: all(implies(A in F(n), A in M) for A in stsets) = L.stop_events_in(fl)
        e1: any(has_expect(M, P, X(Suc(n)), r) for r in real) = ex
        r1, h1 = choose(e1)
        exw: any(has_cond_expect(M, M, P, F(n), X(Suc(n)), Y) for Y in stfuns) = L.cond_expect_exists(h1, sg, sm)
    e0: any(has_expect(M, P, X(0), r) for r in real) = ex
    r0_, h0 = choose(e0)
    sp: prob_space(M, P) = L.expect_space(h0)
    sk: any(all(has_cond_expect(M, M, P, F(n), X(Suc(n)), W(n)) for n in nat) for W in stprocs) = by(L.skolem_thm, exw)
    W, cs = choose(sk)
    eqx: submartingale(M, P, F, X) == (filtration(M, F) and all(random_var(F(n), X(n)) for n in nat)
        and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat)
        and all(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= W(n, w)) for w in a) for N in stsets) for n in nat)) = L.submartingale_cond_expect(cs)
    px: filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= W(n, w)) for w in a) for N in stsets) for n in nat) = by(eqx, mg)
    nulls: all(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= W(n, w)) for w in a) for N in stsets) for n in nat) = L.conjD2(L.conjD2(L.conjD2(px)))
    for n in nat:
        ct: has_cond_expect(M, M, P, F(n), stop_transform(V, X, n), stop_transform(V, X, n)) = L.stop_transform_self(fl, rx, ex, r0, rv, bd)
        cx: has_cond_expect(M, M, P, F(n), X(n), X(n)) = L.stop_values_self(fl, rx, ex)
        cw: has_cond_expect(M, M, P, F(n), X(Suc(n)), W(n)) = cs
        bm: any(all(abs(V(Suc(n), w)) <= K for w in a) for K in real) = bd
        K, bk = choose(bm)
        vr: random_var(F(n), V(Suc(n))) = rv
        step: has_cond_expect(M, M, P, F(n), stop_transform(V, X, Suc(n)), lambda w: stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w))) = L.stop_transform_cond(ct, cx, cw, vr, bk)
        parts = L.stop_cond_parts(ct)
        yr: random_var(F(n), stop_transform(V, X, n)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(parts))))
        yi: any(has_integral_on(M, M, P, stop_transform(V, X, n), r) for r in real) = L.conjD1(L.conjD2(L.conjD2(parts)))
        r, hr = choose(yi)
        u: P(Set[a].univ) == 1 = L.stop_univ(sp)
        hi: has_expect(M, P, stop_transform(V, X, n), r) = by(L.has_expect_integral_on(M=M, P=P, X=stop_transform(V, X, n), r=r), L.conjI(hr, u))
        yint: any(has_expect(M, P, stop_transform(V, X, n), s) for s in real) = by(hi, witness=r)
        nn: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), X(n, w) <= W(n, w)) for w in a) for N in stsets) = nulls
        N, hN = choose(nn)
        nF: N in F(n) = L.conjD1(hN)
        rest: (P(N) == 0) and all(implies(~(w in N), X(n, w) <= W(n, w)) for w in a) = L.conjD2(hN)
        nz: P(N) == 0 = L.conjD1(rest)
        nle: all(implies(~(w in N), X(n, w) <= W(n, w)) for w in a) = L.conjD2(rest)
        for w in a:
            if ~(w in N):
                no: ~(w in N)
                l: X(n, w) <= W(n, w) = by(nle, no)
                vp: 0 <= V(Suc(n), w) = pos
                dp: 0 <= W(n, w) - X(n, w) = linarith(l)
                m: 0 <= V(Suc(n), w) * (W(n, w) - X(n, w)) = L.real_le_mul(vp, dp)
                res: stop_transform(V, X, n, w) <= stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w)) = linarith(m)
            al: implies(~(w in N), stop_transform(V, X, n, w) <= stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w))) = auto
        all3: (N in F(n)) and (P(N) == 0) and all(implies(~(w in N), stop_transform(V, X, n, w) <= stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w))) for w in a) = by(auto, nF, nz, al)
        nul: any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), stop_transform(V, X, n, w) <= stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w))) for w in a) for N in stsets) = by(all3, witness=N)
    eqt: submartingale(M, P, F, stop_transform(V, X)) == (filtration(M, F) and all(random_var(F(n), stop_transform(V, X, n)) for n in nat)
        and all(any(has_expect(M, P, stop_transform(V, X, n), r) for r in real) for n in nat)
        and all(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), stop_transform(V, X, n, w) <= stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w))) for w in a) for N in stsets) for n in nat)) = L.submartingale_cond_expect(step)
    all4: filtration(M, F) and all(random_var(F(n), stop_transform(V, X, n)) for n in nat) and all(any(has_expect(M, P, stop_transform(V, X, n), r) for r in real) for n in nat) and all(any((N in F(n)) and (P(N) == 0) and all(implies(~(w in N), stop_transform(V, X, n, w) <= stop_transform(V, X, n, w) + V(Suc(n), w) * (W(n, w) - X(n, w))) for w in a) for N in stsets) for n in nat) = by(auto, fl, yr, yint, nul)
    return by(eqt, all4)

# Theorem 4.4: the stopped martingale.

@theorem(theory='stopping_times')
def stop_cap_next(t: stop_time, n: nat):
    show(stop_cap(t, Suc(n)) == stop_cap(t, n) + (0 if stop_le(t, at(n)) else 1))
    match t:
        case stop_time.never:
            a1: stop_cap(never, Suc(n)) == Suc(n) = L.stop_cap_def_2
            a0: stop_cap(never, n) == n = L.stop_cap_def_2
            if stop_le(never, at(n)):
                h: stop_le(never, at(n))
                x: any(j <= n and never == at(j) for j in nat) = by(L.stop_le_by(s=never, n=n), h)
                j, hj = choose(x)
                q: at(j) == never = by(auto, L.conjD2(hj))
                bad: False = by(auto, q, L.stop_time_at_never_neq(n=j))
            no: ~stop_le(never, at(n)) = auto
            i: (nat(0) if stop_le(never, at(n)) else 1) == 1 = L.if_not_P1(no)
            r: stop_cap(never, Suc(n)) == stop_cap(never, n) + (0 if stop_le(never, at(n)) else 1) = by(auto, a1, a0, i)
        case at(k):
            a1: stop_cap(at(k), Suc(n)) == min(k, Suc(n)) = L.stop_cap_def_1
            a0: stop_cap(at(k), n) == min(k, n) = L.stop_cap_def_1
            m1: min(k, Suc(n)) == (k if k <= Suc(n) else Suc(n)) = L.min_def
            m0: min(k, n) == (k if k <= n else n) = L.min_def
            le: stop_le(at(k), at(n)) == (k <= n) = L.stop_le_at
            if k <= n:
                c: k <= n
                c2: k <= Suc(n) = linarith(c)
                x1: min(k, Suc(n)) == k = by(L.if_P1(c2), m1)
                x0: min(k, n) == k = by(L.if_P1(c), m0)
                s: stop_le(at(k), at(n)) = by(le, c)
                i: (nat(0) if stop_le(at(k), at(n)) else 1) == 0 = L.if_P1(s)
                r: stop_cap(at(k), Suc(n)) == stop_cap(at(k), n) + (0 if stop_le(at(k), at(n)) else 1) = by(auto, a1, a0, x1, x0, i)
            else:
                c: ~(k <= n)
                c2: Suc(n) <= k = linarith(c)
                x0: min(k, n) == n = by(L.if_not_P1(c), m0)
                if k <= Suc(n):
                    d: k <= Suc(n)
                    e: k == Suc(n) = linarith(c2, d)
                    y0: min(k, Suc(n)) == k = by(L.if_P1(d), m1)
                    y1: min(k, Suc(n)) == Suc(n) = by(auto, y0, e)
                else:
                    d: ~(k <= Suc(n))
                    y1: min(k, Suc(n)) == Suc(n) = by(L.if_not_P1(d), m1)
                ns: ~stop_le(at(k), at(n)) = by(auto, le, c)
                i: (nat(0) if stop_le(at(k), at(n)) else 1) == 1 = L.if_not_P1(ns)
                r: stop_cap(at(k), Suc(n)) == stop_cap(at(k), n) + (0 if stop_le(at(k), at(n)) else 1) = by(auto, a1, a0, y1, x0, i)

@theorem(theory='stopping_times')
def stop_cap_zero(t: stop_time):
    show(stop_cap(t, 0) == 0)
    match t:
        case stop_time.never:
            r: stop_cap(never, 0) == 0 = L.stop_cap_def_2
        case at(k):
            a0: stop_cap(at(k), 0) == min(k, 0) = L.stop_cap_def_1
            m0: min(k, 0) == (k if k <= 0 else 0) = L.min_def
            if k <= 0:
                c: k <= 0
                e: k == 0 = linarith(c)
                x0: min(k, 0) == k = by(L.if_P1(c), m0)
                x: min(k, 0) == 0 = by(auto, x0, e)
            else:
                c: ~(k <= 0)
                x: min(k, 0) == 0 = by(L.if_not_P1(c), m0)
            r: stop_cap(at(k), 0) == 0 = by(auto, a0, x)

@theorem(theory='stopping_times')
def stop_cap_at_least(t: stop_time, n: nat):
    h = given(~stop_le(t, at(n)))
    show(stop_cap(t, n) == n)
    match t:
        case stop_time.never:
            r: stop_cap(never, n) == n = L.stop_cap_def_2
        case at(k):
            le: stop_le(at(k), at(n)) == (k <= n) = L.stop_le_at
            c: ~(k <= n) = by(auto, le, h)
            a0: stop_cap(at(k), n) == min(k, n) = L.stop_cap_def_1
            m0: min(k, n) == (k if k <= n else n) = L.min_def
            x0: min(k, n) == n = by(L.if_not_P1(c), m0)
            r: stop_cap(at(k), n) == n = by(auto, a0, x0)

@theorem(theory='stopping_times')
def stop_stopped_transform(T: Fn[a, stop_time], V: Fn[nat, a, real], X: Fn[nat, a, real], n: nat, w: a):
    "The stopped process is the transform by the factors ``1`` before ``T`` and ``0`` after it."
    h0, hs = given(all(V(0, v) == 1 for v in a),
                   all(all(V(Suc(k), v) == (0 if v in stopped_by(T, k) else 1) for v in a) for k in nat))
    show(stop_transform(V, X, n, w) == X(stop_min(T, n, w), w))
    match n:
        case 0:
            z: stop_transform(V, X, 0, w) == V(0, w) * X(0, w) = L.stop_transform_zero
            v0: V(0, w) == 1 = h0
            c: stop_cap(T(w), 0) == 0 = L.stop_cap_zero
            m: stop_min(T, 0, w) == stop_cap(T(w), 0) = L.stop_min_def
            m0: stop_min(T, 0, w) == 0 = by(auto, m, c)
            p1: V(0, w) * X(0, w) == real(1) * X(0, w) = by(v0)
            p2: real(1) * X(0, w) == X(0, w) = ring
            z0: stop_transform(V, X, 0, w) == X(0, w) = by(auto, z, p1, p2)
            r: stop_transform(V, X, 0, w) == X(stop_min(T, 0, w), w) = by(m0, z0)
        case Suc(k):
            ih: stop_transform(V, X, k, w) == X(stop_min(T, k, w), w) = stop_stopped_transform(T, V, X, k, w)
            s: stop_transform(V, X, Suc(k), w) == stop_transform(V, X, k, w) + V(Suc(k), w) * (X(Suc(k), w) - X(k, w)) = L.stop_transform_next
            vk0: V(k + 1, w) == (0 if w in stopped_by(T, k) else 1) = hs
            ns: Suc(k) == k + 1 = linarith
            vk: V(Suc(k), w) == (0 if w in stopped_by(T, k) else 1) = by(ns, vk0)
            by_: (w in stopped_by(T, k)) == stop_le(T(w), at(k)) = L.stop_by_le
            m1: stop_min(T, Suc(k), w) == stop_cap(T(w), Suc(k)) = L.stop_min_def
            m0: stop_min(T, k, w) == stop_cap(T(w), k) = L.stop_min_def
            cn: stop_cap(T(w), Suc(k)) == stop_cap(T(w), k) + (0 if stop_le(T(w), at(k)) else 1) = L.stop_cap_next
            if w in stopped_by(T, k):
                c: w in stopped_by(T, k)
                l: stop_le(T(w), at(k)) = by(by_, c)
                v0: V(Suc(k), w) == 0 = by(L.if_P1(c), vk)
                i: (nat(0) if stop_le(T(w), at(k)) else 1) == 0 = L.if_P1(l)
                e: stop_min(T, Suc(k), w) == stop_min(T, k, w) = by(auto, m1, m0, cn, i)
                p1: V(Suc(k), w) * (X(Suc(k), w) - X(k, w)) == real(0) * (X(Suc(k), w) - X(k, w)) = by(v0)
                p2: real(0) * (X(Suc(k), w) - X(k, w)) == real(0) = ring
                z: stop_transform(V, X, Suc(k), w) == stop_transform(V, X, k, w) = linarith(s, p1, p2)
                r: stop_transform(V, X, Suc(k), w) == X(stop_min(T, Suc(k), w), w) = by(auto, z, ih, e)
            else:
                c: ~(w in stopped_by(T, k))
                nl: ~stop_le(T(w), at(k)) = by(auto, by_, c)
                v1: V(Suc(k), w) == 1 = by(L.if_not_P1(c), vk)
                i: (nat(0) if stop_le(T(w), at(k)) else 1) == 1 = L.if_not_P1(nl)
                ck: stop_cap(T(w), k) == k = L.stop_cap_at_least(nl)
                ek: stop_min(T, k, w) == k = by(auto, m0, ck)
                es: stop_min(T, Suc(k), w) == Suc(k) = by(auto, m1, cn, i, ck)
                ih2: stop_transform(V, X, k, w) == X(k, w) = by(auto, ih, ek)
                p1: V(Suc(k), w) * (X(Suc(k), w) - X(k, w)) == real(1) * (X(Suc(k), w) - X(k, w)) = by(v1)
                p2: real(1) * (X(Suc(k), w) - X(k, w)) == X(Suc(k), w) - X(k, w) = ring
                z: stop_transform(V, X, Suc(k), w) == X(Suc(k), w) = linarith(s, p1, p2, ih2)
                r: stop_transform(V, X, Suc(k), w) == X(stop_min(T, Suc(k), w), w) = by(auto, z, es)

@theorem(theory='stopping_times')
def stop_unit(x: real):
    h = given((x == 0) or (x == 1))
    show(abs(x) <= 1 and 0 <= x)
    if x == 0:
        c: x == 0
        a0: abs(real(0)) == 0 = L.real_abs_0
        e: abs(x) == 0 = by(c, a0)
        p: 0 <= x = linarith(c)
        q: abs(x) <= 1 = linarith(e)
        r: abs(x) <= 1 and 0 <= x = L.conjI(q, p)
    else:
        c: ~(x == 0)
        d: x == 1 = by(auto, h, c)
        p: 0 <= x = linarith(d)
        ad: abs(x) == (x if 0 <= x else -x) = L.real_abs_def
        e: abs(x) == x = by(L.if_P1(p), ad)
        q: abs(x) <= 1 = linarith(e, d)
        r: abs(x) <= 1 and 0 <= x = L.conjI(q, p)
    return r

@theorem(theory='stopping_times')
def stop_factors(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time]):
    "The factors ``1`` before ``T`` and ``0`` after it are predictable, bounded and non-negative."
    fl, st = given(filtration(M, F), is_stopping(F, T))
    show(any(all(V(0, v) == 1 for v in a)
             and all(all(V(Suc(k), v) == (0 if v in stopped_by(T, k) else 1) for v in a) for k in nat)
             and random_var(F(0), V(0)) and all(random_var(F(k), V(Suc(k))) for k in nat)
             and all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat)
             and all(all(0 <= V(k, w) for w in a) for k in nat) for V in stprocs))

    def V(k: nat, v: a):
        return real(1) if k == 0 else (real(0) if v in stopped_by(T, k - 1) else real(1))

    for v in a:
        z: nat(0) == 0 = L.eq_refl
        e0: V(0, v) == 1 = L.if_P1(z)
    for k in nat:
        nz: ~(Suc(k) == 0) = linarith
        p: Suc(k) - 1 == k = linarith
        for v in a:
            c: V(Suc(k), v) == (real(0) if v in stopped_by(T, Suc(k) - 1) else real(1)) = L.if_not_P1(nz)
            es: V(Suc(k), v) == (real(0) if v in stopped_by(T, k) else real(1)) = by(c, p)
    for k in nat:
        for w in a:
            if k == 0:
                c: k == 0
                e: V(k, w) == 1 = L.if_P1(c)
                r: (V(k, w) == 0) or (V(k, w) == 1) = auto
            else:
                c: ~(k == 0)
                e1: V(k, w) == (real(0) if w in stopped_by(T, k - 1) else real(1)) = L.if_not_P1(c)
                if w in stopped_by(T, k - 1):
                    i: w in stopped_by(T, k - 1)
                    x: (real(0) if w in stopped_by(T, k - 1) else real(1)) == 0 = L.if_P1(i)
                    e2: V(k, w) == 0 = by(auto, e1, x)
                    r: (V(k, w) == 0) or (V(k, w) == 1) = auto
                else:
                    i: ~(w in stopped_by(T, k - 1))
                    x: (real(0) if w in stopped_by(T, k - 1) else real(1)) == 1 = L.if_not_P1(i)
                    e2: V(k, w) == 1 = by(auto, e1, x)
                    r: (V(k, w) == 0) or (V(k, w) == 1) = auto
            d: (V(k, w) == 0) or (V(k, w) == 1) = auto
            bd: abs(V(k, w)) <= 1 and 0 <= V(k, w) = L.stop_unit(d)
            bd1: abs(V(k, w)) <= 1 = L.conjD1(bd)
            pos: 0 <= V(k, w) = L.conjD2(bd)
        bk: any(all(abs(V(k, w)) <= K for w in a) for K in real) = by(bd1, witness=real(1))
    sg0: sigma_algebra(F(0)) = L.filtration_sigma(fl)
    one0: random_var(F(0), lambda v: real(1)) = L.rv_const(sg0, c=real(1))
    for v in a:
        f: real(1) == V(0, v) = by(e0)
    r0: random_var(F(0), V(0)) = L.rv_same(one0, f)
    for k in nat:
        sg: sigma_algebra(F(k)) = L.filtration_sigma(fl)
        sb: stopped_by(T, k) in F(k) = L.stop_by_events(fl, st)
        q = L.conjD1(L.conjD2(L.sigma_algebra_def(sg)))
        cm: diff(Set[a].univ, stopped_by(T, k)) in F(k) = by(q, sb)
        rc: random_var(F(k), lambda v: real(1) if v in diff(Set[a].univ, stopped_by(T, k)) else real(0)) = L.rv_case(sg, cm, c=real(1))
        for v in a:
            m: (v in diff(Set[a].univ, stopped_by(T, k))) == ((v in Set[a].univ) and ~(v in stopped_by(T, k))) = L.member_diff
            u: v in Set[a].univ = L.member_univ
            ek: V(Suc(k), v) == (real(0) if v in stopped_by(T, k) else real(1)) = es
            if v in stopped_by(T, k):
                i: v in stopped_by(T, k)
                nd: ~(v in diff(Set[a].univ, stopped_by(T, k))) = by(auto, m, i)
                y: (real(0) if v in stopped_by(T, k) else real(1)) == 0 = L.if_P1(i)
                x1: V(Suc(k), v) == 0 = by(auto, ek, y)
                x2: (real(1) if v in diff(Set[a].univ, stopped_by(T, k)) else real(0)) == 0 = L.if_not_P1(nd)
                res: (real(1) if v in diff(Set[a].univ, stopped_by(T, k)) else real(0)) == V(Suc(k), v) = by(auto, x1, x2)
            else:
                i: ~(v in stopped_by(T, k))
                id: v in diff(Set[a].univ, stopped_by(T, k)) = by(auto, m, u, i)
                y: (real(0) if v in stopped_by(T, k) else real(1)) == 1 = L.if_not_P1(i)
                x1: V(Suc(k), v) == 1 = by(auto, ek, y)
                x2: (real(1) if v in diff(Set[a].univ, stopped_by(T, k)) else real(0)) == 1 = L.if_P1(id)
                res: (real(1) if v in diff(Set[a].univ, stopped_by(T, k)) else real(0)) == V(Suc(k), v) = by(auto, x1, x2)
            f: (real(1) if v in diff(Set[a].univ, stopped_by(T, k)) else real(0)) == V(Suc(k), v) = auto
        rs: random_var(F(k), V(Suc(k))) = L.rv_same(rc, f)
    all_: all(V(0, v) == 1 for v in a) and all(all(V(Suc(k), v) == (0 if v in stopped_by(T, k) else 1) for v in a) for k in nat) and random_var(F(0), V(0)) and all(random_var(F(k), V(Suc(k))) for k in nat) and all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat) and all(all(0 <= V(k, w) for w in a) for k in nat) = by(auto, e0, es, r0, rs, bk, pos)
    return by(all_, witness=V)

@theorem(theory='stopping_times')
def stop_martingale(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], T: Fn[a, stop_time]):
    "Theorem 4.4: a stopped martingale is a martingale."
    mg, st = given(martingale(M, P, F, X), is_stopping(F, T))
    show(martingale(M, P, F, lambda n, w: X(stop_min(T, n, w), w)))
    d = L.martingale_def(mg)
    fl: filtration(M, F) = L.conjD1(d)
    V, hv = choose(L.stop_factors(fl, st))
    v0: all(V(0, v) == 1 for v in a) = by(auto, hv)
    vs: all(all(V(Suc(k), v) == (0 if v in stopped_by(T, k) else 1) for v in a) for k in nat) = by(auto, hv)
    r0: random_var(F(0), V(0)) = by(auto, hv)
    rv: all(random_var(F(k), V(Suc(k))) for k in nat) = by(auto, hv)
    bd: all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat) = by(auto, hv)
    res: martingale(M, P, F, stop_transform(V, X)) = L.stop_transform_martingale(mg, r0, rv, bd)
    for n in nat:
        for w in a:
            e: stop_transform(V, X, n, w) == X(stop_min(T, n, w), w) = L.stop_stopped_transform(v0, vs)
        f: stop_transform(V, X, n) == (lambda w: X(stop_min(T, n, w), w)) = L.extension(e)
    g: stop_transform(V, X) == (lambda n, w: X(stop_min(T, n, w), w)) = L.extension(f)
    return by(g, res)

@theorem(theory='stopping_times')
def stop_submartingale(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], T: Fn[a, stop_time]):
    "Theorem 4.4: a stopped submartingale is a submartingale."
    mg, st = given(submartingale(M, P, F, X), is_stopping(F, T))
    show(submartingale(M, P, F, lambda n, w: X(stop_min(T, n, w), w)))
    d = L.submartingale_def(mg)
    fl: filtration(M, F) = L.conjD1(d)
    V, hv = choose(L.stop_factors(fl, st))
    v0: all(V(0, v) == 1 for v in a) = by(auto, hv)
    vs: all(all(V(Suc(k), v) == (0 if v in stopped_by(T, k) else 1) for v in a) for k in nat) = by(auto, hv)
    r0: random_var(F(0), V(0)) = by(auto, hv)
    rv: all(random_var(F(k), V(Suc(k))) for k in nat) = by(auto, hv)
    bd: all(any(all(abs(V(k, w)) <= K for w in a) for K in real) for k in nat) = by(auto, hv)
    ps: all(all(0 <= V(k, w) for w in a) for k in nat) = by(auto, hv)
    res: submartingale(M, P, F, stop_transform(V, X)) = L.stop_transform_submartingale(mg, r0, rv, bd, ps)
    for n in nat:
        for w in a:
            e: stop_transform(V, X, n, w) == X(stop_min(T, n, w), w) = L.stop_stopped_transform(v0, vs)
        f: stop_transform(V, X, n) == (lambda w: X(stop_min(T, n, w), w)) = L.extension(e)
    g: stop_transform(V, X) == (lambda n, w: X(stop_min(T, n, w), w)) = L.extension(f)
    return by(g, res)

# Optional sampling.

register_domain('stvals')(lambda _c, _e: Domain(TFun(NatType, RealType)))
register_domain('sttimes')(lambda _c, _e: Domain(TFun(TVar('a'), NatType)))

@theorem(theory='stopping_times')
def stop_fin_at(m: nat, n: nat):
    show((at(m) == at(n)) == (m == n))
    if at(m) == at(n):
        e: at(m) == at(n)
        q: m == n = L.stop_time_at_inject(e)
        r: (at(m) == at(n)) == (m == n) = by(auto, e, q)
    else:
        no: ~(at(m) == at(n))
        if m == n:
            y: m == n
            z: at(m) == at(n) = by(y)
            bad: False = by(auto, no, z)
        ne: ~(m == n) = auto
        r: (at(m) == at(n)) == (m == n) = by(auto, no, ne)
    return r

@theorem(theory='stopping_times')
def stop_fin_value(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, nat], n: nat):
    "A finite stopping time takes the value ``n`` in an event known at time ``n``."
    st = given(is_stopping(F, lambda v: at(S(v))))
    fl = given(filtration(M, F))
    show({w for w in a if S(w) == n} in F(n))
    vs: all({w for w in a if at(S(w)) == at(k)} in F(k) for k in nat) = by(L.stop_value_events(F=F, T=Fn[a, stop_time](lambda v: at(S(v)))), st)
    e: {w for w in a if at(S(w)) == at(n)} in F(n) = vs
    for w in a:
        i: (at(S(w)) == at(n)) == (S(w) == n) = L.stop_fin_at
    return L.event_same(e, i)

@theorem(theory='stopping_times')
def stop_fin_cut(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, nat], A: Set[a], n: nat):
    "An event up to a finite stopping time, cut at the value ``n``."
    fl, st, h = given(filtration(M, F), is_stopping(F, lambda v: at(S(v))), A in stopped_events(F, lambda v: at(S(v))))
    show({w for w in a if (w in A) and (S(w) == n)} in F(n))
    u: (A in F_inf(F)) and all(A & {w for w in a if at(S(w)) == at(k)} in F(k) for k in nat) = by(L.stop_events_iff(F=F, T=Fn[a, stop_time](lambda v: at(S(v))), A=A), h)
    c: all(A & {w for w in a if at(S(w)) == at(k)} in F(k) for k in nat) = L.conjD2(u)
    e: A & {w for w in a if at(S(w)) == at(n)} in F(n) = c
    for w in a:
        m1: (w in A & {v for v in a if at(S(v)) == at(n)}) == ((w in A) and (w in {v for v in a if at(S(v)) == at(n)})) = L.member_inter_iff
        m2: (w in {v for v in a if at(S(v)) == at(n)}) == (at(S(w)) == at(n)) = L.member_collect
        i: (at(S(w)) == at(n)) == (S(w) == n) = L.stop_fin_at
        m: (w in A & {v for v in a if at(S(v)) == at(n)}) == ((w in A) and (S(w) == n)) = by(auto, m1, m2, i)
    return L.event_same(L.event_member(e), m)

@theorem(theory='stopping_times')
def stop_value_rv(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], S: Fn[a, nat], X: Fn[nat, a, real]):
    "Theorem 4.1: the value at a finite stopping time is known at that time."
    fl, st, rx = given(filtration(M, F), is_stopping(F, lambda v: at(S(v))), all(random_var(F(n), X(n)) for n in nat))
    show(random_var(stopped_events(F, lambda v: at(S(v))), lambda w: X(S(w), w)))
    for c in real:
        for n in nat:
            sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
            e1: {w for w in a if S(w) == n} in F(n) = L.stop_fin_value(st, fl)
            rn: random_var(F(n), X(n)) = rx
            e2: {w for w in a if X(n, w) <= c} in F(n) = L.rv_le(rn, c=c)
            e: {w for w in a if (S(w) == n) and (X(n, w) <= c)} in F(n) = L.event_and(sg, e1, e2)
            inf: {w for w in a if (S(w) == n) and (X(n, w) <= c)} in F_inf(F) = L.stop_F_inf_member(e)
        sgi: sigma_algebra(F_inf(F)) = L.stop_F_inf_sigma
        u: {w for w in a if any((S(w) == n) and (X(n, w) <= c) for n in nat)} in F_inf(F) = L.event_ex(sgi, inf)
        for w in a:
            m0: (w in {v for v in a if X(S(v), v) <= c}) == (X(S(w), w) <= c) = L.member_collect
            if X(S(w), w) <= c:
                y: X(S(w), w) <= c
                one: (S(w) == S(w)) and (X(S(w), w) <= c) = auto
                ex: any((S(w) == n) and (X(n, w) <= c) for n in nat) = by(one, witness=S(w))
                q: (w in {v for v in a if X(S(v), v) <= c}) == any((S(w) == n) and (X(n, w) <= c) for n in nat) = by(auto, m0, y, ex)
            else:
                no: ~(X(S(w), w) <= c)
                if any((S(w) == n) and (X(n, w) <= c) for n in nat):
                    ex: any((S(w) == n) and (X(n, w) <= c) for n in nat)
                    k, hk = choose(ex)
                    k1: S(w) == k = L.conjD1(hk)
                    k2: X(k, w) <= c = L.conjD2(hk)
                    k3: X(S(w), w) <= c = by(k1, k2)
                    bad: False = by(auto, no, k3)
                ne: ~any((S(w) == n) and (X(n, w) <= c) for n in nat) = auto
                q: (w in {v for v in a if X(S(v), v) <= c}) == any((S(w) == n) and (X(n, w) <= c) for n in nat) = by(auto, m0, no, ne)
        inf2: {w for w in a if X(S(w), w) <= c} in F_inf(F) = L.stop_event(u, q)
        for n in nat:
            e1: {w for w in a if (S(w) == n) and (X(n, w) <= c)} in F(n) = e
            for w in a:
                m1: (w in {v for v in a if X(S(v), v) <= c} & {v for v in a if at(S(v)) == at(n)}) == ((w in {v for v in a if X(S(v), v) <= c}) and (w in {v for v in a if at(S(v)) == at(n)})) = L.member_inter_iff
                m2: (w in {v for v in a if at(S(v)) == at(n)}) == (at(S(w)) == at(n)) = L.member_collect
                m3: (w in {v for v in a if X(S(v), v) <= c}) == (X(S(w), w) <= c) = L.member_collect
                i: (at(S(w)) == at(n)) == (S(w) == n) = L.stop_fin_at
                if S(w) == n:
                    y: S(w) == n
                    z: (X(S(w), w) <= c) == (X(n, w) <= c) = by(y)
                    q: (w in {v for v in a if X(S(v), v) <= c} & {v for v in a if at(S(v)) == at(n)}) == ((S(w) == n) and (X(n, w) <= c)) = by(auto, m1, m2, m3, i, y, z)
                else:
                    no: ~(S(w) == n)
                    q: (w in {v for v in a if X(S(v), v) <= c} & {v for v in a if at(S(v)) == at(n)}) == ((S(w) == n) and (X(n, w) <= c)) = by(auto, m1, m2, i, no)
            cut: {w for w in a if X(S(w), w) <= c} & {w for w in a if at(S(w)) == at(n)} in F(n) = L.stop_event(e1, q)
        both: ({w for w in a if X(S(w), w) <= c} in F_inf(F)) and all({w for w in a if X(S(w), w) <= c} & {w for w in a if at(S(w)) == at(n)} in F(n) for n in nat) = by(auto, inf2, cut)
        r: {w for w in a if X(S(w), w) <= c} in stopped_events(F, lambda v: at(S(v))) = by(L.stop_events_iff(F=F, T=Fn[a, stop_time](lambda v: at(S(v))), A={w for w in a if X(S(w), w) <= c}), both)
    return by(L.random_var_def, r)

@theorem(theory='stopping_times')
def stop_events_in_space(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time]):
    "The events up to a time are events."
    fl = given(filtration(M, F))
    show(all(implies(A in stopped_events(F, T), A in M) for A in stsets))
    for A in stsets:
        if A in stopped_events(F, T):
            h: A in stopped_events(F, T)
            u: (A in F_inf(F)) and all(A & {w for w in a if T(w) == at(k)} in F(k) for k in nat) = by(L.stop_events_iff(F=F, T=T, A=A), h)
            i: A in F_inf(F) = L.conjD1(u)
            am: A in M = L.stop_F_inf_events(fl, i)
        r: implies(A in stopped_events(F, T), A in M) = auto
    return r

@theorem(theory='stopping_times')
def stop_fin_psum(k: nat, f: Fn[nat, real], m: nat):
    "Only the term at ``k`` of the sum is nonzero."
    show(psum(lambda i: f(i) if k == i else 0, m) == (f(k) if k < m else 0))
    match m:
        case 0:
            z: psum(lambda i: f(i) if k == i else 0, 0) == 0 = L.psum_def_1
            no: ~(k < 0) = linarith
            r: (f(k) if k < 0 else 0) == 0 = by(L.if_not_P1(no))
            res: psum(lambda i: f(i) if k == i else 0, 0) == (f(k) if k < 0 else 0) = by(auto, z, r)
            return res
        case Suc(j):
            ih: psum(lambda i: f(i) if k == i else 0, j) == (f(k) if k < j else 0) = stop_fin_psum(k, f, j)
            s: psum(lambda i: f(i) if k == i else 0, Suc(j)) == psum(lambda i: f(i) if k == i else 0, j) + (f(j) if k == j else 0) = L.psum_def_2
            if k == j:
                e: k == j
                e2: k == j
                n1: ~(k < j) = linarith(e)
                y: k < Suc(j) = linarith(e2)
                a1: (f(k) if k < j else 0) == 0 = by(L.if_not_P1(n1))
                a2: (f(j) if k == j else 0) == f(j) = by(L.if_P1(e))
                a3: (f(k) if k < Suc(j) else 0) == f(k) = by(L.if_P1(y))
                a4: f(j) == f(k) = by(e)
                v: psum(lambda i: f(i) if k == i else 0, Suc(j)) == (f(k) if k < Suc(j) else 0) = by(auto, s, ih, a1, a2, a3, a4)
            else:
                ne: ~(k == j)
                a2: (f(j) if k == j else 0) == 0 = by(L.if_not_P1(ne))
                if k < j:
                    lt: k < j
                    y: k < Suc(j) = linarith(lt)
                    a1: (f(k) if k < j else 0) == f(k) = by(L.if_P1(lt))
                    a3: (f(k) if k < Suc(j) else 0) == f(k) = by(L.if_P1(y))
                    v: psum(lambda i: f(i) if k == i else 0, Suc(j)) == (f(k) if k < Suc(j) else 0) = by(auto, s, ih, a1, a2, a3)
                else:
                    nl: ~(k < j)
                    y: ~(k < Suc(j)) = linarith(nl, ne)
                    a1: (f(k) if k < j else 0) == 0 = by(L.if_not_P1(nl))
                    a3: (f(k) if k < Suc(j) else 0) == 0 = by(L.if_not_P1(y))
                    v: psum(lambda i: f(i) if k == i else 0, Suc(j)) == (f(k) if k < Suc(j) else 0) = by(auto, s, ih, a1, a2, a3)
                v: psum(lambda i: f(i) if k == i else 0, Suc(j)) == (f(k) if k < Suc(j) else 0) = auto
            v: psum(lambda i: f(i) if k == i else 0, Suc(j)) == (f(k) if k < Suc(j) else 0) = auto
            n1: Suc(j) == j + 1 = linarith
            return by(n1, v)

@theorem(theory='stopping_times')
def stop_fin_limit(k: nat, f: Fn[nat, real]):
    "The sums of the single term at ``k`` tend to it."
    show(seq_lim(lambda m: psum(lambda i: f(i) if k == i else 0, m), f(k)))
    for m in nat:
        if Suc(k) <= m:
            le: Suc(k) <= m
            y: k < m = linarith(le)
            s: psum(lambda i: f(i) if k == i else 0, m) == (f(k) if k < m else 0) = L.stop_fin_psum
            a1: (f(k) if k < m else 0) == f(k) = by(L.if_P1(y))
            v: psum(lambda i: f(i) if k == i else 0, m) == f(k) = by(auto, s, a1)
        r: implies(Suc(k) <= m, psum(lambda i: f(i) if k == i else 0, m) == f(k)) = auto
    return L.seq_lim_eventually(r)

@theorem(theory='stopping_times')
def stop_abs_expect(M: Set[Set[a]], P: "'a set ⇒ real", X: Fn[a, real], p: real):
    h = given(has_expect(M, P, X, p))
    show(any(has_expect(M, P, lambda w: abs(X(w)), r) for r in real))
    u: has_lebesgue_integral(M, P, X, p) and (Set[a].univ in M) and (P(Set[a].univ) == 1) = by(L.has_expect_lebesgue(M=M, P=P, X=X, r=p), h)
    hl: has_lebesgue_integral(M, P, X, p) = L.conjD1(u)
    um: Set[a].univ in M = L.conjD1(L.conjD2(u))
    one: P(Set[a].univ) == 1 = L.conjD2(L.conjD2(u))
    e: any(has_lebesgue_integral(M, P, lambda w: abs(X(w)), s) and (abs(p) <= s) for s in real) = L.lebesgue_integral_abs(hl)
    s, hs = choose(e)
    hs1: has_lebesgue_integral(M, P, lambda w: abs(X(w)), s) = L.conjD1(hs)
    all3: has_lebesgue_integral(M, P, lambda w: abs(X(w)), s) and (Set[a].univ in M) and (P(Set[a].univ) == 1) = by(auto, hs1, um, one)
    r: has_expect(M, P, lambda w: abs(X(w)), s) = by(L.has_expect_lebesgue(M=M, P=P, X=lambda w: abs(X(w)), r=s), all3)
    return by(r, witness=s)

@theorem(theory='stopping_times')
def stop_cond_restrict(M: Set[Set[a]], P: "'a set ⇒ real", G: Set[Set[a]], X: Fn[a, real], Y: Fn[a, real], A: Set[a], r: real):
    "A conditional expectation has the same integral over an event of the small sigma-algebra."
    c, pf, g, h = given(has_cond_expect(M, M, P, G, X, Y), prob_space(M, P), A in G, has_expect(M, P, lambda w: X(w) if w in A else 0, r))
    show(has_expect(M, P, lambda w: Y(w) if w in A else 0, r))
    um: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(L.prob_space_sigma(pf)))
    one: P(Set[a].univ) == 1 = L.stop_univ(pf)
    u: has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r) and (Set[a].univ in M) and (P(Set[a].univ) == 1) = by(L.has_expect_lebesgue(M=M, P=P, X=lambda w: X(w) if w in A else 0, r=r), h)
    hl: has_lebesgue_integral(M, P, lambda w: X(w) if w in A else 0, r) = L.conjD1(u)
    p = L.cond_expect_parts(c)
    pr: all(all(implies(B in G, implies(has_lebesgue_integral(M, P, lambda w: X(w) if w in B else 0, s), has_lebesgue_integral(M, P, lambda w: Y(w) if w in B else 0, s))) for s in real) for B in stsets) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(L.conjD2(p)))))
    y: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r) = by(auto, pr, g, hl)
    all3: has_lebesgue_integral(M, P, lambda w: Y(w) if w in A else 0, r) and (Set[a].univ in M) and (P(Set[a].univ) == 1) = by(auto, y, um, one)
    return by(L.has_expect_lebesgue(M=M, P=P, X=lambda w: Y(w) if w in A else 0, r=r), all3)

@theorem(theory='stopping_times')
def stop_expect_ae_le(M: Set[Set[a]], P: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], N: Set[a], p: real, q: real):
    "Expectation is monotone for an inequality that holds outside a null set."
    hx, hy, nm, nz, le = given(has_expect(M, P, X, p), has_expect(M, P, Y, q), N in M, P(N) == 0, all(implies(~(w in N), X(w) <= Y(w)) for w in a))
    show(p <= q)
    pf: prob_space(M, P) = L.expect_space(hx)
    sg: sigma_algebra(M) = L.prob_space_sigma(pf)
    rx: random_var(M, X) = L.expect_rv(hx)
    ry: random_var(M, Y) = L.expect_rv(hy)
    e: {w for w in a if X(w) <= Y(w)} in M = L.event_rv_le(sg, rx, ry)
    ne: {w for w in a if ~(X(w) <= Y(w))} in M = L.event_not(sg, e)
    for w in a:
        m1: (w in {v for v in a if ~(X(v) <= Y(v))}) == (~(X(w) <= Y(w))) = L.member_collect
        if w in {v for v in a if ~(X(v) <= Y(v))}:
            h: w in {v for v in a if ~(X(v) <= Y(v))}
            bad: ~(X(w) <= Y(w)) = by(auto, m1, h)
            if ~(w in N):
                out: ~(w in N)
                good: X(w) <= Y(w) = by(auto, le, out)
                f: False = by(auto, good, bad)
            inn: w in N = auto
        sub: implies(w in {v for v in a if ~(X(v) <= Y(v))}, w in N) = auto
    z: P({w for w in a if ~(X(w) <= Y(w))}) == 0 = L.prob_null_below(pf, ne, nm, nz, sub)
    c: P({w for w in a if ~(X(w) <= Y(w))}) == 1 - P({w for w in a if X(w) <= Y(w)}) = L.prob_one_not(pf, e)
    one: P({w for w in a if X(w) <= Y(w)}) == 1 = linarith(z, c)
    mn: random_var(M, lambda w: min(X(w), Y(w))) = L.rv_min(sg, rx, ry)
    for w in a:
        d: min(X(w), Y(w)) == (X(w) if X(w) <= Y(w) else Y(w)) = L.real_min_def
        if X(w) <= Y(w):
            t: X(w) <= Y(w)
            d1: min(X(w), Y(w)) == X(w) = by(L.if_P1(t), d)
            i: (X(w) == min(X(w), Y(w))) == (X(w) <= Y(w)) = by(auto, d1, t)
        else:
            f: ~(X(w) <= Y(w))
            d2: min(X(w), Y(w)) == Y(w) = by(L.if_not_P1(f), d)
            ne2: ~(X(w) == Y(w)) = linarith(f)
            i: (X(w) == min(X(w), Y(w))) == (X(w) <= Y(w)) = by(auto, d2, f, ne2)
        same: (X(w) <= Y(w)) == (X(w) == min(X(w), Y(w))) = by(auto, i)
    s1: {w for w in a if X(w) == min(X(w), Y(w))} in M = L.event_same(e, same)
    for w in a:
        m1: (w in {v for v in a if X(v) <= Y(v)}) == (X(w) <= Y(w)) = L.member_collect
        m2: (w in {v for v in a if X(v) == min(X(v), Y(v))}) == (X(w) == min(X(w), Y(w))) = L.member_collect
        both: (w in {v for v in a if X(v) == min(X(v), Y(v))}) == (w in {v for v in a if X(v) <= Y(v)}) = by(auto, m1, m2, same)
    pe: P({w for w in a if X(w) == min(X(w), Y(w))}) == P({w for w in a if X(w) <= Y(w)}) = L.prob_same(both)
    pone: P({w for w in a if X(w) == min(X(w), Y(w))}) == 1 = by(auto, pe, one)
    hm: has_expect(M, P, lambda w: min(X(w), Y(w)), p) = L.expect_ae_same(hx, mn, pone)
    for w in a:
        d: min(X(w), Y(w)) == (X(w) if X(w) <= Y(w) else Y(w)) = L.real_min_def
        if X(w) <= Y(w):
            t: X(w) <= Y(w)
            d1: min(X(w), Y(w)) == X(w) = by(L.if_P1(t), d)
            below: min(X(w), Y(w)) <= Y(w) = by(auto, d1, t)
        else:
            f: ~(X(w) <= Y(w))
            d2: min(X(w), Y(w)) == Y(w) = by(L.if_not_P1(f), d)
            below: min(X(w), Y(w)) <= Y(w) = linarith(d2)
    return L.expect_mono(hm, hy, below)

@theorem(theory='stopping_times')
def stop_closed_integrable(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Z: Fn[a, real], S: Fn[a, nat], z: real):
    "Theorem 4.1: the value of a closed martingale at a finite stopping time is integrable."
    fl, st, hz, ce = given(filtration(M, F), is_stopping(F, lambda v: at(S(v))), has_expect(M, P, Z, z),
                           all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat))
    show(any(has_expect(M, P, lambda w: X(S(w), w), r) for r in real))
    pf: prob_space(M, P) = L.expect_space(hz)
    sg: sigma_algebra(M) = L.prob_space_sigma(pf)
    ex: any(has_expect(M, P, lambda w: abs(Z(w)), t) for t in real) = L.stop_abs_expect(hz)
    t, ht = choose(ex)
    cm: any(martingale(M, P, F, W) and all(has_cond_expect(M, M, P, F(n), lambda w: abs(Z(w)), W(n)) for n in nat) for W in stprocs) = L.cond_expect_martingale_exists(ht, fl)
    W, hW = choose(cm)
    cw: all(has_cond_expect(M, M, P, F(n), lambda w: abs(Z(w)), W(n)) for n in nat) = L.conjD2(hW)
    for n in nat:
        sm: all(implies(A in F(n), A in M) for A in stsets) = L.stop_events_in(fl)
        en: {w for w in a if S(w) == n} in F(n) = L.stop_fin_value(st, fl)
        em: {w for w in a if S(w) == n} in M = by(auto, sm, en)
        cx: has_cond_expect(M, M, P, F(n), Z, X(n)) = ce
        cwn: has_cond_expect(M, M, P, F(n), lambda w: abs(Z(w)), W(n)) = cw
        parts = L.stop_cond_parts(cx)
        xi: any(has_integral_on(M, M, P, X(n), r) for r in real) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(parts))))
        r0, h0 = choose(xi)
        xe0: has_integral_on(M, M, P, X(n), r0) and (P(Set[a].univ) == 1) = by(auto, h0, L.stop_univ(pf))
        xe: has_expect(M, P, X(n), r0) = by(L.has_expect_integral_on(M=M, P=P, X=X(n), r=r0), xe0)
        ax: any(has_expect(M, P, lambda w: abs(X(n, w)), r) for r in real) = L.stop_abs_expect(xe)
        r1, h1 = choose(ax)
        g0: any(has_expect(M, P, lambda w: abs(X(n, w)) if w in {v for v in a if S(v) == n} else 0, r) for r in real) = L.expect_restrict(h1, em)
        r2, h2 = choose(g0)
        for w in a:
            m1: (w in {v for v in a if S(v) == n}) == (S(w) == n) = L.member_collect
            s: (abs(X(n, w)) if w in {v for v in a if S(v) == n} else 0) == (abs(X(n, w)) if S(w) == n else 0) = by(auto, m1)
        g1: has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, r2) = L.expect_same(h2, s, p=r2, q=r2)
        k0: any(has_expect(M, P, lambda w: abs(Z(w)) if w in {v for v in a if S(v) == n} else 0, r) for r in real) = L.expect_restrict(ht, em)
        q, hq = choose(k0)
        aw: has_expect(M, P, lambda w: W(n, w) if w in {v for v in a if S(v) == n} else 0, q) = L.stop_cond_restrict(cwn, pf, en, hq)
        for w in a:
            m2: (w in {v for v in a if S(v) == n}) == (S(w) == n) = L.member_collect
            t1: (W(n, w) if w in {v for v in a if S(v) == n} else 0) == (W(n, w) if S(w) == n else 0) = by(auto, m2)
            t2: (abs(Z(w)) if w in {v for v in a if S(v) == n} else 0) == (abs(Z(w)) if S(w) == n else 0) = by(auto, m2)
        g2: has_expect(M, P, lambda w: W(n, w) if S(w) == n else 0, q) = L.expect_same(aw, t1, p=q, q=q)
        g3: has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, q) = L.expect_same(hq, t2, p=q, q=q)
        nl: any(N in F(n) and N in M and P(N) == 0 and all(implies(~(w in N), abs(X(n, w)) <= W(n, w)) for w in a) for N in stsets) = L.cond_expect_abs(cx, cwn)
        N, hN = choose(nl)
        nm: N in M = L.conjD1(L.conjD2(hN))
        nz: P(N) == 0 = L.conjD1(L.conjD2(L.conjD2(hN)))
        nle: all(implies(~(w in N), abs(X(n, w)) <= W(n, w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(hN)))
        for w in a:
            if ~(w in N):
                out: ~(w in N)
                b: abs(X(n, w)) <= W(n, w) = by(auto, nle, out)
                if S(w) == n:
                    y: S(w) == n
                    l1: (abs(X(n, w)) if S(w) == n else 0) == abs(X(n, w)) = by(L.if_P1(y))
                    l2: (W(n, w) if S(w) == n else 0) == W(n, w) = by(L.if_P1(y))
                    le1: (abs(X(n, w)) if S(w) == n else 0) <= (W(n, w) if S(w) == n else 0) = by(auto, l1, l2, b)
                else:
                    no: ~(S(w) == n)
                    l1: (abs(X(n, w)) if S(w) == n else 0) == 0 = by(L.if_not_P1(no))
                    l2: (W(n, w) if S(w) == n else 0) == 0 = by(L.if_not_P1(no))
                    le1: (abs(X(n, w)) if S(w) == n else 0) <= (W(n, w) if S(w) == n else 0) = by(auto, l1, l2)
                le1: (abs(X(n, w)) if S(w) == n else 0) <= (W(n, w) if S(w) == n else 0) = auto
            low: implies(~(w in N), (abs(X(n, w)) if S(w) == n else 0) <= (W(n, w) if S(w) == n else 0)) = auto
        le2: r2 <= q = L.stop_expect_ae_le(g1, g2, nm, nz, low)
        for w in a:
            ab: 0 <= abs(X(n, w)) = linarith
            if S(w) == n:
                y: S(w) == n
                l1: (abs(X(n, w)) if S(w) == n else 0) == abs(X(n, w)) = by(L.if_P1(y))
                pos: 0 <= (abs(X(n, w)) if S(w) == n else 0) = by(auto, l1, ab)
            else:
                no: ~(S(w) == n)
                l1: (abs(X(n, w)) if S(w) == n else 0) == 0 = by(L.if_not_P1(no))
                pos: 0 <= (abs(X(n, w)) if S(w) == n else 0) = by(auto, l1)
        r2p: 0 <= r2 = L.expect_nonneg(g1, pos)
        both: has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, r2) and (0 <= r2) and has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, q) and (r2 <= q) = by(auto, g1, r2p, g3, le2)
        in1: has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, q) and (r2 <= q) = by(auto, g3, le2)
        ex1: any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (r2 <= e) for e in real) = by(in1, witness=q)
        in2: has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, r2) and (0 <= r2) and any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (r2 <= e) for e in real) = by(auto, g1, r2p, ex1)
        oneb: any(has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, r) and (0 <= r) and any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (r <= e) for e in real) for r in real) = by(in2, witness=r2)
    every: all(any(has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, r) and (0 <= r) and any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (r <= e) for e in real) for r in real) for n in nat) = oneb
    s1: any(all(has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, p(n)) and (0 <= p(n)) and any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (p(n) <= e) for e in real) for n in nat) for p in stvals) = by(L.skolem_thm, every)
    p, hp = choose(s1)
    for n in nat:
        d1: has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, p(n)) and (0 <= p(n)) and any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (p(n) <= e) for e in real) = hp
        d2: any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (p(n) <= e) for e in real) = L.conjD2(L.conjD2(d1))
    s2: any(all(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e(n)) and (p(n) <= e(n)) for n in nat) for e in stvals) = by(L.skolem_thm, d2)
    e, he = choose(s2)
    for n in nat:
        c1: has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, p(n)) and (0 <= p(n)) and any(has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e) and (p(n) <= e) for e in real) = hp
        gx: has_expect(M, P, lambda w: abs(X(n, w)) if S(w) == n else 0, p(n)) = L.conjD1(c1)
        p0: 0 <= p(n) = L.conjD1(L.conjD2(c1))
        c2: has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e(n)) and (p(n) <= e(n)) = he
        gz: has_expect(M, P, lambda w: abs(Z(w)) if S(w) == n else 0, e(n)) = L.conjD1(c2)
        pe: p(n) <= e(n) = L.conjD2(c2)
    for m in nat:
        ux: has_expect(M, P, lambda w: psum(lambda i: abs(X(i, w)) if S(w) == i else 0, m), psum(p, m)) = L.expect_psum(pf, gx, X=lambda i: lambda w: abs(X(i, w)) if S(w) == i else 0, p=p, n=m)
        uz: has_expect(M, P, lambda w: psum(lambda i: abs(Z(w)) if S(w) == i else 0, m), psum(e, m)) = L.expect_psum(pf, gz, X=lambda i: lambda w: abs(Z(w)) if S(w) == i else 0, p=e, n=m)
        for w in a:
            f: psum(lambda i: abs(Z(w)) if S(w) == i else 0, m) == (abs(Z(w)) if S(w) < m else 0) = L.stop_fin_psum(k=S(w), f=lambda i: abs(Z(w)), m=m)
            az: 0 <= abs(Z(w)) = linarith
            if S(w) < m:
                y: S(w) < m
                l1: (abs(Z(w)) if S(w) < m else 0) == abs(Z(w)) = by(L.if_P1(y))
                b: psum(lambda i: abs(Z(w)) if S(w) == i else 0, m) <= abs(Z(w)) = by(auto, f, l1)
            else:
                no: ~(S(w) < m)
                l1: (abs(Z(w)) if S(w) < m else 0) == 0 = by(L.if_not_P1(no))
                b: psum(lambda i: abs(Z(w)) if S(w) == i else 0, m) <= abs(Z(w)) = by(auto, f, l1, az)
        m1: psum(e, m) <= t = L.expect_mono(uz, ht, b)
        m2: psum(p, m) <= psum(e, m) = L.psum_mono(pe)
        bound: psum(p, m) <= t = linarith(m1, m2)
    for m in nat:
        st1: psum(p, Suc(m)) == psum(p, m) + p(m) = L.psum_def_2
        pm: 0 <= p(m) = p0
        up: psum(p, m) <= psum(p, Suc(m)) = linarith(st1, pm)
    l0: any(seq_lim(lambda m: psum(p, m), l) and (l <= t) for l in real) = L.seq_lim_increasing(up, bound, u=lambda m: psum(p, m), b=t)
    l, hl = choose(l0)
    lim: seq_lim(lambda m: psum(p, m), l) = L.conjD1(hl)
    for m in nat:
        all_u: has_expect(M, P, lambda w: psum(lambda i: abs(X(i, w)) if S(w) == i else 0, m), psum(p, m)) = L.expect_psum(pf, gx, X=lambda i: lambda w: abs(X(i, w)) if S(w) == i else 0, p=p, n=m)
    for m in nat:
        for w in a:
            s: psum(lambda i: abs(X(i, w)) if S(w) == i else 0, Suc(m)) == psum(lambda i: abs(X(i, w)) if S(w) == i else 0, m) + (abs(X(m, w)) if S(w) == m else 0) = L.psum_def_2
            ab: 0 <= abs(X(m, w)) = linarith
            if S(w) == m:
                y: S(w) == m
                l1: (abs(X(m, w)) if S(w) == m else 0) == abs(X(m, w)) = by(L.if_P1(y))
                pos: 0 <= (abs(X(m, w)) if S(w) == m else 0) = by(auto, l1, ab)
            else:
                no: ~(S(w) == m)
                l1: (abs(X(m, w)) if S(w) == m else 0) == 0 = by(L.if_not_P1(no))
                pos: 0 <= (abs(X(m, w)) if S(w) == m else 0) = by(auto, l1)
            inc: psum(lambda i: abs(X(i, w)) if S(w) == i else 0, m) <= psum(lambda i: abs(X(i, w)) if S(w) == i else 0, Suc(m)) = linarith(s, pos)
    for w in a:
        lw: seq_lim(lambda m: psum(lambda i: abs(X(i, w)) if S(w) == i else 0, m), abs(X(S(w), w))) = L.stop_fin_limit(k=S(w), f=lambda i: abs(X(i, w)))
    mono: has_expect(M, P, lambda w: abs(X(S(w), w)), l) = L.expect_monotone(all_u, inc, lw, lim, M=M, P=P, X=lambda m: lambda w: psum(lambda i: abs(X(i, w)) if S(w) == i else 0, m), Y=lambda w: abs(X(S(w), w)), p=lambda m: psum(p, m), m=l)
    for n in nat:
        cx: has_cond_expect(M, M, P, F(n), Z, X(n)) = ce
        parts = L.stop_cond_parts(cx)
        rvn: random_var(F(n), X(n)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(parts))))
    rg: random_var(stopped_events(F, lambda v: at(S(v))), lambda w: X(S(w), w)) = L.stop_value_rv(fl, st, rvn)
    subm: all(implies(A in stopped_events(F, lambda v: at(S(v))), A in M) for A in stsets) = L.stop_events_in_space(fl)
    rm: random_var(M, lambda w: X(S(w), w)) = L.cond_rv_larger(rg, subm)
    for w in a:
        self: abs(X(S(w), w)) <= abs(X(S(w), w)) = linarith
        bnd: -abs(X(S(w), w)) <= X(S(w), w) and X(S(w), w) <= abs(X(S(w), w)) = L.real_abs_bounds(self)
        lo: -abs(X(S(w), w)) <= X(S(w), w) = L.conjD1(bnd)
        hi: X(S(w), w) <= abs(X(S(w), w)) = L.conjD2(bnd)
    return L.expect_dominated(rm, mono, lo, hi)

@theorem(theory='stopping_times')
def stop_abs_zero():
    show(abs(real(0)) == 0)
    le: real(0) <= real(0) = linarith
    d: abs(real(0)) == (real(0) if 0 <= real(0) else -real(0)) = L.real_abs_def
    r: (real(0) if 0 <= real(0) else -real(0)) == real(0) = by(L.if_P1(le))
    return by(auto, d, r)

@theorem(theory='stopping_times')
def stop_optional_sampling(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], Z: Fn[a, real], S: Fn[a, nat], z: real):
    "Theorem 4.1 (Doob's optional sampling theorem)."
    fl, st, hz, ce = given(filtration(M, F), is_stopping(F, lambda v: at(S(v))), has_expect(M, P, Z, z),
                           all(has_cond_expect(M, M, P, F(n), Z, X(n)) for n in nat))
    show(has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), Z, lambda w: X(S(w), w)))
    pf: prob_space(M, P) = L.expect_space(hz)
    sg: sigma_algebra(M) = L.prob_space_sigma(pf)
    ex: any(has_expect(M, P, lambda w: X(S(w), w), y) for y in real) = L.stop_closed_integrable(fl, st, hz, ce)
    y, hy = choose(ex)
    for n in nat:
        cx: has_cond_expect(M, M, P, F(n), Z, X(n)) = ce
        parts = L.stop_cond_parts(cx)
        rvn: random_var(F(n), X(n)) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(parts))))
    rg: random_var(stopped_events(F, lambda v: at(S(v))), lambda w: X(S(w), w)) = L.stop_value_rv(fl, st, rvn)
    subm: all(implies(A in stopped_events(F, lambda v: at(S(v))), A in M) for A in stsets) = L.stop_events_in_space(fl)
    sgs: sigma_algebra(stopped_events(F, lambda v: at(S(v)))) = L.stop_events_sigma(fl, st)
    ay: any(has_expect(M, P, lambda w: abs(X(S(w), w)), u) for u in real) = L.stop_abs_expect(hy)
    u0, hu = choose(ay)
    az: any(has_expect(M, P, lambda w: abs(Z(w)), u) for u in real) = L.stop_abs_expect(hz)
    v0, hv = choose(az)
    for A in stsets:
        for r in real:
            if A in stopped_events(F, lambda v: at(S(v))):
                hA: A in stopped_events(F, lambda v: at(S(v)))
                am: A in M = by(auto, subm, hA)
                if has_expect(M, P, lambda w: Z(w) if w in A else 0, r):
                    hr: has_expect(M, P, lambda w: Z(w) if w in A else 0, r)
                    for n in nat:
                        bn: {w for w in a if (w in A) and (S(w) == n)} in F(n) = L.stop_fin_cut(fl, st, hA)
                        sm: all(implies(E in F(n), E in M) for E in stsets) = L.stop_events_in(fl)
                        bm: {w for w in a if (w in A) and (S(w) == n)} in M = by(auto, sm, bn)
                        ex0: any(has_expect(M, P, lambda w: Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0, q) for q in real) = L.expect_restrict(hz, bm)
                        q, hq = choose(ex0)
                        cx: has_cond_expect(M, M, P, F(n), Z, X(n)) = ce
                        hx: has_expect(M, P, lambda w: X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0, q) = L.stop_cond_restrict(cx, pf, bn, hq)
                        for w in a:
                            m1: (w in {v for v in a if (v in A) and (S(v) == n)}) == ((w in A) and (S(w) == n)) = L.member_collect
                            if S(w) == n:
                                y1: S(w) == n
                                if w in A:
                                    i1: w in A
                                    mm: w in {v for v in a if (v in A) and (S(v) == n)} = by(auto, m1, i1, y1)
                                    a1: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == X(n, w) = by(L.if_P1(mm))
                                    a2: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == Z(w) = by(L.if_P1(mm))
                                    a3: (X(n, w) if w in A else 0) == X(n, w) = by(L.if_P1(i1))
                                    a4: (Z(w) if w in A else 0) == Z(w) = by(L.if_P1(i1))
                                    b1y: ((X(n, w) if w in A else 0) if S(w) == n else 0) == (X(n, w) if w in A else 0) = by(L.if_P1(y1))
                                    b1: (X(n, w) if w in A else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0) = by(auto, b1y)
                                    b2y: ((Z(w) if w in A else 0) if S(w) == n else 0) == (Z(w) if w in A else 0) = by(L.if_P1(y1))
                                    b2: (Z(w) if w in A else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0) = by(auto, b2y)
                                    tx0: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == (X(n, w) if w in A else 0) = by(auto, a1, a3)
                                    tx: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0) = by(auto, tx0, b1y)
                                    tz0: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == (Z(w) if w in A else 0) = by(auto, a2, a4)
                                    tz: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0) = by(auto, tz0, b2y)
                                    pr: ((X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0)) and ((Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0)) = by(auto, tx, tz)
                                else:
                                    o1: ~(w in A)
                                    no: ~(w in {v for v in a if (v in A) and (S(v) == n)}) = by(auto, m1, o1)
                                    a1: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == 0 = by(L.if_not_P1(no))
                                    a2: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == 0 = by(L.if_not_P1(no))
                                    a3: (X(n, w) if w in A else 0) == 0 = by(L.if_not_P1(o1))
                                    a4: (Z(w) if w in A else 0) == 0 = by(L.if_not_P1(o1))
                                    b1y: ((X(n, w) if w in A else 0) if S(w) == n else 0) == (X(n, w) if w in A else 0) = by(L.if_P1(y1))
                                    b1: (X(n, w) if w in A else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0) = by(auto, b1y)
                                    b2y: ((Z(w) if w in A else 0) if S(w) == n else 0) == (Z(w) if w in A else 0) = by(L.if_P1(y1))
                                    b2: (Z(w) if w in A else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0) = by(auto, b2y)
                                    tx0: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == (X(n, w) if w in A else 0) = by(auto, a1, a3)
                                    tx: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0) = by(auto, tx0, b1y)
                                    tz0: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == (Z(w) if w in A else 0) = by(auto, a2, a4)
                                    tz: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0) = by(auto, tz0, b2y)
                                    pr: ((X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0)) and ((Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0)) = by(auto, tx, tz)
                                pr: ((X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0)) and ((Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0)) = auto
                            else:
                                no1: ~(S(w) == n)
                                no: ~(w in {v for v in a if (v in A) and (S(v) == n)}) = by(auto, m1, no1)
                                a1: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == 0 = by(L.if_not_P1(no))
                                a2: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == 0 = by(L.if_not_P1(no))
                                b1: ((X(n, w) if w in A else 0) if S(w) == n else 0) == 0 = by(L.if_not_P1(no1))
                                b2: ((Z(w) if w in A else 0) if S(w) == n else 0) == 0 = by(L.if_not_P1(no1))
                                tx: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0) = by(auto, a1, b1)
                                tz: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0) = by(auto, a2, b2)
                                pr: ((X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0)) and ((Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0)) = by(auto, tx, tz)
                        for w in a:
                            pr: ((X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0)) and ((Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0)) = auto
                            tx: (X(n, w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((X(n, w) if w in A else 0) if S(w) == n else 0) = L.conjD1(pr)
                            tz: (Z(w) if w in {v for v in a if (v in A) and (S(v) == n)} else 0) == ((Z(w) if w in A else 0) if S(w) == n else 0) = L.conjD2(pr)
                        gx: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, q) = L.expect_same(hx, tx, p=q, q=q)
                        gz: has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, q) = L.expect_same(hq, tz, p=q, q=q)
                        both: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, q) and has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, q) = by(auto, gx, gz)
                        pair: any(has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, e) and has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, e) for e in real) = by(both, witness=q)
                    every: all(any(has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, e) and has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, e) for e in real) for n in nat) = pair
                    sk: any(all(has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, q(n)) and has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, q(n)) for n in nat) for q in stvals) = by(L.skolem_thm, every)
                    q, hqq = choose(sk)
                    for n in nat:
                        c1: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, q(n)) and has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, q(n)) = hqq
                        gx: has_expect(M, P, lambda w: (X(n, w) if w in A else 0) if S(w) == n else 0, q(n)) = L.conjD1(c1)
                        gz: has_expect(M, P, lambda w: (Z(w) if w in A else 0) if S(w) == n else 0, q(n)) = L.conjD2(c1)
                    for m in nat:
                        ux: has_expect(M, P, lambda w: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m), psum(q, m)) = L.expect_psum(pf, gx, X=lambda i: lambda w: (X(i, w) if w in A else 0) if S(w) == i else 0, p=q, n=m)
                    for m in nat:
                        uz: has_expect(M, P, lambda w: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m), psum(q, m)) = L.expect_psum(pf, gz, X=lambda i: lambda w: (Z(w) if w in A else 0) if S(w) == i else 0, p=q, n=m)
                    for m in nat:
                        for w in a:
                            f: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m) == ((X(S(w), w) if w in A else 0) if S(w) < m else 0) = L.stop_fin_psum(k=S(w), f=lambda i: X(i, w) if w in A else 0, m=m)
                            absa: 0 <= abs(X(S(w), w)) = linarith
                            if (S(w) < m) and (w in A):
                                c: (S(w) < m) and (w in A)
                                c1: S(w) < m = L.conjD1(c)
                                c2: w in A = L.conjD2(c)
                                l1: ((X(S(w), w) if w in A else 0) if S(w) < m else 0) == (X(S(w), w) if w in A else 0) = by(L.if_P1(c1))
                                l2: (X(S(w), w) if w in A else 0) == X(S(w), w) = by(L.if_P1(c2))
                                l3: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m) == X(S(w), w) = by(auto, f, l1, l2)
                                bx: abs(psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m)) <= abs(X(S(w), w)) = linarith(l3)
                            else:
                                nc: ~((S(w) < m) and (w in A))
                                if S(w) < m:
                                    c1: S(w) < m
                                    o1: ~(w in A) = by(auto, nc, c1)
                                    l1: ((X(S(w), w) if w in A else 0) if S(w) < m else 0) == (X(S(w), w) if w in A else 0) = by(L.if_P1(c1))
                                    l2: (X(S(w), w) if w in A else 0) == 0 = by(L.if_not_P1(o1))
                                    l3: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m) == 0 = by(auto, f, l1, l2)
                                else:
                                    n1: ~(S(w) < m)
                                    l1: ((X(S(w), w) if w in A else 0) if S(w) < m else 0) == 0 = by(L.if_not_P1(n1))
                                    l3: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m) == 0 = by(auto, f, l1)
                                l3: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m) == 0 = auto
                                z0: abs(psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m)) == abs(real(0)) = by(l3)
                                z1: abs(real(0)) == 0 = L.stop_abs_zero
                                bx: abs(psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m)) <= abs(X(S(w), w)) = linarith(z0, z1, absa)
                            bx: abs(psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m)) <= abs(X(S(w), w)) = auto
                    for m in nat:
                        for w in a:
                            f: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m) == ((Z(w) if w in A else 0) if S(w) < m else 0) = L.stop_fin_psum(k=S(w), f=lambda i: Z(w) if w in A else 0, m=m)
                            absa: 0 <= abs(Z(w)) = linarith
                            if (S(w) < m) and (w in A):
                                c: (S(w) < m) and (w in A)
                                c1: S(w) < m = L.conjD1(c)
                                c2: w in A = L.conjD2(c)
                                l1: ((Z(w) if w in A else 0) if S(w) < m else 0) == (Z(w) if w in A else 0) = by(L.if_P1(c1))
                                l2: (Z(w) if w in A else 0) == Z(w) = by(L.if_P1(c2))
                                l3: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m) == Z(w) = by(auto, f, l1, l2)
                                bz: abs(psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m)) <= abs(Z(w)) = linarith(l3)
                            else:
                                nc: ~((S(w) < m) and (w in A))
                                if S(w) < m:
                                    c1: S(w) < m
                                    o1: ~(w in A) = by(auto, nc, c1)
                                    l1: ((Z(w) if w in A else 0) if S(w) < m else 0) == (Z(w) if w in A else 0) = by(L.if_P1(c1))
                                    l2: (Z(w) if w in A else 0) == 0 = by(L.if_not_P1(o1))
                                    l3: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m) == 0 = by(auto, f, l1, l2)
                                else:
                                    n1: ~(S(w) < m)
                                    l1: ((Z(w) if w in A else 0) if S(w) < m else 0) == 0 = by(L.if_not_P1(n1))
                                    l3: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m) == 0 = by(auto, f, l1)
                                l3: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m) == 0 = auto
                                z0: abs(psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m)) == abs(real(0)) = by(l3)
                                z1: abs(real(0)) == 0 = L.stop_abs_zero
                                bz: abs(psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m)) <= abs(Z(w)) = linarith(z0, z1, absa)
                            bz: abs(psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m)) <= abs(Z(w)) = auto
                    for w in a:
                        lx: seq_lim(lambda m: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m), X(S(w), w) if w in A else 0) = L.stop_fin_limit(k=S(w), f=lambda i: X(i, w) if w in A else 0)
                        lz: seq_lim(lambda m: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m), Z(w) if w in A else 0) = L.stop_fin_limit(k=S(w), f=lambda i: Z(w) if w in A else 0)
                    dx: any(has_expect(M, P, lambda w: X(S(w), w) if w in A else 0, v) and seq_lim(lambda m: psum(q, m), v) for v in real) = L.dominated_convergence(ux, hu, bx, lx, X=lambda m: lambda w: psum(lambda i: (X(i, w) if w in A else 0) if S(w) == i else 0, m), Y=lambda w: abs(X(S(w), w)), Z=lambda w: X(S(w), w) if w in A else 0, p=lambda m: psum(q, m), q=u0)
                    dz: any(has_expect(M, P, lambda w: Z(w) if w in A else 0, v) and seq_lim(lambda m: psum(q, m), v) for v in real) = L.dominated_convergence(uz, hv, bz, lz, X=lambda m: lambda w: psum(lambda i: (Z(w) if w in A else 0) if S(w) == i else 0, m), Y=lambda w: abs(Z(w)), Z=lambda w: Z(w) if w in A else 0, p=lambda m: psum(q, m), q=v0)
                    v1, h1 = choose(dx)
                    v2, h2 = choose(dz)
                    e1: has_expect(M, P, lambda w: X(S(w), w) if w in A else 0, v1) = L.conjD1(h1)
                    s1: seq_lim(lambda m: psum(q, m), v1) = L.conjD2(h1)
                    e2: has_expect(M, P, lambda w: Z(w) if w in A else 0, v2) = L.conjD1(h2)
                    s2: seq_lim(lambda m: psum(q, m), v2) = L.conjD2(h2)
                    vv: v1 == v2 = L.seq_lim_unique(s1, s2)
                    rr: r == v2 = L.expect_unique(hr, e2)
                    rv1: v1 == r = by(auto, vv, rr)
                    res: has_expect(M, P, lambda w: X(S(w), w) if w in A else 0, r) = by(rv1, e1)
                imp: implies(has_expect(M, P, lambda w: Z(w) if w in A else 0, r), has_expect(M, P, lambda w: X(S(w), w) if w in A else 0, r)) = auto
            both: implies(A in stopped_events(F, lambda v: at(S(v))), implies(has_expect(M, P, lambda w: Z(w) if w in A else 0, r), has_expect(M, P, lambda w: X(S(w), w) if w in A else 0, r))) = auto
    return L.cond_expect_of_expect(hz, hy, sgs, subm, rg, both)

# Bounded stopping times.

@theorem(theory='stopping_times')
def stop_bounded_integrable(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], S: Fn[a, nat], N: nat):
    "A process of integrable variables is integrable at a bounded stopping time."
    fl, st, ex, pf, bd = given(filtration(M, F), is_stopping(F, lambda v: at(S(v))), all(any(has_expect(M, P, X(n), r) for r in real) for n in nat),
                               prob_space(M, P), all(S(w) <= N for w in a))
    show(any(has_expect(M, P, lambda w: X(S(w), w), r) for r in real))
    for n in nat:
        sm: all(implies(E in F(n), E in M) for E in stsets) = L.stop_events_in(fl)
        en: {w for w in a if S(w) == n} in F(n) = L.stop_fin_value(st, fl)
        em: {w for w in a if S(w) == n} in M = by(auto, sm, en)
        xe: any(has_expect(M, P, X(n), r) for r in real) = ex
        r, hr = choose(xe)
        g0: any(has_expect(M, P, lambda w: X(n, w) if w in {v for v in a if S(v) == n} else 0, q) for q in real) = L.expect_restrict(hr, em)
        q, hq = choose(g0)
        for w in a:
            m1: (w in {v for v in a if S(v) == n}) == (S(w) == n) = L.member_collect
            s: (X(n, w) if w in {v for v in a if S(v) == n} else 0) == (X(n, w) if S(w) == n else 0) = by(auto, m1)
        g1: has_expect(M, P, lambda w: X(n, w) if S(w) == n else 0, q) = L.expect_same(hq, s, p=q, q=q)
        oneq: any(has_expect(M, P, lambda w: X(n, w) if S(w) == n else 0, e) for e in real) = by(g1, witness=q)
    every: all(any(has_expect(M, P, lambda w: X(n, w) if S(w) == n else 0, e) for e in real) for n in nat) = oneq
    sk: any(all(has_expect(M, P, lambda w: X(n, w) if S(w) == n else 0, q(n)) for n in nat) for q in stvals) = by(L.skolem_thm, every)
    q, hq = choose(sk)
    for n in nat:
        gx: has_expect(M, P, lambda w: X(n, w) if S(w) == n else 0, q(n)) = hq
    u: has_expect(M, P, lambda w: psum(lambda i: X(i, w) if S(w) == i else 0, Suc(N)), psum(q, Suc(N))) = L.expect_psum(pf, gx, X=lambda i: lambda w: X(i, w) if S(w) == i else 0, p=q, n=Suc(N))
    for w in a:
        f: psum(lambda i: X(i, w) if S(w) == i else 0, Suc(N)) == (X(S(w), w) if S(w) < Suc(N) else 0) = L.stop_fin_psum(k=S(w), f=lambda i: X(i, w), m=Suc(N))
        b: S(w) <= N = bd
        lt: S(w) < Suc(N) = linarith(b)
        l1: (X(S(w), w) if S(w) < Suc(N) else 0) == X(S(w), w) = by(L.if_P1(lt))
        v: psum(lambda i: X(i, w) if S(w) == i else 0, Suc(N)) == X(S(w), w) = by(auto, f, l1)
    res: has_expect(M, P, lambda w: X(S(w), w), psum(q, Suc(N))) = L.expect_same(u, v, p=psum(q, Suc(N)), q=psum(q, Suc(N)))
    return by(res, witness=psum(q, Suc(N)))

@theorem(theory='stopping_times')
def stop_sampling_bounded(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], S: Fn[a, nat], N: nat):
    "Corollary 4.1 a): the value at a bounded stopping time is the conditional expectation of a later value."
    mg, st, bd = given(martingale(M, P, F, X), is_stopping(F, lambda v: at(S(v))), all(S(w) <= N for w in a))
    show(has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), X(N), lambda w: X(S(w), w)))
    pf: prob_space(M, P) = L.stop_space(mg)
    d = L.martingale_def(mg)
    fl: filtration(M, F) = L.conjD1(d)
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(d))
    ix: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(d)))
    xn: any(has_expect(M, P, X(N), r) for r in real) = ix
    z, hz = choose(xn)
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        sm: all(implies(E in F(n), E in M) for E in stsets) = L.stop_events_in(fl)
        if n <= N:
            le: n <= N
            c: has_cond_expect(M, M, P, F(n), X(N), X(n)) = L.martingale_later(mg, le)
            for w in a:
                t0: (X(n, w) if n <= N else X(N, w)) == X(n, w) = by(L.if_P1(le))
                t: X(n, w) == (X(n, w) if n <= N else X(N, w)) = by(auto, t0)
                x0: X(N, w) == X(N, w) = auto
            r: has_cond_expect(M, M, P, F(n), X(N), lambda w: X(n, w) if n <= N else X(N, w)) = L.cond_expect_same(c, x0, t)
        else:
            no: ~(n <= N)
            gt: N <= n = linarith(no)
            rn: random_var(F(N), X(N)) = rx
            for E in stsets:
                if E in F(N):
                    h: E in F(N)
                    u: E in F(n) = L.filtration_later(fl, h, gt)
                up: implies(E in F(N), E in F(n)) = auto
            rr: random_var(F(n), X(N)) = L.cond_rv_larger(rn, up)
            hz0: has_integral_on(M, M, P, X(N), z) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M=M, P=P, X=X(N), r=z), hz)
            c: has_cond_expect(M, M, P, F(n), X(N), X(N)) = L.cond_expect_self(sg, sm, L.conjD1(hz0), rr)
            for w in a:
                t0: (X(n, w) if n <= N else X(N, w)) == X(N, w) = by(L.if_not_P1(no))
                t: X(N, w) == (X(n, w) if n <= N else X(N, w)) = by(auto, t0)
                x0: X(N, w) == X(N, w) = auto
            r: has_cond_expect(M, M, P, F(n), X(N), lambda w: X(n, w) if n <= N else X(N, w)) = L.cond_expect_same(c, x0, t)
    every: all(has_cond_expect(M, M, P, F(n), X(N), lambda w: X(n, w) if n <= N else X(N, w)) for n in nat) = r
    os: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), X(N), lambda w: X(S(w), w) if S(w) <= N else X(N, w)) = L.stop_optional_sampling(fl, st, hz, every, X=lambda n: lambda w: X(n, w) if n <= N else X(N, w), Z=X(N))
    for w in a:
        b: S(w) <= N = bd
        x0: X(N, w) == X(N, w) = auto
        t: (X(S(w), w) if S(w) <= N else X(N, w)) == X(S(w), w) = by(L.if_P1(b))
    return L.cond_expect_same(os, x0, t)

@theorem(theory='stopping_times')
def stop_sampling_mean(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], S: Fn[a, nat], N: nat, p: real):
    "Corollary 4.1 a): a martingale has the same expectation at a bounded stopping time and at a later time."
    mg, st, bd, h = given(martingale(M, P, F, X), is_stopping(F, lambda v: at(S(v))), all(S(w) <= N for w in a), has_expect(M, P, X(N), p))
    show(has_expect(M, P, lambda w: X(S(w), w), p))
    c: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), X(N), lambda w: X(S(w), w)) = L.stop_sampling_bounded(mg, st, bd)
    return L.cond_expect_mean(c, h)

@theorem(theory='stopping_times')
def stop_min_fin(S: Fn[a, nat], n: nat, w: a):
    show(stop_min(lambda v: at(S(v)), n, w) == (S(w) if S(w) <= n else n))
    m: stop_min(lambda v: at(S(v)), n, w) == stop_cap(at(S(w)), n) = L.stop_min_def
    c: stop_cap(at(S(w)), n) == min(S(w), n) = L.stop_cap_def_1
    d: min(S(w), n) == (S(w) if S(w) <= n else n) = L.min_def
    return by(auto, m, c, d)

@theorem(theory='stopping_times')
def stop_min_stopping(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], T: Fn[a, stop_time], n: nat):
    "``min(T, n)`` is a stopping time."
    fl, st = given(filtration(M, F), is_stopping(F, T))
    show(is_stopping(F, lambda v: at(stop_min(T, n, v))))
    cn: is_stopping(F, lambda v: at(n)) = L.stop_const(fl, t=at(n))
    fi: is_stopping(F, stop_first(T, lambda v: at(n))) = L.stop_first_stopping(fl, st, cn)
    for k in nat:
        es: all({w for w in a if stop_first(T, lambda v: at(n), w) == at(j)} in F(j) for j in nat) = by(L.stop_value_events(F=F, T=stop_first(T, lambda v: at(n))), fi)
        e: {w for w in a if stop_first(T, lambda v: at(n), w) == at(k)} in F(k) = es
        for w in a:
            d: stop_first(T, lambda v: at(n), w) == (T(w) if stop_le(T(w), at(n)) else at(n)) = by(L.stop_first_def)
            m: stop_min(T, n, w) == stop_cap(T(w), n) = L.stop_min_def
            if stop_le(T(w), at(n)):
                c: stop_le(T(w), at(n))
                e1: stop_first(T, lambda v: at(n), w) == T(w) = by(L.if_P1(c), d)
                x: any(j <= n and T(w) == at(j) for j in nat) = by(L.stop_le_by(s=T(w), n=n), c)
                j, hj = choose(x)
                jn: j <= n = L.conjD1(hj)
                tj: T(w) == at(j) = L.conjD2(hj)
                c1: stop_cap(at(j), n) == min(j, n) = L.stop_cap_def_1
                c2: min(j, n) == (j if j <= n else n) = L.min_def
                c3: min(j, n) == j = by(L.if_P1(jn), c2)
                c4: stop_min(T, n, w) == j = by(auto, m, tj, c1, c3)
                q: stop_first(T, lambda v: at(n), w) == at(stop_min(T, n, w)) = by(auto, e1, tj, c4)
            else:
                no: ~stop_le(T(w), at(n))
                e1: stop_first(T, lambda v: at(n), w) == at(n) = by(L.if_not_P1(no), d)
                c0: stop_cap(T(w), n) == n = L.stop_cap_at_least(no)
                c4: stop_min(T, n, w) == n = by(auto, m, c0)
                q: stop_first(T, lambda v: at(n), w) == at(stop_min(T, n, w)) = by(auto, e1, c4)
            q: stop_first(T, lambda v: at(n), w) == at(stop_min(T, n, w)) = auto
            same: (stop_first(T, lambda v: at(n), w) == at(k)) == (at(stop_min(T, n, w)) == at(k)) = by(q)
        r: {w for w in a if at(stop_min(T, n, w)) == at(k)} in F(k) = L.event_same(e, same)
    return by(L.stop_value_events(F=F, T=Fn[a, stop_time](lambda v: at(stop_min(T, n, v)))), r)

@theorem(theory='stopping_times')
def stop_cap_le(t: stop_time, n: nat):
    show(stop_cap(t, n) <= n)
    if stop_le(t, at(n)):
        h: stop_le(t, at(n))
        x: any(j <= n and t == at(j) for j in nat) = by(L.stop_le_by(s=t, n=n), h)
        j, hj = choose(x)
        jn: j <= n = L.conjD1(hj)
        tj: t == at(j) = L.conjD2(hj)
        c1: stop_cap(at(j), n) == min(j, n) = L.stop_cap_def_1
        c2: min(j, n) == (j if j <= n else n) = L.min_def
        c3: min(j, n) == j = by(L.if_P1(jn), c2)
        c4: stop_cap(t, n) == j = by(auto, tj, c1, c3)
        r: stop_cap(t, n) <= n = linarith(c4, jn)
    else:
        no: ~stop_le(t, at(n))
        c0: stop_cap(t, n) == n = L.stop_cap_at_least(no)
        r: stop_cap(t, n) <= n = linarith(c0)
    return r

@theorem(theory='stopping_times')
def stop_sampling_stopped(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], T: Fn[a, stop_time], n: nat):
    "Corollary 4.1 b): the value at ``min(T, n)`` is the conditional expectation of ``X n``."
    mg, st = given(martingale(M, P, F, X), is_stopping(F, T))
    show(has_cond_expect(M, M, P, stopped_events(F, lambda v: at(stop_min(T, n, v))), X(n), lambda w: X(stop_min(T, n, w), w)))
    d = L.martingale_def(mg)
    fl: filtration(M, F) = L.conjD1(d)
    ms: is_stopping(F, lambda v: at(stop_min(T, n, v))) = L.stop_min_stopping(fl, st)
    for w in a:
        m: stop_min(T, n, w) == stop_cap(T(w), n) = L.stop_min_def
        le0: stop_cap(T(w), n) <= n = L.stop_cap_le
        le: stop_min(T, n, w) <= n = by(auto, m, le0)
    return L.stop_sampling_bounded(mg, ms, le, S=lambda v: stop_min(T, n, v), N=n)

@theorem(theory='stopping_times')
def stop_sampling_ordered(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], S: Fn[a, nat], T: Fn[a, nat], N: nat):
    "Proposition 4.1: optional sampling at two ordered bounded stopping times."
    mg, hs, ht, le, bd = given(martingale(M, P, F, X), is_stopping(F, lambda v: at(S(v))), is_stopping(F, lambda v: at(T(v))),
                               all(S(w) <= T(w) for w in a), all(T(w) <= N for w in a))
    show(has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), lambda w: X(T(w), w), lambda w: X(S(w), w)))
    sm: martingale(M, P, F, lambda n, w: X(stop_min(lambda v: at(T(v)), n, w), w)) = L.stop_martingale(mg, ht)
    for w in a:
        l1: S(w) <= T(w) = le
        l2: T(w) <= N = bd
        sn: S(w) <= N = linarith(l1, l2)
    c: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), lambda w: X(stop_min(lambda v: at(T(v)), N, w), w), lambda w: X(stop_min(lambda v: at(T(v)), S(w), w), w)) = L.stop_sampling_bounded(sm, hs, sn, X=lambda n: lambda w: X(stop_min(lambda v: at(T(v)), n, w), w))
    for w in a:
        a1: stop_min(lambda v: at(T(v)), N, w) == (T(w) if T(w) <= N else N) = L.stop_min_fin(S=T)
        l2: T(w) <= N = bd
        a2: (T(w) if T(w) <= N else N) == T(w) = by(L.if_P1(l2))
        a3: stop_min(lambda v: at(T(v)), N, w) == T(w) = by(auto, a1, a2)
        x1: X(stop_min(lambda v: at(T(v)), N, w), w) == X(T(w), w) = by(a3)
        b1: stop_min(lambda v: at(T(v)), S(w), w) == (T(w) if T(w) <= S(w) else S(w)) = L.stop_min_fin(S=T)
        l1: S(w) <= T(w) = le
        if T(w) <= S(w):
            ts: T(w) <= S(w)
            eq: T(w) == S(w) = linarith(ts, l1)
            b2: (T(w) if T(w) <= S(w) else S(w)) == T(w) = by(L.if_P1(ts))
            b3: stop_min(lambda v: at(T(v)), S(w), w) == S(w) = by(auto, b1, b2, eq)
        else:
            nts: ~(T(w) <= S(w))
            b2: (T(w) if T(w) <= S(w) else S(w)) == S(w) = by(L.if_not_P1(nts))
            b3: stop_min(lambda v: at(T(v)), S(w), w) == S(w) = by(auto, b1, b2)
        b3: stop_min(lambda v: at(T(v)), S(w), w) == S(w) = auto
        x2: X(stop_min(lambda v: at(T(v)), S(w), w), w) == X(S(w), w) = by(b3)
    return L.cond_expect_same(c, x1, x2)

# Submartingales.

@theorem(theory='stopping_times')
def stop_predictable_value(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], A: Fn[nat, a, real], n: nat):
    fl, a0, apred = given(filtration(M, F), all(A(0, w) == 0 for w in a), all(random_var(F(k), A(Suc(k))) for k in nat))
    show(random_var(F(n), A(n)))
    match n:
        case 0:
            s0: sigma_algebra(F(0)) = L.filtration_sigma(fl)
            c0: random_var(F(0), lambda w: real(0)) = L.rv_const(s0, c=real(0))
            for w in a:
                z: real(0) == A(0, w) = by(a0)
            res: random_var(F(0), A(0)) = L.rv_same(c0, z)
            return res
        case Suc(m):
            pm0: random_var(F(m), A(m + 1)) = apred
            ns: Suc(m) == m + 1 = linarith
            pm: random_var(F(m), A(Suc(m))) = by(ns, pm0)
            ml: m <= Suc(m) = linarith
            for E in stsets:
                if E in F(m):
                    h: E in F(m)
                    u: E in F(Suc(m)) = L.filtration_later(fl, h, ml)
                up: implies(E in F(m), E in F(Suc(m))) = auto
            res: random_var(F(Suc(m)), A(Suc(m))) = L.cond_rv_larger(pm, up)
            n1: Suc(m) == m + 1 = linarith
            return by(n1, res)

@theorem(theory='stopping_times')
def stop_predictable_adapted(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], A: Fn[nat, a, real]):
    "A predictable process that starts at ``0`` is adapted."
    fl, a0, apred = given(filtration(M, F), all(A(0, w) == 0 for w in a), all(random_var(F(n), A(Suc(n))) for n in nat))
    show(all(random_var(F(n), A(n)) for n in nat))
    for n in nat:
        r: random_var(F(n), A(n)) = L.stop_predictable_value(fl, a0, apred)
    return r


@theorem(theory='stopping_times')
def stop_sampling_sub(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], S: Fn[a, nat], N: nat, V: Fn[a, real]):
    "Corollary 4.1 a) for submartingales."
    sub, st, bd, hv = given(submartingale(M, P, F, X), is_stopping(F, lambda v: at(S(v))), all(S(w) <= N for w in a),
                            has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), X(N), V))
    show(any(E in stopped_events(F, lambda v: at(S(v))) and P(E) == 0 and all(implies(~(w in E), X(S(w), w) <= V(w)) for w in a) for E in stsets))
    dd: any(any(martingale(M, P, F, Mg) and all(all(X(n, w) == Mg(n, w) + A(n, w) for w in a) for n in nat) and all(A(0, w) == 0 for w in a)
                and all(random_var(F(n), A(Suc(n))) for n in nat) and all(all(A(n, w) <= A(Suc(n), w) for w in a) for n in nat) for A in stprocs) for Mg in stprocs) = L.doob_decomposition(sub)
    Mg, h0 = choose(dd)
    A, h1 = choose(h0)
    mg: martingale(M, P, F, Mg) = L.conjD1(h1)
    split: all(all(X(n, w) == Mg(n, w) + A(n, w) for w in a) for n in nat) = L.conjD1(L.conjD2(h1))
    a0: all(A(0, w) == 0 for w in a) = L.conjD1(L.conjD2(L.conjD2(h1)))
    apred: all(random_var(F(n), A(Suc(n))) for n in nat) = L.conjD1(L.conjD2(L.conjD2(L.conjD2(h1))))
    inc: all(all(A(n, w) <= A(Suc(n), w) for w in a) for n in nat) = L.conjD2(L.conjD2(L.conjD2(L.conjD2(h1))))
    pf: prob_space(M, P) = L.stop_space(mg)
    sg: sigma_algebra(M) = L.prob_space_sigma(pf)
    md = L.martingale_def(mg)
    fl: filtration(M, F) = L.conjD1(md)
    rm: all(random_var(F(n), Mg(n)) for n in nat) = L.conjD1(L.conjD2(md))
    im: all(any(has_expect(M, P, Mg(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(md)))
    ra: all(random_var(F(n), A(n)) for n in nat) = L.stop_predictable_adapted(fl, a0, apred)
    xd = L.submartingale_def(sub)
    ix: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = L.conjD1(L.conjD2(L.conjD2(xd)))
    for n in nat:
        x: any(has_expect(M, P, X(n), r) for r in real) = ix
        r1, h2 = choose(x)
        y: any(has_expect(M, P, Mg(n), r) for r in real) = im
        r2, h3 = choose(y)
        df: has_expect(M, P, lambda w: X(n, w) - Mg(n, w), r1 - r2) = L.expect_sub(h2, h3)
        for w in a:
            e: X(n, w) == Mg(n, w) + A(n, w) = split
            q: X(n, w) - Mg(n, w) == A(n, w) = linarith(e)
        res: has_expect(M, P, A(n), r1 - r2) = L.expect_same(df, q, p=r1 - r2, q=r1 - r2)
        res2: any(has_expect(M, P, A(n), r) for r in real) = by(res, witness=r1 - r2)
    ia: all(any(has_expect(M, P, A(n), r) for r in real) for n in nat) = res2
    sgs: sigma_algebra(stopped_events(F, lambda v: at(S(v)))) = L.stop_events_sigma(fl, st)
    subm: all(implies(E in stopped_events(F, lambda v: at(S(v))), E in M) for E in stsets) = L.stop_events_in_space(fl)
    ms: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), Mg(N), lambda w: Mg(S(w), w)) = L.stop_sampling_bounded(mg, st, bd)
    ras: random_var(stopped_events(F, lambda v: at(S(v))), lambda w: A(S(w), w)) = L.stop_value_rv(fl, st, ra)
    asint: any(has_expect(M, P, lambda w: A(S(w), w), r) for r in real) = L.stop_bounded_integrable(fl, st, ia, pf, bd)
    ra1, hra = choose(asint)
    ha: has_integral_on(M, M, P, lambda w: A(S(w), w), ra1) and (P(Set[a].univ) == 1) = by(auto, L.has_expect_integral_on(M=M, P=P, X=lambda w: A(S(w), w), r=ra1), hra)
    aself: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), lambda w: A(S(w), w), lambda w: A(S(w), w)) = L.cond_expect_self(sgs, subm, L.conjD1(ha), ras)
    an: any(has_expect(M, P, A(N), r) for r in real) = ia
    rn1, hn = choose(an)
    ux: any(has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), A(N), U) for U in stfuns) = L.cond_expect_exists(hn, sgs, subm)
    U, hu = choose(ux)
    for w in a:
        b: S(w) <= N = bd
        for k in nat:
            st1: A(k, w) <= A(Suc(k), w) = inc
        c: A(S(w), w) <= A(N, w) = L.increasing_order(st1, b, u=lambda k: A(k, w))
    n1x: any(E in stopped_events(F, lambda v: at(S(v))) and E in M and P(E) == 0 and all(implies(~(w in E), A(S(w), w) <= U(w)) for w in a) for E in stsets) = L.cond_expect_mono(aself, hu, c)
    E1, he1 = choose(n1x)
    sumc: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), lambda w: Mg(N, w) + A(N, w), lambda w: Mg(S(w), w) + U(w)) = L.cond_expect_add(ms, hu)
    for w in a:
        e: X(N, w) == Mg(N, w) + A(N, w) = split
        q1: Mg(N, w) + A(N, w) == X(N, w) = by(auto, e)
        q2: Mg(S(w), w) + U(w) == Mg(S(w), w) + U(w) = auto
    sumx: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), X(N), lambda w: Mg(S(w), w) + U(w)) = L.cond_expect_same(sumc, q1, q2)
    n2x: any(E in stopped_events(F, lambda v: at(S(v))) and E in M and P(E) == 0 and all(implies(~(w in E), Mg(S(w), w) + U(w) == V(w)) for w in a) for E in stsets) = L.cond_expect_unique(sumx, hv)
    E2, he2 = choose(n2x)
    e1g: E1 in stopped_events(F, lambda v: at(S(v))) = L.conjD1(he1)
    e1m: E1 in M = L.conjD1(L.conjD2(he1))
    e1z: P(E1) == 0 = L.conjD1(L.conjD2(L.conjD2(he1)))
    e1l: all(implies(~(w in E1), A(S(w), w) <= U(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(he1)))
    e2g: E2 in stopped_events(F, lambda v: at(S(v))) = L.conjD1(he2)
    e2m: E2 in M = L.conjD1(L.conjD2(he2))
    e2z: P(E2) == 0 = L.conjD1(L.conjD2(L.conjD2(he2)))
    e2l: all(implies(~(w in E2), Mg(S(w), w) + U(w) == V(w)) for w in a) = L.conjD2(L.conjD2(L.conjD2(he2)))
    un: {w for w in a if (w in E1) or (w in E2)} in stopped_events(F, lambda v: at(S(v))) = L.event_or(sgs, L.event_member(e1g), L.event_member(e2g))
    um: {w for w in a if (w in E1) or (w in E2)} in M = by(auto, subm, un)
    for w in a:
        m: (w in {v for v in a if (v in E1) or (v in E2)}) == ((w in E1) or (w in E2)) = L.member_collect
        cover: implies(w in {v for v in a if (v in E1) or (v in E2)}, (w in E1) or (w in E2)) = by(auto, m)
    ul: P({w for w in a if (w in E1) or (w in E2)}) <= P(E1) + P(E2) = L.prob_union_le(pf, e1m, e2m, um, cover)
    pos: 0 <= P({w for w in a if (w in E1) or (w in E2)}) = L.prob_nonneg(pf, um)
    uz: P({w for w in a if (w in E1) or (w in E2)}) == 0 = linarith(ul, pos, e1z, e2z)
    for w in a:
        m: (w in {v for v in a if (v in E1) or (v in E2)}) == ((w in E1) or (w in E2)) = L.member_collect
        if ~(w in {v for v in a if (v in E1) or (v in E2)}):
            out: ~(w in {v for v in a if (v in E1) or (v in E2)})
            o1: ~(w in E1) = by(auto, m, out)
            o2: ~(w in E2) = by(auto, m, out)
            k1: A(S(w), w) <= U(w) = by(auto, e1l, o1)
            k2: Mg(S(w), w) + U(w) == V(w) = by(auto, e2l, o2)
            k3: X(S(w), w) == Mg(S(w), w) + A(S(w), w) = split
            res: X(S(w), w) <= V(w) = linarith(k1, k2, k3)
        low: implies(~(w in {v for v in a if (v in E1) or (v in E2)}), X(S(w), w) <= V(w)) = auto
    all3: {w for w in a if (w in E1) or (w in E2)} in stopped_events(F, lambda v: at(S(v))) and (P({w for w in a if (w in E1) or (w in E2)}) == 0) and all(implies(~(w in {v for v in a if (v in E1) or (v in E2)}), X(S(w), w) <= V(w)) for w in a) = by(auto, un, uz, low)
    return by(all3, witness={w for w in a if (w in E1) or (w in E2)})

@theorem(theory='stopping_times')
def stop_sampling_sub_ordered(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], S: Fn[a, nat], T: Fn[a, nat], N: nat, V: Fn[a, real]):
    "Proposition 4.1 for submartingales."
    sub, hs, ht, le, bd, hv = given(submartingale(M, P, F, X), is_stopping(F, lambda v: at(S(v))), is_stopping(F, lambda v: at(T(v))),
                               all(S(w) <= T(w) for w in a), all(T(w) <= N for w in a),
                               has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), lambda w: X(T(w), w), V))
    show(any(E in stopped_events(F, lambda v: at(S(v))) and P(E) == 0 and all(implies(~(w in E), X(S(w), w) <= V(w)) for w in a) for E in stsets))
    sm: submartingale(M, P, F, lambda n, w: X(stop_min(lambda v: at(T(v)), n, w), w)) = L.stop_submartingale(sub, ht)
    for w in a:
        l1: S(w) <= T(w) = le
        l2: T(w) <= N = bd
        sn: S(w) <= N = linarith(l1, l2)
        a1: stop_min(lambda v: at(T(v)), N, w) == (T(w) if T(w) <= N else N) = L.stop_min_fin(S=T)
        a2: (T(w) if T(w) <= N else N) == T(w) = by(L.if_P1(l2))
        a3: stop_min(lambda v: at(T(v)), N, w) == T(w) = by(auto, a1, a2)
        x1: X(T(w), w) == X(stop_min(lambda v: at(T(v)), N, w), w) = by(a3)
        x0: V(w) == V(w) = auto
    hv2: has_cond_expect(M, M, P, stopped_events(F, lambda v: at(S(v))), lambda w: X(stop_min(lambda v: at(T(v)), N, w), w), V) = L.cond_expect_same(hv, x1, x0)
    r: any(E in stopped_events(F, lambda v: at(S(v))) and P(E) == 0 and all(implies(~(w in E), X(stop_min(lambda v: at(T(v)), S(w), w), w) <= V(w)) for w in a) for E in stsets) = L.stop_sampling_sub(sm, hs, sn, hv2, X=lambda n: lambda w: X(stop_min(lambda v: at(T(v)), n, w), w))
    E, he = choose(r)
    eg: E in stopped_events(F, lambda v: at(S(v))) = L.conjD1(he)
    ez: P(E) == 0 = L.conjD1(L.conjD2(he))
    el: all(implies(~(w in E), X(stop_min(lambda v: at(T(v)), S(w), w), w) <= V(w)) for w in a) = L.conjD2(L.conjD2(he))
    for w in a:
        if ~(w in E):
            out: ~(w in E)
            k: X(stop_min(lambda v: at(T(v)), S(w), w), w) <= V(w) = by(auto, el, out)
            b1: stop_min(lambda v: at(T(v)), S(w), w) == (T(w) if T(w) <= S(w) else S(w)) = L.stop_min_fin(S=T)
            l1: S(w) <= T(w) = le
            if T(w) <= S(w):
                ts: T(w) <= S(w)
                eq: T(w) == S(w) = linarith(ts, l1)
                b2: (T(w) if T(w) <= S(w) else S(w)) == T(w) = by(L.if_P1(ts))
                b3: stop_min(lambda v: at(T(v)), S(w), w) == S(w) = by(auto, b1, b2, eq)
            else:
                nts: ~(T(w) <= S(w))
                b2: (T(w) if T(w) <= S(w) else S(w)) == S(w) = by(L.if_not_P1(nts))
                b3: stop_min(lambda v: at(T(v)), S(w), w) == S(w) = by(auto, b1, b2)
            b3: stop_min(lambda v: at(T(v)), S(w), w) == S(w) = auto
            x2: X(stop_min(lambda v: at(T(v)), S(w), w), w) == X(S(w), w) = by(b3)
            res: X(S(w), w) <= V(w) = by(auto, k, x2)
        low: implies(~(w in E), X(S(w), w) <= V(w)) = auto
    all3: (E in stopped_events(F, lambda v: at(S(v)))) and (P(E) == 0) and all(implies(~(w in E), X(S(w), w) <= V(w)) for w in a) = by(auto, eg, ez, low)
    return by(all3, witness=E)

@theorem(theory='stopping_times')
def stop_two_values(M: Set[Set[a]], F: Fn[nat, Set[Set[a]]], A: Set[a], m: nat, n: nat):
    "The time ``m`` on ``A`` and ``n`` off ``A`` is a stopping time."
    fl, hA, le = given(filtration(M, F), A in F(m), m <= n)
    show(is_stopping(F, lambda v: at(m if v in A else n)))
    for k in nat:
        sg: sigma_algebra(F(k)) = L.filtration_sigma(fl)
        if m <= k:
            mk: m <= k
            ak: A in F(k) = L.filtration_later(fl, hA, mk)
            am: {w for w in a if w in A} in F(k) = L.event_member(ak)
            nm: {w for w in a if ~(w in A)} in F(k) = L.event_not(sg, am)
            c1: {w for w in a if k == m} in F(k) = L.event_const(sg, c=k == m)
            c2: {w for w in a if k == n} in F(k) = L.event_const(sg, c=k == n)
            e1: {w for w in a if (w in A) and (k == m)} in F(k) = L.event_and(sg, am, c1)
            e2: {w for w in a if ~(w in A) and (k == n)} in F(k) = L.event_and(sg, nm, c2)
            u: {w for w in a if ((w in A) and (k == m)) or (~(w in A) and (k == n))} in F(k) = L.event_or(sg, e1, e2)
            for w in a:
                if w in A:
                    y: w in A
                    y2: w in A
                    r: (m if w in A else n) == m = by(L.if_P1(y))
                    s: (at(m if w in A else n) == at(k)) == ((m if w in A else n) == k) = L.stop_fin_at(m=m if w in A else n, n=k)
                    s2: (at(m if w in A else n) == at(k)) == (m == k) = by(auto, s, r)
                    q: (((w in A) and (k == m)) or (~(w in A) and (k == n))) == (at(m if w in A else n) == at(k)) = by(auto, s2, y2)
                else:
                    no: ~(w in A)
                    r: (m if w in A else n) == n = by(L.if_not_P1(no))
                    s: (at(m if w in A else n) == at(k)) == ((m if w in A else n) == k) = L.stop_fin_at(m=m if w in A else n, n=k)
                    s2: (at(m if w in A else n) == at(k)) == (n == k) = by(auto, s, r)
                    q: (((w in A) and (k == m)) or (~(w in A) and (k == n))) == (at(m if w in A else n) == at(k)) = by(auto, s2, no)
                q: (((w in A) and (k == m)) or (~(w in A) and (k == n))) == (at(m if w in A else n) == at(k)) = auto
            res: {w for w in a if at(m if w in A else n) == at(k)} in F(k) = L.event_same(u, q)
        else:
            nk: ~(m <= k)
            z: {w for w in a if False} in F(k) = L.event_const(sg, c=False)
            for w in a:
                s: (at(m if w in A else n) == at(k)) == ((m if w in A else n) == k) = L.stop_fin_at(m=m if w in A else n, n=k)
                if w in A:
                    y: w in A
                    r: (m if w in A else n) == m = by(L.if_P1(y))
                    d: ~((m if w in A else n) == k) = linarith(r, nk)
                else:
                    no: ~(w in A)
                    r: (m if w in A else n) == n = by(L.if_not_P1(no))
                    d: ~((m if w in A else n) == k) = linarith(r, nk, le)
                d: ~((m if w in A else n) == k) = auto
                q: False == (at(m if w in A else n) == at(k)) = by(auto, s, d)
            res: {w for w in a if at(m if w in A else n) == at(k)} in F(k) = L.event_same(z, q)
        res: {w for w in a if at(m if w in A else n) == at(k)} in F(k) = auto
    return by(L.stop_value_events(F=F, T=Fn[a, stop_time](lambda v: at(m if v in A else n))), res)

@theorem(theory='stopping_times')
def stop_constant_expect(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], c: real):
    "Theorem 4.2: equal expectations at all bounded stopping times make a martingale."
    fl, rx, h = given(filtration(M, F), all(random_var(F(n), X(n)) for n in nat),
                      all(implies(is_stopping(F, lambda v: at(S(v))), implies(any(all(S(w) <= N for w in a) for N in nat),
                                  has_expect(M, P, lambda w: X(S(w), w), c))) for S in sttimes))
    show(martingale(M, P, F, X))
    for n in nat:
        cn: is_stopping(F, lambda v: at(n)) = L.stop_const(fl, t=at(n))
        for w in a:
            le0: n <= n = linarith
        one: all(n <= n for w in a) = le0
        bd: any(all(n <= N for w in a) for N in nat) = by(one, witness=n)
        ex: has_expect(M, P, lambda w: X(n, w), c) = by(auto, h, cn, bd)
    for n in nat:
        e1: has_expect(M, P, lambda w: X(n, w), c) = ex
        e2: has_expect(M, P, X(n), c) = e1
        res: any(has_expect(M, P, X(n), r) for r in real) = by(e2, witness=c)
    ints2: all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) = res
    for n in nat:
        sg: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        sm: all(implies(E in F(n), E in M) for E in stsets) = L.stop_events_in(fl)
        nn: n <= Suc(n) = linarith
        xa: has_expect(M, P, lambda w: X(n, w), c) = ex
        xb: has_expect(M, P, lambda w: X(Suc(n), w), c) = ex
        xa2: has_expect(M, P, X(n), c) = xa
        xb2: has_expect(M, P, X(Suc(n)), c) = xb
        rn: random_var(F(n), X(n)) = rx
        for A in stsets:
            for r in real:
                if A in F(n):
                    hA: A in F(n)
                    am: A in M = by(auto, sm, hA)
                    if has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, r):
                        hr: has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, r)
                        g: any(has_expect(M, P, lambda w: X(n, w) if w in A else 0, q) for q in real) = L.expect_restrict(xa2, am)
                        q, hq = choose(g)
                        st: is_stopping(F, lambda v: at(n if v in A else Suc(n))) = L.stop_two_values(fl, hA, nn)
                        for w in a:
                            if w in A:
                                y: w in A
                                t0: (n if w in A else Suc(n)) == n = by(L.if_P1(y))
                                tb: (n if w in A else Suc(n)) <= Suc(n) = linarith(t0, nn)
                            else:
                                no: ~(w in A)
                                t0: (n if w in A else Suc(n)) == Suc(n) = by(L.if_not_P1(no))
                                tb: (n if w in A else Suc(n)) <= Suc(n) = linarith(t0)
                            tb: (n if w in A else Suc(n)) <= Suc(n) = auto
                        bd: any(all((n if w in A else Suc(n)) <= N for w in a) for N in nat) = by(tb, witness=Suc(n))
                        tau: has_expect(M, P, lambda w: X(n if w in A else Suc(n), w), c) = by(auto, h, st, bd)
                        s1: has_expect(M, P, lambda w: X(Suc(n), w) - (X(Suc(n), w) if w in A else 0), c - r) = L.expect_sub(xb2, hr)
                        s2: has_expect(M, P, lambda w: (X(Suc(n), w) - (X(Suc(n), w) if w in A else 0)) + (X(n, w) if w in A else 0), (c - r) + q) = L.expect_add(s1, hq)
                        for w in a:
                            if w in A:
                                y: w in A
                                a1: (X(Suc(n), w) if w in A else 0) == X(Suc(n), w) = by(L.if_P1(y))
                                a2: (X(n, w) if w in A else 0) == X(n, w) = by(L.if_P1(y))
                                a3: (n if w in A else Suc(n)) == n = by(L.if_P1(y))
                                a4: X(n if w in A else Suc(n), w) == X(n, w) = by(a3)
                                eq: (X(Suc(n), w) - (X(Suc(n), w) if w in A else 0)) + (X(n, w) if w in A else 0) == X(n if w in A else Suc(n), w) = linarith(a1, a2, a4)
                            else:
                                no: ~(w in A)
                                a1: (X(Suc(n), w) if w in A else 0) == 0 = by(L.if_not_P1(no))
                                a2: (X(n, w) if w in A else 0) == 0 = by(L.if_not_P1(no))
                                a3: (n if w in A else Suc(n)) == Suc(n) = by(L.if_not_P1(no))
                                a4: X(n if w in A else Suc(n), w) == X(Suc(n), w) = by(a3)
                                eq: (X(Suc(n), w) - (X(Suc(n), w) if w in A else 0)) + (X(n, w) if w in A else 0) == X(n if w in A else Suc(n), w) = linarith(a1, a2, a4)
                            eq: (X(Suc(n), w) - (X(Suc(n), w) if w in A else 0)) + (X(n, w) if w in A else 0) == X(n if w in A else Suc(n), w) = auto
                        s3: has_expect(M, P, lambda w: X(n if w in A else Suc(n), w), (c - r) + q) = L.expect_same(s2, eq, p=(c - r) + q, q=(c - r) + q)
                        u: c == (c - r) + q = L.expect_unique(tau, s3)
                        qr: q == r = linarith(u)
                        res: has_expect(M, P, lambda w: X(n, w) if w in A else 0, r) = by(qr, hq)
                    imp: implies(has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, r), has_expect(M, P, lambda w: X(n, w) if w in A else 0, r)) = auto
                both: implies(A in F(n), implies(has_expect(M, P, lambda w: X(Suc(n), w) if w in A else 0, r), has_expect(M, P, lambda w: X(n, w) if w in A else 0, r))) = auto
        res: has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) = L.cond_expect_of_expect(xb2, xa2, sg, sm, rn, both)
    steps: all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat) = res
    all4: filtration(M, F) and all(random_var(F(n), X(n)) for n in nat) and all(any(has_expect(M, P, X(n), r) for r in real) for n in nat) and all(has_cond_expect(M, M, P, F(n), X(Suc(n)), X(n)) for n in nat) = by(auto, fl, rx, ints2, steps)
    return by(L.martingale_cond_expect(M=M, P=P, F=F, X=X), all4)

# Examples: the value at a time that is finite almost everywhere.

@theorem(theory='stopping_times')
def stop_expect_ae_eq(M: Set[Set[a]], P: "'a set ⇒ real", X: Fn[a, real], Y: Fn[a, real], N: Set[a], p: real, q: real):
    "Variables that agree outside a null set have the same expectation."
    hx, hy, nm, nz, eq = given(has_expect(M, P, X, p), has_expect(M, P, Y, q), N in M, P(N) == 0, all(implies(~(w in N), X(w) == Y(w)) for w in a))
    show(p == q)
    for w in a:
        if ~(w in N):
            out: ~(w in N)
            e: X(w) == Y(w) = by(auto, eq, out)
            u: X(w) <= Y(w) = linarith(e)
        one: implies(~(w in N), X(w) <= Y(w)) = auto
        if ~(w in N):
            out: ~(w in N)
            e: X(w) == Y(w) = by(auto, eq, out)
            v: Y(w) <= X(w) = linarith(e)
        two: implies(~(w in N), Y(w) <= X(w)) = auto
    l1: p <= q = L.stop_expect_ae_le(hx, hy, nm, nz, one)
    l2: q <= p = L.stop_expect_ae_le(hy, hx, nm, nz, two)
    return linarith(l1, l2)

@theorem(theory='stopping_times')
def stop_bounded_limit(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], T: Fn[a, stop_time], V: Fn[a, real], N: Set[a], K: real, p: real):
    "A bounded stopped martingale with a time that is finite almost everywhere keeps the expectation."
    mg, st, nm, nz, fin, bd, rv, val, h0 = given(martingale(M, P, F, X), is_stopping(F, T), N in M, P(N) == 0,
        all(implies(~(w in N), any(T(w) == at(k) for k in nat)) for w in a),
        all(all(abs(X(stop_min(T, n, w), w)) <= K for w in a) for n in nat), random_var(M, V),
        all(all(implies(~(w in N), implies(T(w) == at(k), V(w) == X(k, w))) for k in nat) for w in a),
        has_expect(M, P, X(0), p))
    show(has_expect(M, P, V, p))
    pf: prob_space(M, P) = L.stop_space(mg)
    sg: sigma_algebra(M) = L.prob_space_sigma(pf)
    um: Set[a].univ in M = L.conjD1(L.sigma_algebra_def(sg))
    nc: {w for w in a if ~(w in N)} in M = L.event_not(sg, L.event_member(nm))
    sm: martingale(M, P, F, lambda n, w: X(stop_min(T, n, w), w)) = L.stop_martingale(mg, st)
    for w in a:
        c0: stop_cap(T(w), 0) == 0 = L.stop_cap_zero
        m0: stop_min(T, 0, w) == stop_cap(T(w), 0) = L.stop_min_def
        z: stop_min(T, 0, w) == 0 = by(auto, m0, c0)
        e: X(0, w) == X(stop_min(T, 0, w), w) = by(z)
    y0: has_expect(M, P, lambda w: X(stop_min(T, 0, w), w), p) = L.expect_same(h0, e, p=p, q=p)
    for n in nat:
        yn: has_expect(M, P, lambda w: X(stop_min(T, n, w), w), p) = L.martingale_mean(sm, y0, n=n, X=lambda k: lambda w: X(stop_min(T, k, w), w))
    for n in nat:
        yn1: has_expect(M, P, lambda w: X(stop_min(T, n, w), w), p) = yn
        g: any(has_expect(M, P, lambda w: X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0, r) for r in real) = L.expect_restrict(yn1, nc)
        r, hr = choose(g)
        for w in a:
            mm: (w in {v for v in a if ~(v in N)}) == (~(w in N)) = L.member_collect
            if ~(w in N):
                out: ~(w in N)
                i: w in {v for v in a if ~(v in N)} = by(auto, mm, out)
                a1: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == X(stop_min(T, n, w), w) = by(L.if_P1(i))
                e: X(stop_min(T, n, w), w) == (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) = by(auto, a1)
            agree: implies(~(w in N), X(stop_min(T, n, w), w) == (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0)) = auto
        pr: p == r = L.stop_expect_ae_eq(yn1, hr, nm, nz, agree)
        zn: has_expect(M, P, lambda w: X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0, p) = by(pr, hr)
    for n in nat:
        for w in a:
            mm: (w in {v for v in a if ~(v in N)}) == (~(w in N)) = L.member_collect
            b0: abs(X(stop_min(T, n, w), w)) <= K = bd
            b1: 0 <= abs(X(stop_min(T, n, w), w)) = linarith
            z0: abs(real(0)) == 0 = L.stop_abs_zero
            if w in {v for v in a if ~(v in N)}:
                i: w in {v for v in a if ~(v in N)}
                a1: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == X(stop_min(T, n, w), w) = by(L.if_P1(i))
                a2: abs(X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == abs(X(stop_min(T, n, w), w)) = by(a1)
                bz: abs(X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) <= K = linarith(a2, b0)
            else:
                ni: ~(w in {v for v in a if ~(v in N)})
                a1: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == 0 = by(L.if_not_P1(ni))
                a2: abs(X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == abs(real(0)) = by(a1)
                bz: abs(X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) <= K = linarith(a2, z0, b0, b1)
            bz: abs(X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) <= K = auto
    for w in a:
        mm: (w in {v for v in a if ~(v in N)}) == (~(w in N)) = L.member_collect
        if w in {v for v in a if ~(v in N)}:
            i: w in {v for v in a if ~(v in N)}
            out: ~(w in N) = by(auto, mm, i)
            ex: any(T(w) == at(k) for k in nat) = by(auto, fin, out)
            k, hk = choose(ex)
            for n in nat:
                if k <= n:
                    kn: k <= n
                    m: stop_min(T, n, w) == stop_cap(T(w), n) = L.stop_min_def
                    c1: stop_cap(at(k), n) == min(k, n) = L.stop_cap_def_1
                    c2: min(k, n) == (k if k <= n else n) = L.min_def
                    c3: min(k, n) == k = by(L.if_P1(kn), c2)
                    mk: stop_min(T, n, w) == k = by(auto, m, hk, c1, c3)
                    xk: X(stop_min(T, n, w), w) == X(k, w) = by(mk)
                    v0: V(w) == X(k, w) = by(auto, val, out, hk)
                    a1: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == X(stop_min(T, n, w), w) = by(L.if_P1(i))
                    a2: (V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w) = by(L.if_P1(i))
                    q: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == (V(w) if w in {v for v in a if ~(v in N)} else 0) = by(auto, a1, a2, xk, v0)
                r: implies(k <= n, (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == (V(w) if w in {v for v in a if ~(v in N)} else 0)) = auto
            lw: seq_lim(lambda n: X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0, V(w) if w in {v for v in a if ~(v in N)} else 0) = L.seq_lim_eventually(r)
        else:
            ni: ~(w in {v for v in a if ~(v in N)})
            for n in nat:
                a1: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == 0 = by(L.if_not_P1(ni))
                a2: (V(w) if w in {v for v in a if ~(v in N)} else 0) == 0 = by(L.if_not_P1(ni))
                q: (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == (V(w) if w in {v for v in a if ~(v in N)} else 0) = by(auto, a1, a2)
                r: implies(0 <= n, (X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0) == (V(w) if w in {v for v in a if ~(v in N)} else 0)) = auto
            lw: seq_lim(lambda n: X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0, V(w) if w in {v for v in a if ~(v in N)} else 0) = L.seq_lim_eventually(r)
        lw: seq_lim(lambda n: X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0, V(w) if w in {v for v in a if ~(v in N)} else 0) = auto
    hk: has_expect(M, P, Fn[a, real](lambda w: K), K) = L.expect_const(pf)
    dc: any(has_expect(M, P, lambda w: V(w) if w in {v for v in a if ~(v in N)} else 0, z) and seq_lim(lambda n: p, z) for z in real) = L.dominated_convergence(zn, hk, bz, lw, X=lambda n: lambda w: X(stop_min(T, n, w), w) if w in {v for v in a if ~(v in N)} else 0, Y=Fn[a, real](lambda w: K), Z=lambda w: V(w) if w in {v for v in a if ~(v in N)} else 0, p=lambda n: p, q=K)
    z, hz = choose(dc)
    h1: has_expect(M, P, lambda w: V(w) if w in {v for v in a if ~(v in N)} else 0, z) = L.conjD1(hz)
    h2: seq_lim(lambda n: p, z) = L.conjD2(hz)
    cl: seq_lim(lambda n: p, p) = L.seq_lim_const
    pz: z == p = L.seq_lim_unique(h2, cl)
    hw: has_expect(M, P, lambda w: V(w) if w in {v for v in a if ~(v in N)} else 0, p) = by(pz, h1)
    rw: random_var(M, lambda w: V(w) if w in {v for v in a if ~(v in N)} else 0) = L.expect_rv(hw)
    ew: {w for w in a if (V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w)} in M = L.event_rv_eq(sg, rw, rv)
    for w in a:
        mm: (w in {v for v in a if ~(v in N)}) == (~(w in N)) = L.member_collect
        m2: (w in {u for u in a if (V(u) if u in {v for v in a if ~(v in N)} else 0) == V(u)}) == ((V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w)) = L.member_collect
        if w in {v for v in a if ~(v in N)}:
            i: w in {v for v in a if ~(v in N)}
            a1: (V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w) = by(L.if_P1(i))
            inn: w in {u for u in a if (V(u) if u in {v for v in a if ~(v in N)} else 0) == V(u)} = by(auto, m2, a1)
        sub: implies(w in {v for v in a if ~(v in N)}, w in {u for u in a if (V(u) if u in {v for v in a if ~(v in N)} else 0) == V(u)}) = auto
    l1: P({w for w in a if ~(w in N)}) <= P({w for w in a if (V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w)}) = L.prob_mono(pf, nc, ew, sub)
    cp: P({w for w in a if ~(w in N)}) == 1 - P(N) = L.prob_compl(pf, nm)
    l2: P({w for w in a if (V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w)}) <= 1 = L.prob_le_1(pf, ew)
    one: P({w for w in a if (V(w) if w in {v for v in a if ~(v in N)} else 0) == V(w)}) == 1 = linarith(l1, l2, cp, nz)
    return L.expect_ae_same(hw, rv, one)

# The gambler's ruin.

@theorem(theory='stopping_times')
def stop_hit_before(E: Fn[nat, Set[a]], n: nat, k: nat, w: a):
    "No event of the sequence occurs before the stopped first hitting time."
    h = given(k < stop_min(stop_hit(E), n, w))
    show(~(w in E(k)))
    if w in E(k):
        hk: w in E(k)
        kk: k <= k = linarith
        pair: (k <= k) and (w in E(k)) = by(auto, kk, hk)
        ex: any((j <= k) and (w in E(j)) for j in nat) = by(pair, witness=k)
        hb: (w in stopped_by(stop_hit(E), k)) == any((j <= k) and (w in E(j)) for j in nat) = L.stop_hit_by
        inn: w in stopped_by(stop_hit(E), k) = by(auto, hb, ex)
        sb: (w in stopped_by(stop_hit(E), k)) == stop_le(stop_hit(E, w), at(k)) = L.stop_by_le
        le: stop_le(stop_hit(E, w), at(k)) = by(auto, sb, inn)
        x: any(j <= k and stop_hit(E, w) == at(j) for j in nat) = by(L.stop_le_by(s=stop_hit(E, w), n=k), le)
        j, hj = choose(x)
        jk: j <= k = L.conjD1(hj)
        tj: stop_hit(E, w) == at(j) = L.conjD2(hj)
        m: stop_min(stop_hit(E), n, w) == stop_cap(stop_hit(E, w), n) = L.stop_min_def
        c1: stop_cap(at(j), n) == min(j, n) = L.stop_cap_def_1
        c2: min(j, n) == (j if j <= n else n) = L.min_def
        if j <= n:
            jn: j <= n
            c3: min(j, n) == j = by(L.if_P1(jn), c2)
            eq: stop_min(stop_hit(E), n, w) == j = by(auto, m, tj, c1, c3)
            bad: False = linarith(h, eq, jk)
        else:
            nj: ~(j <= n)
            c3: min(j, n) == n = by(L.if_not_P1(nj), c2)
            eq: stop_min(stop_hit(E), n, w) == n = by(auto, m, tj, c1, c3)
            bad: False = linarith(h, eq, jk, nj)
        bad: False = auto
    return auto

@theorem(theory='stopping_times')
def stop_hit_member(E: Fn[nat, Set[a]], k: nat, w: a):
    "At the first hitting time the event of that time occurs."
    h = given(stop_hit(E, w) == at(k))
    show(w in E(k))
    le: stop_le(at(k), at(k)) == (k <= k) = L.stop_le_at
    kk: k <= k = linarith
    le1: stop_le(at(k), at(k)) = by(auto, le, kk)
    le2: stop_le(stop_hit(E, w), at(k)) = by(auto, h, le1)
    sb: (w in stopped_by(stop_hit(E), k)) == stop_le(stop_hit(E, w), at(k)) = L.stop_by_le
    inn: w in stopped_by(stop_hit(E), k) = by(auto, sb, le2)
    hb: (w in stopped_by(stop_hit(E), k)) == any((j <= k) and (w in E(j)) for j in nat) = L.stop_hit_by
    ex: any((j <= k) and (w in E(j)) for j in nat) = by(auto, hb, inn)
    j, hj = choose(ex)
    jk: j <= k = L.conjD1(hj)
    ej: w in E(j) = L.conjD2(hj)
    jj: j <= j = linarith
    pair: (j <= j) and (w in E(j)) = by(auto, jj, ej)
    ex2: any((i <= j) and (w in E(i)) for i in nat) = by(pair, witness=j)
    hb2: (w in stopped_by(stop_hit(E), j)) == any((i <= j) and (w in E(i)) for i in nat) = L.stop_hit_by
    inn2: w in stopped_by(stop_hit(E), j) = by(auto, hb2, ex2)
    sb2: (w in stopped_by(stop_hit(E), j)) == stop_le(stop_hit(E, w), at(j)) = L.stop_by_le
    le3: stop_le(stop_hit(E, w), at(j)) = by(auto, sb2, inn2)
    le4: stop_le(at(k), at(j)) = by(auto, h, le3)
    le5: stop_le(at(k), at(j)) == (k <= j) = L.stop_le_at
    kj: k <= j = by(auto, le5, le4)
    eq: j == k = linarith(jk, kj)
    return by(eq, ej)

@theorem(theory='stopping_times')
def stop_walk_integer(X: Fn[nat, a, real], lo: nat, hi: nat, w: a, n: nat):
    "A walk with steps ``1`` and ``-1`` from ``0`` that has not left ``(-lo, hi)`` is an integer between ``-lo`` and ``hi``."
    h0, hs, plo, phi = given(X(0, w) == 0, all((X(Suc(k), w) == X(k, w) + 1) or (X(Suc(k), w) == X(k, w) - 1) for k in nat),
                             0 < lo, 0 < hi)
    show(implies(all(implies(k < n, ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat), any(any((X(n, w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat)))
    match n:
        case 0:
            e00: nat(0) == 0 = auto
            ex0: any(k == 0 for k in nat) = by(e00, witness=nat(0))
            z, hz = choose(ex0)
            sz: real(z) + real(z) == real(z + z) = L.real_of_nat_add
            zz: z + z == z = linarith(hz)
            sz2: real(z + z) == real(z) = by(zz)
            zr: real(z) == 0 = linarith(sz, sz2)
            e: X(0, w) == real(z) - real(z) = linarith(h0, zr)
            a1: z <= z + lo = linarith
            a2: z <= z + hi = linarith
            all0: (X(0, w) == real(z) - real(z)) and (z <= z + lo) and (z <= z + hi) = by(auto, e, a1, a2)
            e1: any((X(0, w) == real(z) - real(j)) and (j <= z + lo) and (z <= j + hi) for j in nat) = by(all0, witness=z)
            res0: any(any((X(0, w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat) = by(e1, witness=z)
            res: implies(all(implies(k < 0, ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat), any(any((X(0, w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat)) = auto
            return res
        case Suc(m):
            ihm: implies(all(implies(k < m, ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat), any(any((X(m, w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat)) = stop_walk_integer(X, lo, hi, w, m)
            if all(implies(k < Suc(m), ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat):
                stay: all(implies(k < Suc(m), ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat)
                for k in nat:
                    if k < m:
                        km: k < m
                        ks: k < Suc(m) = linarith(km)
                        nx: ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi)) = by(auto, stay, ks)
                    st: implies(k < m, ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) = auto
                stm: all(implies(k < m, ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat) = st
                ih: any(any((X(m, w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat) = by(ihm, stm)
                i, hi0 = choose(ih)
                j, hj = choose(hi0)
                xm: X(m, w) == real(i) - real(j) = L.conjD1(hj)
                jl: j <= i + lo = L.conjD1(L.conjD2(hj))
                ih2: i <= j + hi = L.conjD2(L.conjD2(hj))
                mm: m < Suc(m) = linarith
                ne: ~(X(m, w) == -real(lo)) and ~(X(m, w) == real(hi)) = by(auto, stay, mm)
                ne1: ~(X(m, w) == -real(lo)) = L.conjD1(ne)
                ne2: ~(X(m, w) == real(hi)) = L.conjD2(ne)
                sum1: real(i + lo) == real(i) + real(lo) = L.real_of_nat_add
                sum2: real(j + hi) == real(j) + real(hi) = L.real_of_nat_add
                if j == i + lo:
                    c: j == i + lo
                    c1: real(j) == real(i + lo) = by(c)
                    bad: X(m, w) == -real(lo) = linarith(xm, c1, sum1)
                    bad2: False = by(auto, bad, ne1)
                j1: ~(j == i + lo) = auto
                jlt: j + 1 <= i + lo = linarith(jl, j1)
                if i == j + hi:
                    c: i == j + hi
                    c1: real(i) == real(j + hi) = by(c)
                    bad: X(m, w) == real(hi) = linarith(xm, c1, sum2)
                    bad2: False = by(auto, bad, ne2)
                i1: ~(i == j + hi) = auto
                ilt: i + 1 <= j + hi = linarith(ih2, i1)
                step0: (X(m + 1, w) == X(m, w) + 1) or (X(m + 1, w) == X(m, w) - 1) = hs
                sn: Suc(m) == m + 1 = linarith
                step: (X(Suc(m), w) == X(m, w) + 1) or (X(Suc(m), w) == X(m, w) - 1) = by(sn, step0)
                one: real(1) == 1 = auto
                if X(Suc(m), w) == X(m, w) + 1:
                    up: X(Suc(m), w) == X(m, w) + 1
                    s1: real(Suc(i)) == real(i) + 1 = L.real_of_nat_suc
                    e: X(Suc(m), w) == real(Suc(i)) - real(j) = linarith(up, xm, s1)
                    b1: j <= Suc(i) + lo = linarith(jl)
                    b2: Suc(i) <= j + hi = linarith(ilt)
                    al: (X(Suc(m), w) == real(Suc(i)) - real(j)) and (j <= Suc(i) + lo) and (Suc(i) <= j + hi) = by(auto, e, b1, b2)
                    e1: any((X(Suc(m), w) == real(Suc(i)) - real(q)) and (q <= Suc(i) + lo) and (Suc(i) <= q + hi) for q in nat) = by(al, witness=j)
                    res: any(any((X(Suc(m), w) == real(p) - real(q)) and (q <= p + lo) and (p <= q + hi) for q in nat) for p in nat) = by(e1, witness=Suc(i))
                else:
                    nup: ~(X(Suc(m), w) == X(m, w) + 1)
                    dn: X(Suc(m), w) == X(m, w) - 1 = by(auto, step, nup)
                    s1: real(Suc(j)) == real(j) + 1 = L.real_of_nat_suc
                    e: X(Suc(m), w) == real(i) - real(Suc(j)) = linarith(dn, xm, s1)
                    b1: Suc(j) <= i + lo = linarith(jlt)
                    b2: i <= Suc(j) + hi = linarith(ih2)
                    al: (X(Suc(m), w) == real(i) - real(Suc(j))) and (Suc(j) <= i + lo) and (i <= Suc(j) + hi) = by(auto, e, b1, b2)
                    e1: any((X(Suc(m), w) == real(i) - real(q)) and (q <= i + lo) and (i <= q + hi) for q in nat) = by(al, witness=j + 1)
                    res: any(any((X(Suc(m), w) == real(p) - real(q)) and (q <= p + lo) and (p <= q + hi) for q in nat) for p in nat) = by(e1, witness=i)
            res1: implies(all(implies(k < Suc(m), ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat), any(any((X(Suc(m), w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat)) = auto
            n1: Suc(m) == m + 1 = linarith
            return by(n1, res1)
@theorem(theory='stopping_times')
def stop_gamblers_ruin(M: Set[Set[a]], P: "'a set ⇒ real", F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real], lo: nat, hi: nat, N: Set[a]):
    "A martingale with steps ``1`` and ``-1`` from ``0`` that leaves ``(-lo, hi)`` almost surely does so at ``hi`` with probability ``lo / (lo + hi)``."
    mg, plo, phi, h0, hs, nm, nz, leave = given(martingale(M, P, F, X), 0 < lo, 0 < hi, all(X(0, w) == 0 for w in a),
        all(all((X(Suc(k), w) == X(k, w) + 1) or (X(Suc(k), w) == X(k, w) - 1) for k in nat) for w in a),
        N in M, P(N) == 0, all(implies(~(w in N), any((X(n, w) == -real(lo)) or (X(n, w) == real(hi)) for n in nat)) for w in a))
    show((real(lo) + real(hi)) * P({w for w in a if any((stop_hit(lambda n: {v for v in a if (X(n, v) == -real(lo)) or (X(n, v) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat)}) == real(lo))
    pf: prob_space(M, P) = L.stop_space(mg)
    sg: sigma_algebra(M) = L.prob_space_sigma(pf)
    md = L.martingale_def(mg)
    fl: filtration(M, F) = L.conjD1(md)
    rx: all(random_var(F(n), X(n)) for n in nat) = L.conjD1(L.conjD2(md))
    for n in nat:
        sgn: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        rn: random_var(F(n), X(n)) = rx
        c1: random_var(F(n), Fn[a, real](lambda w: -real(lo))) = L.rv_const(sgn, c=-real(lo))
        c2: random_var(F(n), Fn[a, real](lambda w: real(hi))) = L.rv_const(sgn, c=real(hi))
        e1: {w for w in a if X(n, w) == -real(lo)} in F(n) = L.event_rv_eq(sgn, rn, c1)
        e2: {w for w in a if X(n, w) == real(hi)} in F(n) = L.event_rv_eq(sgn, rn, c2)
        e3: {w for w in a if (X(n, w) == -real(lo)) or (X(n, w) == real(hi))} in F(n) = L.event_or(sgn, e1, e2)
    ev: all({v for v in a if (X(n, v) == -real(lo)) or (X(n, v) == real(hi))} in F(n) for n in nat) = e3
    st: is_stopping(F, stop_hit(lambda n: {v for v in a if (X(n, v) == -real(lo)) or (X(n, v) == real(hi))})) = L.stop_hit_stopping(fl, ev)
    for n in nat:
        sm: all(implies(E in F(n), E in M) for E in stsets) = L.stop_events_in(fl)
        vs: all({w for w in a if stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(k)} in F(k) for k in nat) = by(L.stop_value_events(F=F, T=stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))})), st)
        e4: {w for w in a if stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(n)} in F(n) = vs
        e5: {w for w in a if stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(n)} in M = by(auto, sm, e4)
        rn: random_var(F(n), X(n)) = rx
        sgn: sigma_algebra(F(n)) = L.filtration_sigma(fl)
        c2: random_var(F(n), Fn[a, real](lambda w: real(hi))) = L.rv_const(sgn, c=real(hi))
        e6: {w for w in a if X(n, w) == real(hi)} in F(n) = L.event_rv_eq(sgn, rn, c2)
        e7: {w for w in a if X(n, w) == real(hi)} in M = by(auto, sm, e6)
        both: {w for w in a if (stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi))} in M = L.event_and(sg, e5, e7)
    gm: {w for w in a if any((stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat)} in M = L.event_ex(sg, both)
    for n in nat:
        for w in a:
            z0: X(0, w) == 0 = h0
            st0: all((X(Suc(k), w) == X(k, w) + 1) or (X(Suc(k), w) == X(k, w) - 1) for k in nat) = by(auto, hs)
            for k in nat:
                if k < stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w):
                    lt: k < stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w)
                    no: ~(w in {v for v in a if (X(k, v) == -real(lo)) or (X(k, v) == real(hi))}) = L.stop_hit_before(lt, E=lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))})
                    mm: (w in {v for v in a if (X(k, v) == -real(lo)) or (X(k, v) == real(hi))}) == ((X(k, w) == -real(lo)) or (X(k, w) == real(hi))) = L.member_collect
                    r: ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi)) = by(auto, no, mm)
                imp: implies(k < stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) = auto
            stay: all(implies(k < stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), ~(X(k, w) == -real(lo)) and ~(X(k, w) == real(hi))) for k in nat) = imp
            wk = L.stop_walk_integer(z0, st0, plo, phi, stay, lo=lo, hi=hi, n=stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w))
            ex: any(any((X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) == real(i) - real(j)) and (j <= i + lo) and (i <= j + hi) for j in nat) for i in nat) = wk
            i, hi0 = choose(ex)
            j, hj = choose(hi0)
            xm: X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) == real(i) - real(j) = L.conjD1(hj)
            jl: j <= i + lo = L.conjD1(L.conjD2(hj))
            il: i <= j + hi = L.conjD2(L.conjD2(hj))
            jr: real(j) <= real(i + lo) = by(L.real_of_nat_le, jl)
            ir: real(i) <= real(j + hi) = by(L.real_of_nat_le, il)
            s1: real(i) + real(lo) == real(i + lo) = L.real_of_nat_add
            s2: real(j) + real(hi) == real(j + hi) = L.real_of_nat_add
            u1: X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) <= real(hi) = linarith(xm, ir, s2)
            u2: -real(lo) <= X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) = linarith(xm, jr, s1)
            pl: real(0) <= real(lo) = linarith
            ph: real(0) <= real(hi) = linarith
            u3: -(real(lo) + real(hi)) <= X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) = linarith(u2, ph)
            u4: X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) <= real(lo) + real(hi) = linarith(u1, pl)
            both3: -(real(lo) + real(hi)) <= X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) and X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w) <= real(lo) + real(hi) = by(auto, u3, u4)
            bnd: abs(X(stop_min(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}), n, w), w)) <= real(lo) + real(hi) = by(L.real_abs_bounds, both3)
    for w in a:
        for k in nat:
            if ~(w in N):
                out: ~(w in N)
                if stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(k):
                    tk: stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(k)
                    mem: w in {v for v in a if (X(k, v) == -real(lo)) or (X(k, v) == real(hi))} = L.stop_hit_member(tk, E=lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))})
                    mm: (w in {v for v in a if (X(k, v) == -real(lo)) or (X(k, v) == real(hi))}) == ((X(k, w) == -real(lo)) or (X(k, w) == real(hi))) = L.member_collect
                    cases: (X(k, w) == -real(lo)) or (X(k, w) == real(hi)) = by(auto, mm, mem)
                    gg: (w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) == any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat) = L.member_collect
                    if X(k, w) == real(hi):
                        y: X(k, w) == real(hi)
                        p2: (stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(k)) and (X(k, w) == real(hi)) = by(auto, tk, y)
                        e1: any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat) = by(p2, witness=k)
                        inn: w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} = by(auto, gg, e1)
                        a1: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == real(lo) + real(hi) = by(L.if_P1(inn))
                        v0: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == X(k, w) = linarith(a1, y)
                    else:
                        ny: ~(X(k, w) == real(hi))
                        xl: X(k, w) == -real(lo) = by(auto, cases, ny)
                        if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat):
                            e1: any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat)
                            n0, hn0 = choose(e1)
                            t0: stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, w) == at(n0) = L.conjD1(hn0)
                            x0: X(n0, w) == real(hi) = L.conjD2(hn0)
                            eqn: at(n0) == at(k) = by(auto, t0, tk)
                            nk: n0 == k = L.stop_time_at_inject(eqn)
                            x1: X(k, w) == real(hi) = by(nk, x0)
                            bad: False = by(auto, ny, x1)
                        ne: ~any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, w) == at(n)) and (X(n, w) == real(hi)) for n in nat) = auto
                        nin: ~(w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) = by(auto, gg, ne)
                        a1: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == real(0) = by(L.if_not_P1(nin))
                        v0: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == X(k, w) = linarith(a1, xl)
                    v0: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == X(k, w) = auto
                v1: implies(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(k), ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == X(k, w)) = auto
            v2: implies(~(w in N), implies(stop_hit(lambda m: {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}, w) == at(k), ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == X(k, w))) = auto
    for w in a:
        if ~(w in N):
            out: ~(w in N)
            ex: any((X(n, w) == -real(lo)) or (X(n, w) == real(hi)) for n in nat) = by(auto, leave, out)
            m, hm = choose(ex)
            mm: (w in {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}) == ((X(m, w) == -real(lo)) or (X(m, w) == real(hi))) = L.member_collect
            inm: w in {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))} = by(auto, mm, hm)
            mk: m <= m = linarith
            pair: (m <= m) and (w in {v for v in a if (X(m, v) == -real(lo)) or (X(m, v) == real(hi))}) = by(auto, mk, inm)
            ex2: any((i <= m) and (w in {v for v in a if (X(i, v) == -real(lo)) or (X(i, v) == real(hi))}) for i in nat) = by(pair, witness=m)
            hb: (w in stopped_by(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}), m)) == any((i <= m) and (w in {v for v in a if (X(i, v) == -real(lo)) or (X(i, v) == real(hi))}) for i in nat) = L.stop_hit_by
            sbm: w in stopped_by(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}), m) = by(auto, hb, ex2)
            sb: (w in stopped_by(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}), m)) == stop_le(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w), at(m)) = L.stop_by_le
            le: stop_le(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w), at(m)) = by(auto, sb, sbm)
            xx: any(j <= m and stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w) == at(j) for j in nat) = by(L.stop_le_by(s=stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w), n=m), le)
            j, hj = choose(xx)
            tj: stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w) == at(j) = L.conjD2(hj)
            fin1: any(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w) == at(k) for k in nat) = by(tj, witness=j)
        fin: implies(~(w in N), any(stop_hit(lambda q: {v for v in a if (X(q, v) == -real(lo)) or (X(q, v) == real(hi))}, w) == at(k) for k in nat)) = auto
    ind: random_var(M, lambda w: (real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) = L.rv_case(sg, gm, c=real(lo) + real(hi))
    cst: random_var(M, Fn[a, real](lambda w: real(lo))) = L.rv_const(sg, c=real(lo))
    rv: random_var(M, lambda w: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo)) = L.rv_sub(sg, ind, cst)
    z00: has_expect(M, P, Fn[a, real](lambda w: real(0)), real(0)) = L.expect_const(pf)
    for w in a:
        e0: X(0, w) == 0 = h0
        e1: real(0) == X(0, w) = by(auto, e0)
    x0: has_expect(M, P, X(0), real(0)) = L.expect_same(z00, e1, p=real(0), q=real(0))
    vv: has_expect(M, P, lambda w: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo), real(0)) = L.stop_bounded_limit(mg, st, nm, nz, fin, bnd, rv, v2, x0)
    ih: has_expect(M, P, lambda w: 1 if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0), P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)})) = L.expect_indicator(pf, gm)
    ik: has_expect(M, P, lambda w: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)), (real(lo) + real(hi)) * P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)})) = L.expect_scale(ih, c=real(lo) + real(hi))
    cl: has_expect(M, P, Fn[a, real](lambda w: real(lo)), real(lo)) = L.expect_const(pf)
    df: has_expect(M, P, lambda w: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo), (real(lo) + real(hi)) * P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) - real(lo)) = L.expect_sub(ik, cl)
    for w in a:
        if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}:
            y: w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}
            a1: (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == real(1) = by(L.if_P1(y))
            a2: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == real(lo) + real(hi) = by(L.if_P1(y))
            m1: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == (real(lo) + real(hi)) * real(1) = by(a1)
            m2: (real(lo) + real(hi)) * real(1) == (real(lo) + real(hi)) = ring
            m3: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) = by(auto, m1, m2, a2)
            eq: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) = by(m3)
        else:
            ny: ~(w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)})
            a1: (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == real(0) = by(L.if_not_P1(ny))
            a2: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == real(0) = by(L.if_not_P1(ny))
            m1: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == (real(lo) + real(hi)) * real(0) = by(a1)
            m2: (real(lo) + real(hi)) * real(0) == real(0) = ring
            m3: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) == ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) = by(auto, m1, m2, a2)
            eq: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) = by(m3)
        eq: (real(lo) + real(hi)) * (real(1) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) == ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo) = auto
    ds: has_expect(M, P, lambda w: ((real(lo) + real(hi)) if w in {v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)} else real(0)) - real(lo), (real(lo) + real(hi)) * P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) - real(lo)) = L.expect_same(df, eq, p=(real(lo) + real(hi)) * P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) - real(lo), q=(real(lo) + real(hi)) * P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) - real(lo))
    u: real(0) == (real(lo) + real(hi)) * P({v for v in a if any((stop_hit(lambda m: {u for u in a if (X(m, u) == -real(lo)) or (X(m, u) == real(hi))}, v) == at(n)) and (X(n, v) == real(hi)) for n in nat)}) - real(lo) = L.expect_unique(vv, ds)
    return linarith(u)

