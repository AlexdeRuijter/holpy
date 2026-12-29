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
