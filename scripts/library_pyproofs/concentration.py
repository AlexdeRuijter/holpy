# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``concentration`` theorems: the series form of each bound, with ``exp`` put in,
and Chernoff's bound from the expectation of a product of independent variables."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import TConst, TVar
from holpy.pyproof import (Domain, Fn, L, arith, auto, by, choose, given, linarith, nat, real,
                           register_domain, ring, show, theorem)
from holpy.pyproof.library import (exp, fact, from_, has_expect, indep, log, martingale, pprod, psum,
                                   random_var, real_sums, seq_lim, sequentially, sigma_algebra,
                                   tendsto_real)

a = TypeVar("a")

NEW = [
    ("azuma", {"name": "rv_exp", "ty": "thm",
      "vars": {"M": "'a set set", "X": "'a ⇒ real", "t": "real"},
      "prop": "sigma_algebra M ⟶ random_var M X ⟶ random_var M (λw. exp (t * X w))"}),
    ("rv_exp", {"name": "exp_psum", "ty": "thm",
      "vars": {"u": "nat ⇒ real", "t": "real", "n": "nat"},
      "prop": "exp (t * psum u n) = pprod (λi. exp (t * u i)) n"}),
    ("exp_psum", {"name": "expect_exp_sum", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "m": "nat ⇒ real", "t": "real", "n": "nat"},
      "prop": "indep M P X ⟶ (∀i. has_expect M P (λw. exp (t * X i w)) (m i)) ⟶ has_expect M P (λw. exp (t * psum (λi. X i w) n)) (pprod m n)"}),
    ("expect_exp_sum", {"name": "exp_markov", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "S": "'a ⇒ real", "t": "real", "c": "real", "z": "real"},
      "prop": "has_expect M P (λw. exp (t * S w)) z ⟶ random_var M S ⟶ 0 ≤ t ⟶ P ({w. c ≤ S w}) ≤ exp (-(t * c)) * z"}),
    ("exp_markov", {"name": "chernoff", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "m": "nat ⇒ real", "t": "real", "c": "real", "n": "nat"},
      "prop": "indep M P X ⟶ (∀i. has_expect M P (λw. exp (t * X i w)) (m i)) ⟶ 0 ≤ t ⟶ P ({w. c ≤ psum (λi. X i w) n}) ≤ exp (-(t * c)) * pprod m n"}),
    ("chernoff", {"name": "expect_exp_pos", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Y": "'a ⇒ real", "z": "real"},
      "prop": "has_expect M P (λw. exp (Y w)) z ⟶ 0 < z"}),
    ("expect_exp_pos", {"name": "pprod_exp", "ty": "thm",
      "vars": {"b": "real", "n": "nat"},
      "prop": "pprod (λi. exp b) n = exp (of_nat n * b)"}),
    ("pprod_exp", {"name": "chernoff_mean", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "m": "real", "t": "real", "c": "real", "n": "nat"},
      "prop": "indep M P X ⟶ (∀i. has_expect M P (λw. exp (t * X i w)) m) ⟶ 0 ≤ t ⟶ P ({w. of_nat n * c ≤ psum (λi. X i w) n}) ≤ exp (-(of_nat n * (t * c - log m)))"}),
]


@register_domain("set_classes")
def _set_classes(_compiler, _node):
    """``C in set_classes``: ``C`` ranges over the classes of sets of ``'a``."""
    return Domain(TConst("set", TConst("set", TVar("a"))))


@theorem(theory="concentration")
def psum_eq_sum(f: Fn[nat, real], n: nat):
    show(psum(f, Suc(n)) == sum(nat_interval(0, n), f))
    match n:
        case 0:
            a: psum(f, Suc(0)) == psum(f, 0) + f(0) = L.psum_def_2
            b: psum(f, 0) == 0 = L.psum_def_1
            c: sum(nat_interval(0, 0), f) == f(0) = L.sum_sing_natseg
            return linarith(a, b, c)
        case Suc(m):
            ih: psum(f, Suc(m)) == sum(nat_interval(0, m), f) = psum_eq_sum(f, m)
            a: psum(f, Suc(Suc(m))) == psum(f, Suc(m)) + f(Suc(m)) = L.psum_def_2
            c: sum(nat_interval(0, Suc(m)), f) == sum(nat_interval(0, m), f) + f(Suc(m)) = L.sum_from_0_Suc
            assert psum(f, Suc(Suc(m))) == sum(nat_interval(0, Suc(m)), f), by(linarith, ih, a, c)


@theorem(theory="concentration")
def exp_seq_lim(x: real):
    show(seq_lim(psum(lambda k: x ^ k / of_nat(fact(k))), exp(x)))

    def term(k):
        return x ^ k / of_nat(fact(k))

    s: real_sums(lambda k: term(k), exp(x), from_(0)) = L.exp_sums
    lim: tendsto_real(lambda n: sum(from_(0) & nat_interval(0, n), lambda k: term(k)), exp(x), sequentially) = L.real_sums_def(s)
    near: all(implies(0 < e, any(all(implies(N <= n, abs(sum(from_(0) & nat_interval(0, n), lambda k: term(k)) - exp(x)) < e) for n in nat) for N in nat)) for e in real) = L.reallim_sequentially(lim)
    for e in real:
        if 0 < e:
            N, tail = choose(near(e))
            for n in nat:
                if Suc(N) <= n:
                    pred: n == Suc(n - 1) = auto
                    is_suc: any(n == Suc(m) for m in nat) = by(pred, witness=n - 1)
                    m, eq = choose(is_suc)
                    _: N <= m = auto
                    close: abs(sum(from_(0) & nat_interval(0, m), lambda k: term(k)) - exp(x)) < e = tail(m)
                    part: (from_(0) & nat_interval(0, m)) == nat_interval(0, m) = L.from_inter_natseg
                    same: psum(lambda k: term(k), Suc(m)) == sum(nat_interval(0, m), lambda k: term(k)) = L.psum_eq_sum
                    assert abs(psum(lambda k: term(k), n) - exp(x)) < e, by(eq, same, part, close)
            _: any(all(implies(M <= n, abs(psum(lambda k: term(k), n) - exp(x)) < e) for n in nat) for M in nat) = by(witness=Suc(N))
    return L.seq_lim_def


@theorem(theory="concentration")
def hoeffding(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real],
              b: Fn[nat, real], c: Fn[nat, real], n: nat, t: real):
    h1, h2, h3, h4 = given(
        indep(M, P, X), all(all(b(i) <= X(i, w) and X(i, w) <= c(i) for w in a) for i in nat),
        all(has_expect(M, P, X(i), p(i)) for i in nat), 0 <= t)
    show(P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)})
         <= exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))))
    series: seq_lim(psum(lambda k: power(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n)), k) / of_nat(fact(k))),
                    exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n)))) = L.exp_seq_lim
    return L.hoeffding_series(h1, h2, h3, h4, series)


@theorem(theory="concentration")
def azuma(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
          c: Fn[nat, real], n: nat, t: real):
    h1, h2, h3 = given(
        martingale(M, P, F, X),
        all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= t)
    show(P({w for w in a if t <= X(n, w) - X(0, w)})
         <= exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))))
    series: seq_lim(psum(lambda k: power(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n))), k) / of_nat(fact(k))),
                    exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n))))) = L.exp_seq_lim
    return L.azuma_series(h1, h2, h3, series)


# Chernoff's bound.

@theorem(theory="concentration")
def rv_exp(M: Set[Set[a]], X: Fn[a, real], t: real):
    s, x = given(sigma_algebra(M), random_var(M, X))
    show(random_var(M, lambda w: exp(t * X(w))))
    y: random_var(M, lambda w: t * X(w)) = L.rv_scale(s, x)
    for c in real:
        if 0 < c:
            p: 0 < c
            e: exp(log(c)) == c = L.exp_log(p)
            for w in a:
                m: (exp(t * X(w)) <= exp(log(c))) == (t * X(w) <= log(c)) = L.real_exp_mono_le
                m1: (t * X(w) <= log(c)) == (exp(t * X(w)) <= c) = by(arith, m, e)
            q: {w for w in a if t * X(w) <= log(c)} in M = L.rv_le(y)
            r: {w for w in a if exp(t * X(w)) <= c} in M = L.event_same(q, m1)
        else:
            p: ~(0 < c)
            for w in a:
                e: 0 < exp(t * X(w)) = L.real_exp_pos_lt
                m1: False == (exp(t * X(w)) <= c) = by(arith, p, e)
            q: {w for w in a if False} in M = L.event_const(s)
            r: {w for w in a if exp(t * X(w)) <= c} in M = L.event_same(q, m1)
        r: {w for w in a if exp(t * X(w)) <= c} in M = auto
    return L.random_var_def


@theorem(theory="concentration")
def exp_psum(u: Fn[nat, real], t: real, n: nat):
    show(exp(t * psum(u, n)) == pprod(lambda i: exp(t * u(i)), n))
    match n:
        case 0:
            z: psum(u, 0) == 0 = L.psum_def_1
            z1: t * psum(u, 0) == t * 0 == 0 = by(z, ring)
            z2: exp(t * psum(u, 0)) == exp(0) == 1 = by(z1, L.real_exp_0)
            z3: pprod(lambda i: exp(t * u(i)), 0) == 1 = L.pprod_def_1
            r: exp(t * psum(u, 0)) == pprod(lambda i: exp(t * u(i)), 0) = linarith(z2, z3)
        case Suc(k):
            ih: exp(t * psum(u, k)) == pprod(lambda i: exp(t * u(i)), k) = exp_psum(u, t, k)
            z: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            z1: t * psum(u, Suc(k)) == t * (psum(u, k) + u(k)) == t * psum(u, k) + t * u(k) = by(z, ring)
            z2: exp(t * psum(u, Suc(k))) == exp(t * psum(u, k) + t * u(k)) == exp(t * psum(u, k)) * exp(t * u(k)) == pprod(lambda i: exp(t * u(i)), k) * exp(t * u(k)) = by(z1, L.real_exp_add, ih)
            z3: pprod(lambda i: exp(t * u(i)), Suc(k)) == pprod(lambda i: exp(t * u(i)), k) * exp(t * u(k)) = L.pprod_def_2
            r: exp(t * psum(u, Suc(k))) == pprod(lambda i: exp(t * u(i)), Suc(k)) = linarith(z2, z3)


@theorem(theory="concentration")
def expect_exp_sum(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: Fn[nat, real], t: real, n: nat):
    "The exponential moment of a sum of independent variables is the product of theirs."
    x, e = given(indep(M, P, X), all(has_expect(M, P, lambda w: exp(t * X(i, w)), m(i)) for i in nat))
    show(has_expect(M, P, lambda w: exp(t * psum(lambda i: X(i, w), n)), pprod(m, n)))
    for i in nat:
        for w in a:
            p: 0 <= exp(t * X(i, w)) = L.real_exp_pos_le
        for C in set_classes:
            if sigma_algebra(C):
                s: sigma_algebra(C)
                if random_var(C, X(i)):
                    r: random_var(C, X(i))
                    v: random_var(C, lambda w: exp(t * X(i, w))) = rv_exp(s, r)
            v: implies(sigma_algebra(C), implies(random_var(C, X(i)), random_var(C, lambda w: exp(t * X(i, w))))) = auto

    def U(i: nat, w: a):
        return exp(t * X(i, w))

    q: has_expect(M, P, lambda w: pprod(lambda i: exp(t * X(i, w)), n), pprod(m, n)) = L.expect_prod(x, e, p, v, U=U)
    for w in a:

        def u(i: nat):
            return X(i, w)

        z: exp(t * psum(lambda i: X(i, w), n)) == pprod(lambda i: exp(t * X(i, w)), n) = exp_psum(u=u)
        z1: pprod(lambda i: exp(t * X(i, w)), n) == exp(t * psum(lambda i: X(i, w), n)) = linarith(z)
    rr: pprod(m, n) == pprod(m, n) = L.eq_refl
    return L.expect_same(q, z1, rr)


@theorem(theory="concentration")
def exp_markov(M: Set[Set[a]], P: Fn[Set[a], real], S: Fn[a, real], t: real, c: real, z: real):
    "Markov's inequality for ``exp (t * S)``."
    v, s, t0 = given(has_expect(M, P, lambda w: exp(t * S(w)), z), random_var(M, S), 0 <= t)
    show(P({w for w in a if c <= S(w)}) <= exp(-(t * c)) * z)
    hp = L.expect_space(v)
    sg = L.prob_space_sigma(hp)
    for w in a:
        p: 0 <= exp(t * S(w)) = L.real_exp_pos_le
    p1: 0 <= exp(t * c) = L.real_exp_pos_le
    k: exp(t * c) * P({w for w in a if exp(t * c) <= exp(t * S(w))}) <= z = L.markov(v, p, p1)
    a1: {w for w in a if c <= S(w)} in M = L.rv_ge(sg, s)
    a2: {w for w in a if exp(t * c) <= exp(t * S(w))} in M = L.rv_ge(sg, L.expect_rv(v))
    for w in a:
        m1: (w in {w for w in a if c <= S(w)}) == (c <= S(w)) = L.member_collect
        m2: (w in {w for w in a if exp(t * c) <= exp(t * S(w))}) == (exp(t * c) <= exp(t * S(w))) = L.member_collect
        if w in {w for w in a if c <= S(w)}:
            y: w in {w for w in a if c <= S(w)}
            y1: c <= S(w) = by(auto, m1, y)
            y2: 0 <= S(w) - c = linarith(y1)
            y3: 0 <= t * (S(w) - c) = L.real_le_mul(t0, y2)
            y4: t * (S(w) - c) == t * S(w) - t * c = ring
            y5: t * c <= t * S(w) = linarith(y3, y4)
            y6: (exp(t * c) <= exp(t * S(w))) == (t * c <= t * S(w)) = L.real_exp_mono_le
            y7: w in {w for w in a if exp(t * c) <= exp(t * S(w))} = by(auto, m2, y5, y6)
    k1: P({w for w in a if c <= S(w)}) <= P({w for w in a if exp(t * c) <= exp(t * S(w))}) = L.prob_mono(hp, a1, a2, y7)
    k2: exp(t * c) * P({w for w in a if c <= S(w)}) <= exp(t * c) * P({w for w in a if exp(t * c) <= exp(t * S(w))}) = L.real_le_lmul(p1, k1)
    k3: 0 <= z - exp(t * c) * P({w for w in a if c <= S(w)}) = linarith(k, k2)
    e0: 0 <= exp(-(t * c)) = L.real_exp_pos_le
    k4: 0 <= exp(-(t * c)) * (z - exp(t * c) * P({w for w in a if c <= S(w)})) = L.real_le_mul(e0, k3)
    e1: exp(t * c) * exp(-(t * c)) == 1 = L.real_exp_neg_mul
    k5: exp(-(t * c)) * (z - exp(t * c) * P({w for w in a if c <= S(w)})) == exp(-(t * c)) * z - exp(t * c) * exp(-(t * c)) * P({w for w in a if c <= S(w)}) = ring
    k6: exp(t * c) * exp(-(t * c)) * P({w for w in a if c <= S(w)}) == 1 * P({w for w in a if c <= S(w)}) == P({w for w in a if c <= S(w)}) = by(e1, ring)
    return linarith(k4, k5, k6)


@theorem(theory="concentration")
def chernoff(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: Fn[nat, real], t: real, c: real, n: nat):
    "Chernoff's bound for a sum of independent variables."
    x, e, t0 = given(indep(M, P, X), all(has_expect(M, P, lambda w: exp(t * X(i, w)), m(i)) for i in nat), 0 <= t)
    show(P({w for w in a if c <= psum(lambda i: X(i, w), n)}) <= exp(-(t * c)) * pprod(m, n))
    x0 = L.indep_def(x)
    sg = L.prob_space_sigma(L.conjD1(x0))
    xr = L.conjD1(L.conjD2(x0))
    s: random_var(M, lambda w: psum(lambda i: X(i, w), n)) = L.rv_psum(sg, xr)
    v: has_expect(M, P, lambda w: exp(t * psum(lambda i: X(i, w), n)), pprod(m, n)) = expect_exp_sum(x, e)
    return exp_markov(v, s, t0)


@theorem(theory="concentration")
def expect_exp_pos(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[a, real], z: real):
    h = given(has_expect(M, P, lambda w: exp(Y(w)), z))
    show(0 < z)
    hp = L.expect_space(h)
    for w in a:
        p: 0 <= exp(Y(w)) = L.real_exp_pos_le
    z0: 0 <= z = L.expect_nonneg(h, p)
    if z == 0:
        y: z == 0
        h1: has_expect(M, P, lambda w: exp(Y(w)), 0) = by(y, h)
        o: P({w for w in a if exp(Y(w)) == 0}) == 1 = L.expect_zero_ae(h1, p)
        for w in a:
            m1: (w in {w for w in a if exp(Y(w)) == 0}) == (exp(Y(w)) == 0) = L.member_collect
            q: 0 < exp(Y(w)) = L.real_exp_pos_lt
            q1: ~(exp(Y(w)) == 0) = arith(q)
            q2: ~(w in {w for w in a if exp(Y(w)) == 0}) = by(auto, m1, q1)
        o1: P({w for w in a if exp(Y(w)) == 0}) == 0 = L.prob_none(hp, q2)
        bad: False = linarith(o, o1)
    nz: ~(z == 0) = auto
    return arith(z0, nz)


@theorem(theory="concentration")
def pprod_exp(b: real, n: nat):
    show(pprod(lambda i: exp(b), n) == exp(real(n) * b))
    match n:
        case 0:
            z: pprod(lambda i: exp(b), 0) == 1 = L.pprod_def_1
            z1: real(nat(0)) * b == 0 * b == 0 = by(L.real_zero_def, ring)
            z2: exp(real(nat(0)) * b) == exp(0) == 1 = by(z1, L.real_exp_0)
            r: pprod(lambda i: exp(b), 0) == exp(real(nat(0)) * b) = linarith(z, z2)
        case Suc(k):
            ih: pprod(lambda i: exp(b), k) == exp(real(k) * b) = pprod_exp(b, k)
            z: pprod(lambda i: exp(b), Suc(k)) == pprod(lambda i: exp(b), k) * exp(b) = L.pprod_def_2
            sk: Suc(k) == k + 1 = linarith
            rk: real(Suc(k)) * b == real(k + 1) * b == (real(k) + real(nat(1))) * b == (real(k) + 1) * b == real(k) * b + b = by(sk, L.real_of_nat_add, L.real_one_def, ring)
            z1: exp(real(Suc(k)) * b) == exp(real(k) * b + b) == exp(real(k) * b) * exp(b) == pprod(lambda i: exp(b), k) * exp(b) = by(rk, L.real_exp_add, ih)
            r: pprod(lambda i: exp(b), Suc(k)) == exp(real(Suc(k)) * b) = linarith(z, z1)


@theorem(theory="concentration")
def chernoff_mean(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], m: real, t: real, c: real, n: nat):
    "Chernoff's bound for the mean of variables with the same exponential moment ``m``."
    x, e, t0 = given(indep(M, P, X), all(has_expect(M, P, lambda w: exp(t * X(i, w)), m) for i in nat), 0 <= t)
    show(P({w for w in a if real(n) * c <= psum(lambda i: X(i, w), n)}) <= exp(-(real(n) * (t * c - log(m)))))
    e0: has_expect(M, P, lambda w: exp(t * X(0, w)), m) = e
    mp: 0 < m = expect_exp_pos(e0)
    lm: exp(log(m)) == m = L.exp_log(mp)
    for i in nat:
        ei: has_expect(M, P, lambda w: exp(t * X(i, w)), m) = e
        e1: has_expect(M, P, lambda w: exp(t * X(i, w)), exp(log(m))) = by(lm, ei)
    k: P({w for w in a if real(n) * c <= psum(lambda i: X(i, w), n)}) <= exp(-(t * (real(n) * c))) * pprod(lambda i: exp(log(m)), n) = chernoff(x, e1, t0)
    q: pprod(lambda i: exp(log(m)), n) == exp(real(n) * log(m)) = pprod_exp
    r: -(real(n) * (t * c - log(m))) == -(t * (real(n) * c)) + real(n) * log(m) = ring
    r1: exp(-(real(n) * (t * c - log(m)))) == exp(-(t * (real(n) * c)) + real(n) * log(m)) == exp(-(t * (real(n) * c))) * exp(real(n) * log(m)) == exp(-(t * (real(n) * c))) * pprod(lambda i: exp(log(m)), n) = by(r, L.real_exp_add, q)
    return linarith(k, r1)
