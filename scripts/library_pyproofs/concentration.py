# ruff: noqa: F821
"""Proofs of ``concentration`` theorems: the series form of each bound, with ``exp`` put in."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import Fn, L, auto, by, choose, given, linarith, nat, real, show, theorem
from holpy.pyproof.library import (exp, fact, from_, has_expect, indep, martingale, psum, real_sums,
                                   seq_lim, sequentially, tendsto_real)

a = TypeVar("a")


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
