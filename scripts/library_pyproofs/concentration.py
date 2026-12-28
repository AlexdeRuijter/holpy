# ruff: noqa: F821, F841, F842  (F841, F842: a step that only states a fact is a local name in pyproof)
"""Proofs of ``concentration`` theorems: the series form of each bound, with ``exp`` put in,
and Chernoff's bound from the expectation of a product of independent variables."""

from __future__ import annotations

from typing import TypeVar

from holpy.kernel.type import NatType, RealType, TConst, TFun, TVar
from holpy.pyproof import (Domain, Fn, L, arith, auto, by, choose, given, linarith, nat, real,
                           register_domain, ring, show, theorem)
from holpy.pyproof.library import (atreal, exp, fact, from_, has_expect, has_real_derivative, indep, log, martingale,
                                   pprod, psum, random_var, real_closed_interval, real_inverse,
                                   real_open_interval, real_sums, seq_lim, sequentially, sigma_algebra,
                                   tendsto_real, within)

a = TypeVar("a")

NEW = [
    ("exp_seq_lim", {"name": "rv_exp", "ty": "thm",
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
    ("chernoff_mean", {"name": "mix_pos", "ty": "thm",
      "vars": {"l": "real", "x": "real"},
      "prop": "0 ≤ l ⟶ l ≤ 1 ⟶ 0 < 1 - l + l * exp x"}),
    ("mix_pos", {"name": "product_le_quarter", "ty": "thm",
      "vars": {"u": "real", "v": "real"},
      "prop": "0 < u + v ⟶ u * v / ((u + v) * (u + v)) ≤ 1 / 4"}),
    ("product_le_quarter", {"name": "mix_derivative", "ty": "thm",
      "vars": {"l": "real", "x": "real"},
      "prop": "has_real_derivative (λt. 1 - l + l * exp t) (l * exp x) (atreal x)"}),
    ("mix_derivative", {"name": "mix_slope_derivative", "ty": "thm",
      "vars": {"l": "real", "x": "real"},
      "prop": "0 ≤ l ⟶ l ≤ 1 ⟶ has_real_derivative (λt. l * exp t / (1 - l + l * exp t) - l - 1 / 4 * t) ((l * exp x * (1 - l + l * exp x) - l * exp x * (l * exp x)) / (1 - l + l * exp x) ^ (2::nat) - 0 - 1 / 4 * 1) (atreal x)"}),
    ("mix_slope_derivative", {"name": "mix_slope_ratio", "ty": "thm",
      "vars": {"A": "real", "B": "real", "p": "real", "q": "real"},
      "prop": "p = A * B ⟶ q = (A + B) * (A + B) ⟶ 0 < A + B ⟶ p / q - 0 - 1 / 4 * 1 ≤ 0"}),
    ("mix_slope_ratio", {"name": "mix_slope_le", "ty": "thm",
      "vars": {"l": "real", "x": "real"},
      "prop": "0 ≤ l ⟶ l ≤ 1 ⟶ 0 ≤ x ⟶ l * exp x / (1 - l + l * exp x) - l - 1 / 4 * x ≤ 0"}),
    ("mix_slope_le", {"name": "log_derivative_chain", "ty": "thm",
      "vars": {"f": "real ⇒ real", "f1": "real", "x": "real"},
      "prop": "has_real_derivative f f1 (atreal x) ⟶ 0 < f x ⟶ has_real_derivative (λt. log (f t)) (f1 * real_inverse (f x)) (atreal x)"}),
    ("log_derivative_chain", {"name": "log_mix_le", "ty": "thm",
      "vars": {"l": "real", "x": "real"},
      "prop": "0 ≤ l ⟶ l ≤ 1 ⟶ 0 ≤ x ⟶ log (1 - l + l * exp x) - l * x - 1 / 8 * (x * x) ≤ 0"}),
    ("log_mix_le", {"name": "two_point_exp", "ty": "thm",
      "vars": {"l": "real", "h": "real"},
      "prop": "0 ≤ l ⟶ l ≤ 1 ⟶ 0 ≤ h ⟶ (1 - l) * exp (-(l * h)) + l * exp ((1 - l) * h) ≤ exp (1 / 8 * (h * h))"}),
    ("two_point_exp", {"name": "exp_chord", "ty": "thm",
      "vars": {"a": "real", "b": "real", "s": "real", "w": "real", "y": "real"},
      "prop": "w * (b - a) = 1 ⟶ a ≤ y ⟶ y ≤ b ⟶ 0 ≤ w ⟶ exp (s * y) ≤ (b - y) * w * exp (s * a) + (y - a) * w * exp (s * b)"}),
    ("exp_chord", {"name": "hoeffding_lemma", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "Y": "'a ⇒ real", "lo": "real", "hi": "real", "s": "real"},
      "prop": "has_expect M P Y 0 ⟶ (∀x. lo ≤ Y x) ⟶ (∀x. Y x ≤ hi) ⟶ 0 ≤ s ⟶ (∃m. has_expect M P (λx. exp (s * Y x)) m ∧ m ≤ exp (1 / 8 * (s * (hi - lo) * (s * (hi - lo)))))"}),
    ("hoeffding_lemma", {"name": "choose_reals", "ty": "thm",
      "vars": {"R": "nat ⇒ real ⇒ bool"},
      "prop": "(∀i. ∃y. R i y) ⟶ (∃f. ∀i. R i (f i))"}),
    ("choose_reals", {"name": "pprod_le", "ty": "thm",
      "vars": {"u": "nat ⇒ real", "v": "nat ⇒ real", "n": "nat"},
      "prop": "(∀i. 0 ≤ u i) ⟶ (∀i. u i ≤ v i) ⟶ pprod u n ≤ pprod v n"}),
    ("pprod_le", {"name": "hoeffding_pos", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "X": "nat ⇒ 'a ⇒ real", "p": "nat ⇒ real", "b": "nat ⇒ real", "c": "nat ⇒ real", "n": "nat", "t": "real", "S": "real"},
      "prop": "indep M P X ⟶ (∀i. ∀w. b i ≤ X i w ∧ X i w ≤ c i) ⟶ (∀i. has_expect M P (X i) (p i)) ⟶ 0 ≤ t ⟶ S = psum (λi. (c i - b i) ^ (2::nat)) n ⟶ 0 < S ⟶ P ({w. t ≤ psum (λi. X i w - p i) n}) ≤ exp (-(2 * t ^ (2::nat) / S))"}),
    ("hoeffding_pos", {"name": "exp_chord_symmetric", "ty": "thm",
      "vars": {"c": "real", "s": "real"},
      "prop": "0 ≤ c ⟶ 0 ≤ s ⟶ (∃B. ∀d. -c ≤ d ∧ d ≤ c ⟶ exp (s * d) ≤ 1 / 2 * (exp (-(s * c)) + exp (s * c)) + B * d)"}),
    ("exp_chord_symmetric", {"name": "cosh_le", "ty": "thm",
      "vars": {"c": "real", "s": "real"},
      "prop": "0 ≤ c ⟶ 0 ≤ s ⟶ 1 / 2 * (exp (-(s * c)) + exp (s * c)) ≤ exp (1 / 2 * (s * c * (s * c)))"}),
    ("cosh_le", {"name": "if_sum_shift", "ty": "thm",
      "vars": {"q": "bool", "x": "real", "y": "real", "c": "real"},
      "prop": "(if q then x else 0) - (if q then y else 0) + c * (if q then 1 else 0) = (if q then x - y + c else 0)"}),
    ("if_sum_shift", {"name": "martingale_orthogonal", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "U": "'a ⇒ real", "k": "nat", "c": "real", "p": "real"},
      "prop": "martingale M P F X ⟶ (∀w. abs (X (Suc k) w - X k w) ≤ c) ⟶ random_var (F k) U ⟶ (∀w. 0 ≤ U w) ⟶ has_expect M P U p ⟶ 0 ≤ c ⟶ has_expect M P (λw. U w * (X (Suc k) w - X k w)) 0"}),
    ("martingale_orthogonal", {"name": "increment_bound", "ty": "thm",
      "vars": {"X": "nat ⇒ 'a ⇒ real", "c": "nat ⇒ real", "n": "nat", "w": "'a"},
      "prop": "(∀i. ∀v. abs (X (Suc i) v - X i v) ≤ c i) ⟶ abs (X n w - X 0 w) ≤ psum c n"}),
    ("increment_bound", {"name": "azuma_zero", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "c": "nat ⇒ real", "s": "real"},
      "prop": "martingale M P F X ⟶ (∀k. ∀w. abs (X (Suc k) w - X k w) ≤ c k) ⟶ 0 ≤ s ⟶ (∃z. has_expect M P (λw. exp (s * (X 0 w - X 0 w))) z ∧ z ≤ exp (s * s / 2 * psum (λi. c i ^ (2::nat)) 0))"}),
    ("azuma_zero", {"name": "azuma_step", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "c": "nat ⇒ real", "s": "real", "k": "nat"},
      "prop": "martingale M P F X ⟶ (∀k1. ∀w. abs (X (Suc k1) w - X k1 w) ≤ c k1) ⟶ 0 ≤ s ⟶ (∃z. has_expect M P (λw. exp (s * (X k w - X 0 w))) z ∧ z ≤ exp (s * s / 2 * psum (λi. c i ^ (2::nat)) k)) ⟶ (∃z. has_expect M P (λw. exp (s * (X (Suc k) w - X 0 w))) z ∧ z ≤ exp (s * s / 2 * psum (λi. c i ^ (2::nat)) (Suc k)))"}),
    ("azuma_step", {"name": "azuma_moment", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "c": "nat ⇒ real", "s": "real", "n": "nat"},
      "prop": "martingale M P F X ⟶ (∀k. ∀w. abs (X (Suc k) w - X k w) ≤ c k) ⟶ 0 ≤ s ⟶ (∃z. has_expect M P (λw. exp (s * (X n w - X 0 w))) z ∧ z ≤ exp (s * s / 2 * psum (λi. c i ^ (2::nat)) n))"}),
    ("azuma_moment", {"name": "azuma_pos", "ty": "thm",
      "vars": {"M": "'a set set", "P": "'a set ⇒ real", "F": "nat ⇒ 'a set set", "X": "nat ⇒ 'a ⇒ real", "c": "nat ⇒ real", "n": "nat", "t": "real", "S": "real"},
      "prop": "martingale M P F X ⟶ (∀k. ∀w. abs (X (Suc k) w - X k w) ≤ c k) ⟶ 0 ≤ t ⟶ S = psum (λi. c i ^ (2::nat)) n ⟶ 0 < S ⟶ P ({w. t ≤ X n w - X 0 w}) ≤ exp (-(t ^ (2::nat) / (2 * S)))"}),
]


@register_domain("real_functions")
def _real_functions(_compiler, _node):
    """``g in real_functions``: ``g`` ranges over the functions from the reals to the reals."""
    return Domain(TFun(RealType, RealType))


@register_domain("real_sequences")
def _real_sequences(_compiler, _node):
    """``f in real_sequences``: ``f`` ranges over the sequences of reals."""
    return Domain(TFun(NatType, RealType))


@register_domain("real_sets")
def _real_sets(_compiler, _node):
    """``s in real_sets``: ``s`` ranges over the sets of reals."""
    return Domain(TConst("set", RealType))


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


@theorem(theory="concentration")
def mix_pos(l: real, x: real):
    h1, h2 = given(0 <= l, l <= 1)
    show(0 < (1 - l) + l * exp(x))
    e: 0 < exp(x) = L.real_exp_pos_lt
    if l == 1:
        y: l == 1
        z0: l * exp(x) == 1 * exp(x) == exp(x) = by(y, ring)
        z: (1 - l) + l * exp(x) == exp(x) = linarith(z0, y)
        r: 0 < (1 - l) + l * exp(x) = linarith(z, e)
    else:
        n: ~(l == 1)
        p: 0 < 1 - l = arith(n, h2)
        e0: 0 <= exp(x) = linarith(e)
        q: 0 <= l * exp(x) = L.real_le_mul(h1, e0)
        r: 0 < (1 - l) + l * exp(x) = linarith(p, q)
    r: 0 < (1 - l) + l * exp(x) = auto


@theorem(theory="concentration")
def product_le_quarter(u: real, v: real):
    h = given(0 < u + v)
    show(u * v / ((u + v) * (u + v)) <= real(1) / 4)
    s: 0 <= (u - v) * (u - v) = L.real_le_square
    sq: (u - v) * (u - v) == (u + v) * (u + v) - 4 * (u * v) = ring
    a: u * v <= real(1) / 4 * ((u + v) * (u + v)) = linarith(s, sq)
    d: 0 < (u + v) * (u + v) = L.real_lt_mul(h, h)
    e: (u * v / ((u + v) * (u + v)) <= real(1) / 4) == (u * v <= real(1) / 4 * ((u + v) * (u + v))) = L.real_le_ldiv_eq(d)
    return by(auto, e, a)


@theorem(theory="concentration")
def mix_derivative(l: real, x: real):
    show(has_real_derivative(lambda t: (1 - l) + l * exp(t), l * exp(x), atreal(x)))
    e: has_real_derivative(exp, exp(x), atreal(x)) = L.has_real_derivative_exp
    le: has_real_derivative(lambda t: l * exp(t), l * exp(x), atreal(x)) = L.has_real_derivative_lmul_atreal(e)
    k: has_real_derivative(lambda t: 1 - l, 0, atreal(x)) = L.has_real_derivative_const
    s: has_real_derivative(lambda t: (1 - l) + l * exp(t), 0 + l * exp(x), atreal(x)) = L.has_real_derivative_add(k, le)
    z: 0 + l * exp(x) == l * exp(x) = ring
    return by(z, s)


@theorem(theory="concentration")
def mix_slope_derivative(l: real, x: real):
    h1, h2 = given(0 <= l, l <= 1)
    show(has_real_derivative(lambda t: l * exp(t) / ((1 - l) + l * exp(t)) - l - real(1) / 4 * t,
         (l * exp(x) * ((1 - l) + l * exp(x)) - l * exp(x) * (l * exp(x))) / power((1 - l) + l * exp(x), 2) - 0 - real(1) / 4 * 1, atreal(x)))
    e: has_real_derivative(exp, exp(x), atreal(x)) = L.has_real_derivative_exp
    le: has_real_derivative(lambda t: l * exp(t), l * exp(x), atreal(x)) = L.has_real_derivative_lmul_atreal(e)
    d: has_real_derivative(lambda t: (1 - l) + l * exp(t), l * exp(x), atreal(x)) = mix_derivative
    p: 0 < (1 - l) + l * exp(x) = mix_pos(h1, h2)
    nz: ~((1 - l) + l * exp(x) == 0) = arith(p)
    q: has_real_derivative(lambda t: l * exp(t) / ((1 - l) + l * exp(t)),
         (l * exp(x) * ((1 - l) + l * exp(x)) - l * exp(x) * (l * exp(x))) / power((1 - l) + l * exp(x), 2), atreal(x)) = L.has_real_derivative_div_atreal(le, d, nz)
    c: has_real_derivative(lambda t: l, 0, atreal(x)) = L.has_real_derivative_const
    i: has_real_derivative(lambda t: t, 1, atreal(x)) = L.has_real_derivative_id
    qi: has_real_derivative(lambda t: real(1) / 4 * t, real(1) / 4 * 1, atreal(x)) = L.has_real_derivative_lmul_atreal(i)
    s: has_real_derivative(lambda t: l * exp(t) / ((1 - l) + l * exp(t)) - l,
         (l * exp(x) * ((1 - l) + l * exp(x)) - l * exp(x) * (l * exp(x))) / power((1 - l) + l * exp(x), 2) - 0, atreal(x)) = L.has_real_derivative_sub(q, c)
    return L.has_real_derivative_sub(s, qi)


@theorem(theory="concentration")
def mix_slope_ratio(A: real, B: real, p: real, q: real):
    h1, h2, h3 = given(p == A * B, q == (A + B) * (A + B), 0 < A + B)
    show(p / q - 0 - real(1) / 4 * 1 <= 0)
    k: A * B / ((A + B) * (A + B)) <= real(1) / 4 = product_le_quarter(h3)
    a1: p / q == (A * B) / q == (A * B) / q = by(h1, L.eq_refl)
    a2: (A * B) / q == (A * B) / ((A + B) * (A + B)) == (A * B) / ((A + B) * (A + B)) = by(h2, L.eq_refl)
    return linarith(k, a1, a2)


@theorem(theory="concentration")
def mix_slope_le(l: real, x: real):
    h1, h2, h3 = given(0 <= l, l <= 1, 0 <= x)
    show(l * exp(x) / ((1 - l) + l * exp(x)) - l - real(1) / 4 * x <= 0)
    n0: l * exp(0) == l * 1 == l = by(L.real_exp_0, ring)
    d0: (1 - l) + l * exp(0) == 1 = linarith(n0)
    z1: l * exp(0) / ((1 - l) + l * exp(0)) == l / ((1 - l) + l) == l / ((1 - l) + l) = by(n0, L.eq_refl)
    d1: (1 - l) + l == 1 = ring
    z2: l / ((1 - l) + l) == l / 1 == l = by(d1, L.real_div_1)
    z4: l * exp(0) / ((1 - l) + l * exp(0)) == l = linarith(z1, z2)
    q0: real(1) / 4 * 0 == 0 = ring
    g00: l * exp(0) / ((1 - l) + l * exp(0)) - l - real(1) / 4 * 0 == 0 = arith(z4, q0)
    if x == 0:
        y: x == 0
        r: l * exp(x) / ((1 - l) + l * exp(x)) - l - real(1) / 4 * x <= 0 = by(auto, y, g00)
    else:
        n: ~(x == 0)
        lt: 0 < x = arith(n, h3)

        def f(t: real):
            return l * exp(t) / ((1 - l) + l * exp(t)) - l - real(1) / 4 * t

        def f1(t: real):
            return (l * exp(t) * ((1 - l) + l * exp(t)) - l * exp(t) * (l * exp(t))) / power((1 - l) + l * exp(t), 2) - 0 - real(1) / 4 * 1

        for t in real:
            if t in real_closed_interval(0, x):
                d: has_real_derivative(lambda s: f(s), f1(t), atreal(t)) = mix_slope_derivative(h1, h2, x=t)
                w: has_real_derivative(lambda s: f(s), f1(t), within(atreal(t), real_closed_interval(0, x))) = L.has_real_derivative_atreal_within(d)
        m: any(z in real_open_interval(0, x) and f(x) - f(0) == f1(z) * (x - 0) for z in real) = L.real_mvt_simple(lt, w)
        z, hz = choose(m)
        p: 0 < (1 - l) + l * exp(z) = mix_pos(h1, h2)
        u: l * exp(z) * ((1 - l) + l * exp(z)) - l * exp(z) * (l * exp(z)) == (l * exp(z)) * (1 - l) = ring
        sq: power((1 - l) + l * exp(z), 2) == (l * exp(z) + (1 - l)) * (l * exp(z) + (1 - l)) = by(L.real_pow_2, ring)
        pp: 0 < l * exp(z) + (1 - l) = linarith(p)
        k: (l * exp(z) * ((1 - l) + l * exp(z)) - l * exp(z) * (l * exp(z))) / power((1 - l) + l * exp(z), 2) - 0 - real(1) / 4 * 1 <= 0 = mix_slope_ratio(u, sq, pp)
        neg: 0 <= -(f1(z)) = linarith(k)
        xm: 0 <= x - 0 = linarith(h3)
        mm: 0 <= -(f1(z)) * (x - 0) = L.real_le_mul(neg, xm)
        mm2: -(f1(z)) * (x - 0) == -(f1(z) * (x - 0)) = ring
        fz: f(0) == 0 = by(auto, g00)
        hz2: f(x) - f(0) == f1(z) * (x - 0) = L.conjD2(hz)
        fx: f(x) <= 0 = linarith(mm, mm2, fz, hz2)
        r: l * exp(x) / ((1 - l) + l * exp(x)) - l - real(1) / 4 * x <= 0 = fx
    r: l * exp(x) / ((1 - l) + l * exp(x)) - l - real(1) / 4 * x <= 0 = auto


@theorem(theory="concentration")
def log_derivative_chain(f: Fn[real, real], f1: real, x: real):
    h1, h2 = given(has_real_derivative(f, f1, atreal(x)), 0 < f(x))
    show(has_real_derivative(lambda t: log(f(t)), f1 * real_inverse(f(x)), atreal(x)))
    for y in real:
        if 0 < y:
            p: 0 < y
            d: has_real_derivative(log, real_inverse(y), atreal(y)) = L.has_real_derivative_log(p)
    q: all(implies(0 < y, has_real_derivative(log, real_inverse(y), atreal(y))) for y in real) = d
    c: (all(all(implies(has_real_derivative(f, f1, within(atreal(z), s)), implies(0 < f(z),
            has_real_derivative(lambda t: log(f(t)), f1 * real_inverse(f(z)), within(atreal(z), s)))) for s in real_sets) for z in real)
        and all(implies(has_real_derivative(f, f1, atreal(z)), implies(0 < f(z),
            has_real_derivative(lambda t: log(f(t)), f1 * real_inverse(f(z)), atreal(z)))) for z in real)) = L.has_real_derivative_chain(q)
    d = L.conjD2(c)
    return by(d, h1, h2)


@theorem(theory="concentration")
def log_mix_le(l: real, x: real):
    h1, h2, h3 = given(0 <= l, l <= 1, 0 <= x)
    show(log((1 - l) + l * exp(x)) - l * x - real(1) / 8 * (x * x) <= 0)
    e0: exp(0) == 1 = L.real_exp_0
    n0: l * exp(0) == l * 1 == l = by(L.real_exp_0, ring)
    d0: (1 - l) + l * exp(0) == 1 = linarith(n0)
    l0: log((1 - l) + l * exp(0)) == log(1) == 0 = by(d0, L.log_1)
    q0: l * 0 == 0 = ring
    q1: real(1) / 8 * (0 * 0) == 0 = ring
    if x == 0:
        y: x == 0
        g00: log((1 - l) + l * exp(0)) - l * 0 - real(1) / 8 * (0 * 0) == 0 = arith(l0, q0, q1)
        r: log((1 - l) + l * exp(x)) - l * x - real(1) / 8 * (x * x) <= 0 = by(auto, y, g00)
    else:
        n: ~(x == 0)
        lt: 0 < x = arith(n, h3)

        def f(t: real):
            return log((1 - l) + l * exp(t)) - l * t - real(1) / 8 * (t * t)

        def f1(t: real):
            return l * exp(t) * real_inverse((1 - l) + l * exp(t)) - l * 1 - real(1) / 8 * (t * 1 + 1 * t)

        for t in real:
            if t in real_closed_interval(0, x):
                dd: has_real_derivative(lambda s: (1 - l) + l * exp(s), l * exp(t), atreal(t)) = mix_derivative
                p: 0 < (1 - l) + l * exp(t) = mix_pos(h1, h2)
                a: has_real_derivative(lambda s: log((1 - l) + l * exp(s)), l * exp(t) * real_inverse((1 - l) + l * exp(t)), atreal(t)) = log_derivative_chain(dd, p)
                i: has_real_derivative(lambda s: s, 1, atreal(t)) = L.has_real_derivative_id
                b: has_real_derivative(lambda s: l * s, l * 1, atreal(t)) = L.has_real_derivative_lmul_atreal(i)
                m: has_real_derivative(lambda s: s * s, t * 1 + 1 * t, atreal(t)) = L.has_real_derivative_mul_atreal(i, i)
                m2: has_real_derivative(lambda s: real(1) / 8 * (s * s), real(1) / 8 * (t * 1 + 1 * t), atreal(t)) = L.has_real_derivative_lmul_atreal(m)
                s1: has_real_derivative(lambda s: log((1 - l) + l * exp(s)) - l * s, l * exp(t) * real_inverse((1 - l) + l * exp(t)) - l * 1, atreal(t)) = L.has_real_derivative_sub(a, b)
                s2: has_real_derivative(lambda s: f(s), f1(t), atreal(t)) = L.has_real_derivative_sub(s1, m2)
                w: has_real_derivative(lambda s: f(s), f1(t), within(atreal(t), real_closed_interval(0, x))) = L.has_real_derivative_atreal_within(s2)
        mv: any(z in real_open_interval(0, x) and f(x) - f(0) == f1(z) * (x - 0) for z in real) = L.real_mvt_simple(lt, w)
        z, hz = choose(mv)
        zi: z in real_open_interval(0, x) = L.conjD1(hz)
        zb: 0 < z and z < x = by(auto, L.in_real_open_interval, zi)
        z0: 0 <= z = arith(zb)
        g: l * exp(z) / ((1 - l) + l * exp(z)) - l - real(1) / 4 * z <= 0 = mix_slope_le(h1, h2, z0)
        dv: l * exp(z) / ((1 - l) + l * exp(z)) == l * exp(z) * real_inverse((1 - l) + l * exp(z)) = L.real_divide_def
        v: f1(z) <= 0 = arith(g, dv)
        neg: 0 <= -(f1(z)) = linarith(v)
        xm: 0 <= x - 0 = linarith(h3)
        mm: 0 <= -(f1(z)) * (x - 0) = L.real_le_mul(neg, xm)
        mm2: -(f1(z)) * (x - 0) == -(f1(z) * (x - 0)) = ring
        g00: log((1 - l) + l * exp(0)) - l * 0 - real(1) / 8 * (0 * 0) == 0 = arith(l0, q0, q1)
        fz: f(0) == 0 = by(auto, g00)
        hz2: f(x) - f(0) == f1(z) * (x - 0) = L.conjD2(hz)
        fx: f(x) <= 0 = linarith(mm, mm2, fz, hz2)
        r: log((1 - l) + l * exp(x)) - l * x - real(1) / 8 * (x * x) <= 0 = fx
    r: log((1 - l) + l * exp(x)) - l * x - real(1) / 8 * (x * x) <= 0 = auto


@theorem(theory="concentration")
def two_point_exp(l: real, h: real):
    "``(1 - l) exp (-l h) + l exp ((1 - l) h) <= exp (h^2 / 8)``."
    h1, h2, h3 = given(0 <= l, l <= 1, 0 <= h)
    show((1 - l) * exp(-(l * h)) + l * exp((1 - l) * h) <= exp(real(1) / 8 * (h * h)))
    p: 0 < (1 - l) + l * exp(h) = mix_pos(h1, h2)
    q: log((1 - l) + l * exp(h)) - l * h - real(1) / 8 * (h * h) <= 0 = log_mix_le(h1, h2, h3)
    q1: log((1 - l) + l * exp(h)) <= l * h + real(1) / 8 * (h * h) = linarith(q)
    m: (exp(log((1 - l) + l * exp(h))) <= exp(l * h + real(1) / 8 * (h * h))) == (log((1 - l) + l * exp(h)) <= l * h + real(1) / 8 * (h * h)) = L.real_exp_mono_le
    m1: exp(log((1 - l) + l * exp(h))) <= exp(l * h + real(1) / 8 * (h * h)) = by(auto, m, q1)
    el: exp(log((1 - l) + l * exp(h))) == (1 - l) + l * exp(h) = L.exp_log(p)
    m2: (1 - l) + l * exp(h) <= exp(l * h + real(1) / 8 * (h * h)) = by(el, m1)
    e0: 0 <= exp(-(l * h)) = L.real_exp_pos_le
    m3: exp(-(l * h)) * ((1 - l) + l * exp(h)) <= exp(-(l * h)) * exp(l * h + real(1) / 8 * (h * h)) = L.real_le_lmul(e0, m2)
    r: (1 - l) * h == h + -(l * h) = ring
    a1: exp((1 - l) * h) == exp(h + -(l * h)) == exp(h) * exp(-(l * h)) = by(r, L.real_exp_add)
    a2: exp(l * h + real(1) / 8 * (h * h)) == exp(l * h) * exp(real(1) / 8 * (h * h)) = L.real_exp_add
    a3: exp(l * h) * exp(-(l * h)) == 1 = L.real_exp_neg_mul
    b1: (1 - l) * exp(-(l * h)) + l * exp((1 - l) * h) == (1 - l) * exp(-(l * h)) + l * (exp(h) * exp(-(l * h))) == exp(-(l * h)) * ((1 - l) + l * exp(h)) = by(a1, ring)
    b2: exp(-(l * h)) * exp(l * h + real(1) / 8 * (h * h)) == exp(-(l * h)) * (exp(l * h) * exp(real(1) / 8 * (h * h))) == exp(-(l * h)) * (exp(l * h) * exp(real(1) / 8 * (h * h))) = by(a2, L.eq_refl)
    b3: exp(-(l * h)) * (exp(l * h) * exp(real(1) / 8 * (h * h))) == (exp(l * h) * exp(-(l * h))) * exp(real(1) / 8 * (h * h)) = ring
    b4: (exp(l * h) * exp(-(l * h))) * exp(real(1) / 8 * (h * h)) == 1 * exp(real(1) / 8 * (h * h)) == exp(real(1) / 8 * (h * h)) = by(a3, ring)
    return linarith(b1, m3, b2, b3, b4)


@theorem(theory="concentration")
def exp_chord(a: real, b: real, s: real, w: real, y: real):
    "``exp`` lies below its chord."
    h1, h2, h3, h4 = given(w * (b - a) == 1, a <= y, y <= b, 0 <= w)
    show(exp(s * y) <= ((b - y) * w) * exp(s * a) + ((y - a) * w) * exp(s * b))
    u0: 0 <= b - y = linarith(h3)
    v0: 0 <= y - a = linarith(h2)
    u: 0 <= (b - y) * w = L.real_le_mul(u0, h4)
    v: 0 <= (y - a) * w = L.real_le_mul(v0, h4)
    e: 0 <= exp(s * y) = L.real_exp_pos_le
    ta: 1 + (s * a - s * y) <= exp(s * a - s * y) = L.real_exp_le_x
    tb: 1 + (s * b - s * y) <= exp(s * b - s * y) = L.real_exp_le_x
    ga: exp(s * y) * (1 + (s * a - s * y)) <= exp(s * y) * exp(s * a - s * y) = L.real_le_lmul(e, ta)
    gb: exp(s * y) * (1 + (s * b - s * y)) <= exp(s * y) * exp(s * b - s * y) = L.real_le_lmul(e, tb)
    ra: s * a == s * y + (s * a - s * y) = ring
    rb: s * b == s * y + (s * b - s * y) = ring
    ea: exp(s * a) == exp(s * y + (s * a - s * y)) == exp(s * y) * exp(s * a - s * y) = by(ra, L.real_exp_add)
    eb: exp(s * b) == exp(s * y + (s * b - s * y)) == exp(s * y) * exp(s * b - s * y) = by(rb, L.real_exp_add)
    la: exp(s * y) * (1 + (s * a - s * y)) <= exp(s * a) = linarith(ga, ea)
    lb: exp(s * y) * (1 + (s * b - s * y)) <= exp(s * b) = linarith(gb, eb)
    ma: ((b - y) * w) * (exp(s * y) * (1 + (s * a - s * y))) <= ((b - y) * w) * exp(s * a) = L.real_le_lmul(u, la)
    mb: ((y - a) * w) * (exp(s * y) * (1 + (s * b - s * y))) <= ((y - a) * w) * exp(s * b) = L.real_le_lmul(v, lb)
    k: ((b - y) * w) * (exp(s * y) * (1 + (s * a - s * y))) + ((y - a) * w) * (exp(s * y) * (1 + (s * b - s * y))) == exp(s * y) * (w * (b - a)) + exp(s * y) * s * (w * (b - a)) * y - exp(s * y) * s * y * (w * (b - a)) = ring
    k2: exp(s * y) * (w * (b - a)) + exp(s * y) * s * (w * (b - a)) * y - exp(s * y) * s * y * (w * (b - a)) == exp(s * y) * 1 + exp(s * y) * s * 1 * y - exp(s * y) * s * y * 1 == exp(s * y) * 1 + exp(s * y) * s * 1 * y - exp(s * y) * s * y * 1 = by(h1, L.eq_refl)
    k3: exp(s * y) * 1 + exp(s * y) * s * 1 * y - exp(s * y) * s * y * 1 == exp(s * y) = ring
    return linarith(ma, mb, k, k2, k3)


@theorem(theory="concentration")
def hoeffding_lemma(M: Set[Set[a]], P: Fn[Set[a], real], Y: Fn[a, real], lo: real, hi: real, s: real):
    "Hoeffding's lemma."
    h1, h2, h3, h4 = given(has_expect(M, P, Y, 0), all(lo <= Y(x) for x in a), all(Y(x) <= hi for x in a), 0 <= s)
    show(any(has_expect(M, P, lambda x: exp(s * Y(x)), m) and m <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) for m in real))
    hp = L.expect_space(h1)
    sg = L.prob_space_sigma(hp)
    yr = L.expect_rv(h1)
    v: random_var(M, lambda x: exp(s * Y(x))) = L.rv_exp(sg, yr)
    for x in a:
        p0: 0 <= exp(s * Y(x)) = L.real_exp_pos_le
        lw: -(exp(s * hi)) <= exp(s * Y(x)) = linarith(p0, L.real_exp_pos_le(x=s * hi))
        q3: Y(x) <= hi = h3
        sy: s * Y(x) <= s * hi = L.real_le_lmul(h4, q3)
        mm: (exp(s * Y(x)) <= exp(s * hi)) == (s * Y(x) <= s * hi) = L.real_exp_mono_le
        up: exp(s * Y(x)) <= exp(s * hi) = by(auto, mm, sy)
    ex = L.expect_bounded(hp, v, lw, up)
    m, hm = choose(ex)
    cl: has_expect(M, P, lambda x: lo, lo) = L.expect_const(hp)
    ch: has_expect(M, P, lambda x: hi, hi) = L.expect_const(hp)
    a0: lo <= 0 = L.expect_mono(cl, h1, h2)
    b0: 0 <= hi = L.expect_mono(h1, ch, h3)
    if lo == hi:
        y: lo == hi
        for x in a:
            q2: lo <= Y(x) = h2
            q3: Y(x) <= hi = h3
            yz: Y(x) == 0 = arith(q2, q3, a0, b0, y)
            y0: s * Y(x) == s * 0 == 0 = by(yz, ring)
            e1: exp(s * Y(x)) == exp(0) == 1 = by(y0, L.real_exp_0)
            e2: 1 == exp(s * Y(x)) = linarith(e1)
        one: has_expect(M, P, lambda x: real(1), 1) = L.expect_const(hp)
        rr: real(1) == 1 = L.eq_refl
        one2: has_expect(M, P, lambda x: exp(s * Y(x)), 1) = L.expect_same(one, e2, rr)
        sq: 0 <= (s * (hi - lo)) * (s * (hi - lo)) = L.real_le_square
        sq2: 0 <= real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo))) = linarith(sq)
        mo: (exp(0) <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo))))) == (0 <= real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = L.real_exp_mono_le
        mo1: exp(0) <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = by(auto, mo, sq2)
        e0: exp(0) == 1 = L.real_exp_0
        le: 1 <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = linarith(mo1, e0)
        both: has_expect(M, P, lambda x: exp(s * Y(x)), 1) and 1 <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = L.conjI(one2, le)
        goal: any(has_expect(M, P, lambda x: exp(s * Y(x)), m) and m <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) for m in real) = by(both, witness=real(1))
    else:
        n: ~(lo == hi)
        d0: 0 < hi - lo = arith(n, a0, b0)
        nz: ~(hi - lo == 0) = arith(d0)
        w1: real_inverse(hi - lo) * (hi - lo) == 1 = L.real_mul_linv(nz)
        w2: real_inverse(hi - lo) * (hi - lo) == 1 = w1
        wp: 0 < real_inverse(hi - lo) = L.real_lt_inv(d0)
        w0: 0 <= real_inverse(hi - lo) = linarith(wp)
        for x in a:
            q2: lo <= Y(x) = h2
            q3: Y(x) <= hi = h3
            c: exp(s * Y(x)) <= ((hi - Y(x)) * real_inverse(hi - lo)) * exp(s * lo) + ((Y(x) - lo) * real_inverse(hi - lo)) * exp(s * hi) = exp_chord(w2, q2, q3, w0)
            c2: ((hi - Y(x)) * real_inverse(hi - lo)) * exp(s * lo) + ((Y(x) - lo) * real_inverse(hi - lo)) * exp(s * hi) == real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)) + (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * Y(x) = ring
            up2: exp(s * Y(x)) <= real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)) + (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * Y(x) = linarith(c, c2)
        k1: has_expect(M, P, lambda x: real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)), real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi))) = L.expect_const(hp)
        k2: has_expect(M, P, lambda x: (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * Y(x), (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * 0) = L.expect_scale(h1)
        k3: has_expect(M, P, lambda x: real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)) + (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * Y(x),
             real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)) + (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * 0) = L.expect_add(k1, k2)
        le: m <= real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)) + (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * 0 = L.expect_mono(hm, k3, up2)
        l0: 0 <= -(lo) = linarith(a0)
        l1: 0 <= -(lo) * real_inverse(hi - lo) = L.real_le_mul(l0, w0)
        l2: -(lo) * real_inverse(hi - lo) == -(lo * real_inverse(hi - lo)) = ring
        lpos: 0 <= -(lo * real_inverse(hi - lo)) = linarith(l1, l2)
        l3: 0 <= hi * real_inverse(hi - lo) = L.real_le_mul(b0, w0)
        l4: -(lo * real_inverse(hi - lo)) + hi * real_inverse(hi - lo) == real_inverse(hi - lo) * (hi - lo) = ring
        lone: -(lo * real_inverse(hi - lo)) <= 1 = linarith(l3, l4, w2)
        h0: 0 <= hi - lo = linarith(d0)
        hpos: 0 <= s * (hi - lo) = L.real_le_mul(h4, h0)
        tp: (1 - -(lo * real_inverse(hi - lo))) * exp(-(-(lo * real_inverse(hi - lo)) * (s * (hi - lo)))) + -(lo * real_inverse(hi - lo)) * exp((1 - -(lo * real_inverse(hi - lo))) * (s * (hi - lo))) <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = two_point_exp(lpos, lone, hpos)
        o1: 1 - -(lo * real_inverse(hi - lo)) == hi * real_inverse(hi - lo) = linarith(w2)
        o2a: -(-(lo * real_inverse(hi - lo)) * (s * (hi - lo))) == s * lo * (real_inverse(hi - lo) * (hi - lo)) = ring
        o2b: s * lo * (real_inverse(hi - lo) * (hi - lo)) == s * lo * 1 == s * lo * 1 = by(w2, L.eq_refl)
        o2: -(-(lo * real_inverse(hi - lo)) * (s * (hi - lo))) == s * lo = linarith(o2a, o2b)
        o3a: (1 - -(lo * real_inverse(hi - lo))) * (s * (hi - lo)) == hi * real_inverse(hi - lo) * (s * (hi - lo)) == hi * real_inverse(hi - lo) * (s * (hi - lo)) = by(o1, L.eq_refl)
        o3b: hi * real_inverse(hi - lo) * (s * (hi - lo)) == s * hi * (real_inverse(hi - lo) * (hi - lo)) = ring
        o3c: s * hi * (real_inverse(hi - lo) * (hi - lo)) == s * hi * 1 == s * hi * 1 = by(w2, L.eq_refl)
        o3: (1 - -(lo * real_inverse(hi - lo))) * (s * (hi - lo)) == s * hi = linarith(o3a, o3b, o3c)
        t2: hi * real_inverse(hi - lo) * exp(s * lo) + -(lo * real_inverse(hi - lo)) * exp(s * hi) <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = by(o1, o2, o3, tp)
        fin: real_inverse(hi - lo) * (hi * exp(s * lo) - lo * exp(s * hi)) + (real_inverse(hi - lo) * (exp(s * hi) - exp(s * lo))) * 0 == hi * real_inverse(hi - lo) * exp(s * lo) + -(lo * real_inverse(hi - lo)) * exp(s * hi) = ring
        le2: m <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = linarith(le, fin, t2)
        both: has_expect(M, P, lambda x: exp(s * Y(x)), m) and m <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) = L.conjI(hm, le2)
        goal: any(has_expect(M, P, lambda x: exp(s * Y(x)), m) and m <= exp(real(1) / 8 * ((s * (hi - lo)) * (s * (hi - lo)))) for m in real) = by(both, witness=m)
    return auto


@theorem(theory="concentration")
def choose_reals(R: Fn[nat, real, bool]):
    h = given(all(any(R(i, y) for y in real) for i in nat))
    show(any(all(R(i, f(i)) for i in nat) for f in real_sequences))
    for i in nat:
        e: any(R(i, y) for y in real) = h
        y, hy = choose(e)
        k: R(i, Some(lambda z: R(i, z))) = L.someI(hy)
    both: all(R(i, Some(lambda z: R(i, z))) for i in nat) = auto
    return by(both, witness=lambda i: Some(lambda z: R(i, z)))


@theorem(theory="concentration")
def pprod_le(u: Fn[nat, real], v: Fn[nat, real], n: nat):
    h1, h2 = given(all(0 <= u(i) for i in nat), all(u(i) <= v(i) for i in nat))
    show(pprod(u, n) <= pprod(v, n))
    match n:
        case 0:
            a1: pprod(u, 0) == 1 = L.pprod_def_1
            a2: pprod(v, 0) == 1 = L.pprod_def_1
            r: pprod(u, 0) <= pprod(v, 0) = linarith(a1, a2)
        case Suc(k):
            ih: pprod(u, k) <= pprod(v, k) = pprod_le(u, v, k)
            a1: pprod(u, Suc(k)) == pprod(u, k) * u(k) = L.pprod_def_2
            a2: pprod(v, Suc(k)) == pprod(v, k) * v(k) = L.pprod_def_2
            p: 0 <= pprod(u, k) = L.pprod_nonneg(h1)
            q: 0 <= u(k) = h1
            s: u(k) <= v(k) = h2
            m: pprod(u, k) * u(k) <= pprod(v, k) * v(k) = L.real_le_mul2(p, ih, q, s)
            r: pprod(u, Suc(k)) <= pprod(v, Suc(k)) = linarith(m, a1, a2)


@theorem(theory="concentration")
def hoeffding_pos(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real],
                    b: Fn[nat, real], c: Fn[nat, real], n: nat, t: real, S: real):
    h1, h2, h3, h4, h5, h6 = given(
        indep(M, P, X), all(all(b(i) <= X(i, w) and X(i, w) <= c(i) for w in a) for i in nat),
        all(has_expect(M, P, X(i), p(i)) for i in nat), 0 <= t,
        S == psum(lambda i: power(c(i) - b(i), 2), n), 0 < S)
    show(P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= exp(-(2 * power(t, 2) / S)))
    x0 = L.indep_def(h1)
    hp = L.conjD1(x0)
    sg = L.prob_space_sigma(hp)
    xr = L.conjD1(L.conjD2(x0))
    s0: 0 <= 4 * t / S = arith(h4, h6)
    for i in nat:
        ei: has_expect(M, P, X(i), p(i)) = h3
        ci: has_expect(M, P, lambda w: p(i), p(i)) = L.expect_const(hp)
        yi: has_expect(M, P, lambda w: X(i, w) - p(i), p(i) - p(i)) = L.expect_sub(ei, ci)
        zz: p(i) - p(i) == 0 = ring
        y0: has_expect(M, P, lambda w: X(i, w) - p(i), 0) = by(zz, yi)
        for w in a:
            bi: b(i) <= X(i, w) and X(i, w) <= c(i) = h2
            lo: b(i) - p(i) <= X(i, w) - p(i) = arith(bi)
            hi: X(i, w) - p(i) <= c(i) - p(i) = arith(bi)
        m: any(has_expect(M, P, lambda w: exp(4 * t / S * (X(i, w) - p(i))), y)
               and y <= exp(real(1) / 8 * ((4 * t / S * ((c(i) - p(i)) - (b(i) - p(i)))) * (4 * t / S * ((c(i) - p(i)) - (b(i) - p(i)))))) for y in real) = hoeffding_lemma(y0, lo, hi, s0)

    def R(i: nat, y: real):
        return (has_expect(M, P, lambda w: exp(4 * t / S * (X(i, w) - p(i))), y)
                and y <= exp(real(1) / 8 * ((4 * t / S * ((c(i) - p(i)) - (b(i) - p(i)))) * (4 * t / S * ((c(i) - p(i)) - (b(i) - p(i)))))))

    ch: any(all(R(i, f(i)) for i in nat) for f in real_sequences) = choose_reals(m, R=R)
    mf, hm = choose(ch)

    def U(i: nat, w: a):
        return exp(4 * t / S * (X(i, w) - p(i)))

    def V(i: nat):
        return exp(real(1) / 8 * ((4 * t / S * (c(i) - b(i))) * (4 * t / S * (c(i) - b(i)))))

    for i in nat:
        ri: R(i, mf(i)) = hm
        e1: has_expect(M, P, lambda w: exp(4 * t / S * (X(i, w) - p(i))), mf(i)) = L.conjD1(ri)
        cc: (c(i) - p(i)) - (b(i) - p(i)) == c(i) - b(i) = ring
        e2a: mf(i) <= exp(real(1) / 8 * ((4 * t / S * ((c(i) - p(i)) - (b(i) - p(i)))) * (4 * t / S * ((c(i) - p(i)) - (b(i) - p(i)))))) = L.conjD2(ri)
        e2: mf(i) <= exp(real(1) / 8 * ((4 * t / S * (c(i) - b(i))) * (4 * t / S * (c(i) - b(i))))) = by(cc, e2a)
        for w in a:
            pp: 0 <= exp(4 * t / S * (X(i, w) - p(i))) = L.real_exp_pos_le
        e3: 0 <= mf(i) = L.expect_nonneg(e1, pp)
        for C in set_classes:
            if sigma_algebra(C):
                cs: sigma_algebra(C)
                if random_var(C, X(i)):
                    rx: random_var(C, X(i))
                    rc: random_var(C, lambda w: p(i)) = L.rv_const(cs)
                    rd: random_var(C, lambda w: X(i, w) - p(i)) = L.rv_sub(cs, rx, rc)
                    v: random_var(C, lambda w: exp(4 * t / S * (X(i, w) - p(i)))) = L.rv_exp(cs, rd)
            v: implies(sigma_algebra(C), implies(random_var(C, X(i)), random_var(C, lambda w: exp(4 * t / S * (X(i, w) - p(i)))))) = auto
    q: has_expect(M, P, lambda w: pprod(lambda i: exp(4 * t / S * (X(i, w) - p(i))), n), pprod(mf, n)) = L.expect_prod(h1, e1, pp, v, U=U)
    for w in a:

        def u(i: nat):
            return X(i, w) - p(i)

        z: exp(4 * t / S * psum(lambda i: X(i, w) - p(i), n)) == pprod(lambda i: exp(4 * t / S * (X(i, w) - p(i))), n) = L.exp_psum(u=u)
        z1: pprod(lambda i: exp(4 * t / S * (X(i, w) - p(i))), n) == exp(4 * t / S * psum(lambda i: X(i, w) - p(i), n)) = linarith(z)
    rr: pprod(mf, n) == pprod(mf, n) = L.eq_refl
    q2: has_expect(M, P, lambda w: exp(4 * t / S * psum(lambda i: X(i, w) - p(i), n)), pprod(mf, n)) = L.expect_same(q, z1, rr)
    for i in nat:
        ei: has_expect(M, P, X(i), p(i)) = h3
        rx: random_var(M, X(i)) = xr
        rc: random_var(M, lambda w: p(i)) = L.rv_const(sg)
        rd: random_var(M, lambda w: X(i, w) - p(i)) = L.rv_sub(sg, rx, rc)

    def Y(i: nat, w: a):
        return X(i, w) - p(i)

    srv: random_var(M, lambda w: psum(lambda i: X(i, w) - p(i), n)) = L.rv_psum(sg, rd, X=Y)
    mk: P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= exp(-(4 * t / S * t)) * pprod(mf, n) = L.exp_markov(q2, srv, s0)
    pl: pprod(mf, n) <= pprod(V, n) = pprod_le(mf, V, n)
    for i in nat:
        ee: real(1) / 8 * ((4 * t / S * (c(i) - b(i))) * (4 * t / S * (c(i) - b(i)))) == real(1) / 8 * ((4 * t / S) * (4 * t / S)) * power(c(i) - b(i), 2) = by(L.real_pow_2, ring)
        k: V(i) == exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * power(c(i) - b(i), 2)) == exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * power(c(i) - b(i), 2)) = by(ee, L.eq_refl)

    def d(i: nat):
        return power(c(i) - b(i), 2)

    veq: pprod(V, n) == pprod(lambda i: exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * power(c(i) - b(i), 2)), n) = L.pprod_cong(k)
    ep: exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * psum(lambda i: power(c(i) - b(i), 2), n)) == pprod(lambda i: exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * power(c(i) - b(i), 2)), n) = L.exp_psum(u=d)
    es0: exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) == exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * psum(lambda i: power(c(i) - b(i), 2), n)) == exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * psum(lambda i: power(c(i) - b(i), 2), n)) = by(h5, L.eq_refl)
    es: exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) == pprod(V, n) = linarith(es0, ep, veq)
    e0: 0 <= exp(-(4 * t / S * t)) = L.real_exp_pos_le
    k2: exp(-(4 * t / S * t)) * pprod(mf, n) <= exp(-(4 * t / S * t)) * pprod(V, n) = L.real_le_lmul(e0, pl)
    es1: pprod(V, n) == exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) = linarith(es)
    ad: exp(-(4 * t / S * t) + real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) == exp(-(4 * t / S * t)) * exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) = L.real_exp_add
    k3a: exp(-(4 * t / S * t)) * pprod(V, n) == exp(-(4 * t / S * t)) * exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) == exp(-(4 * t / S * t)) * exp(real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) = by(es1, L.eq_refl)
    k3: exp(-(4 * t / S * t)) * pprod(V, n) == exp(-(4 * t / S * t) + real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) = linarith(k3a, ad)
    nz: ~(S == 0) = arith(h6)
    iv: real_inverse(S) * S == 1 = L.real_mul_linv(nz)
    dv: 4 * t / S == 4 * t * real_inverse(S) = L.real_divide_def
    pw: power(t, 2) == t * t = L.real_pow_2
    dv2: 2 * power(t, 2) / S == 2 * power(t, 2) * real_inverse(S) = L.real_divide_def
    x1: -(4 * t / S * t) + real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S == -(4 * t * real_inverse(S) * t) + real(1) / 8 * ((4 * t * real_inverse(S)) * (4 * t * real_inverse(S))) * S == -(4 * t * real_inverse(S) * t) + real(1) / 8 * ((4 * t * real_inverse(S)) * (4 * t * real_inverse(S))) * S = by(dv, L.eq_refl)
    x2: -(4 * t * real_inverse(S) * t) + real(1) / 8 * ((4 * t * real_inverse(S)) * (4 * t * real_inverse(S))) * S == -(4 * t * t * real_inverse(S)) + 2 * t * t * real_inverse(S) * (real_inverse(S) * S) = ring
    x3: -(4 * t * t * real_inverse(S)) + 2 * t * t * real_inverse(S) * (real_inverse(S) * S) == -(4 * t * t * real_inverse(S)) + 2 * t * t * real_inverse(S) * 1 == -(4 * t * t * real_inverse(S)) + 2 * t * t * real_inverse(S) * 1 = by(iv, L.eq_refl)
    x4: -(4 * t * t * real_inverse(S)) + 2 * t * t * real_inverse(S) * 1 == -(2 * (t * t) * real_inverse(S)) = ring
    x5b: 2 * power(t, 2) * real_inverse(S) == 2 * (t * t) * real_inverse(S) == 2 * (t * t) * real_inverse(S) = by(pw, L.eq_refl)
    x5a: 2 * power(t, 2) / S == 2 * (t * t) * real_inverse(S) = linarith(dv2, x5b)
    x5: -(2 * power(t, 2) / S) == -(2 * (t * t) * real_inverse(S)) = linarith(x5a)
    ex: -(4 * t / S * t) + real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S == -(2 * power(t, 2) / S) = linarith(x1, x2, x3, x4, x5)
    k4: exp(-(4 * t / S * t) + real(1) / 8 * ((4 * t / S) * (4 * t / S)) * S) == exp(-(2 * power(t, 2) / S)) == exp(-(2 * power(t, 2) / S)) = by(ex, L.eq_refl)
    return linarith(mk, k2, k3, k4)


@theorem(theory="concentration")
def hoeffding(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real],
                  b: Fn[nat, real], c: Fn[nat, real], n: nat, t: real):
    h1, h2, h3, h4 = given(
        indep(M, P, X), all(all(b(i) <= X(i, w) and X(i, w) <= c(i) for w in a) for i in nat),
        all(has_expect(M, P, X(i), p(i)) for i in nat), 0 <= t)
    show(P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)})
         <= exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))))

    def d(i: nat):
        return power(c(i) - b(i), 2)

    for i in nat:
        q: 0 <= (c(i) - b(i)) * (c(i) - b(i)) = L.real_le_square
        pw: power(c(i) - b(i), 2) == (c(i) - b(i)) * (c(i) - b(i)) = L.real_pow_2
        dn: 0 <= d(i) = linarith(q, pw)
    s0: 0 <= psum(lambda i: power(c(i) - b(i), 2), n) = L.psum_nonneg(dn)
    if psum(lambda i: power(c(i) - b(i), 2), n) == 0:
        z: psum(lambda i: power(c(i) - b(i), 2), n) == 0
        hp = L.conjD1(L.indep_def(h1))
        sg = L.prob_space_sigma(hp)
        xr = L.conjD1(L.conjD2(L.indep_def(h1)))
        for i in nat:
            rx: random_var(M, X(i)) = xr
            rc: random_var(M, lambda w: p(i)) = L.rv_const(sg)
            rd: random_var(M, lambda w: X(i, w) - p(i)) = L.rv_sub(sg, rx, rc)

        def Y(i: nat, w: a):
            return X(i, w) - p(i)

        srv: random_var(M, lambda w: psum(lambda i: X(i, w) - p(i), n)) = L.rv_psum(sg, rd, X=Y)
        ev: {w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)} in M = L.rv_ge(sg, srv)
        le: P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= 1 = L.prob_le_1(hp, ev)
        dv: 2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n) == 2 * power(t, 2) * real_inverse(psum(lambda i: power(c(i) - b(i), 2), n)) = L.real_divide_def
        iz: real_inverse(psum(lambda i: power(c(i) - b(i), 2), n)) == real_inverse(0) == real_inverse(0) = by(z, L.eq_refl)
        i0: real_inverse(0) == 0 = L.real_inv_0
        iz0: real_inverse(psum(lambda i: power(c(i) - b(i), 2), n)) == 0 = linarith(iz, i0)
        dz0: 2 * power(t, 2) * real_inverse(psum(lambda i: power(c(i) - b(i), 2), n)) == 2 * power(t, 2) * 0 == 2 * power(t, 2) * 0 = by(iz0, L.eq_refl)
        dz1: 2 * power(t, 2) * 0 == 0 = ring
        dz: 2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n) == 0 = linarith(dv, dz0, dz1)
        nd: -(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n)) == 0 = linarith(dz)
        ez1: exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) == exp(0) == exp(0) = by(nd, L.eq_refl)
        e00: exp(0) == 1 = L.real_exp_0
        ez: exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) == 1 = linarith(ez1, e00)
        r: P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) = linarith(le, ez)
    else:
        nz: ~(psum(lambda i: power(c(i) - b(i), 2), n) == 0)
        pos: 0 < psum(lambda i: power(c(i) - b(i), 2), n) = arith(s0, nz)
        rr: psum(lambda i: power(c(i) - b(i), 2), n) == psum(lambda i: power(c(i) - b(i), 2), n) = L.eq_refl
        r: P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) = hoeffding_pos(h1, h2, h3, h4, rr, pos)
    r: P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) = auto


@theorem(theory="concentration")
def exp_chord_symmetric(c: real, s: real):
    h1, h2 = given(0 <= c, 0 <= s)
    show(any(all(implies(-c <= d and d <= c, exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + B * d) for d in real) for B in real))
    if c == 0:
        y: c == 0
        for d in real:
            if -c <= d and d <= c:
                q: -c <= d and d <= c
                d0: d == 0 = arith(q, y)
                sd: s * d == s * 0 == 0 = by(d0, ring)
                sc: s * c == s * 0 == 0 = by(y, ring)
                e1: exp(s * d) == exp(0) == exp(0) = by(sd, L.eq_refl)
                e0: exp(0) == 1 = L.real_exp_0
                e2: exp(s * c) == exp(0) == exp(0) = by(sc, L.eq_refl)
                nc: -(s * c) == 0 = linarith(sc)
                e3: exp(-(s * c)) == exp(0) == exp(0) = by(nc, L.eq_refl)
                z: 0 * d == 0 = ring
                r: exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + 0 * d = linarith(e1, e0, e2, e3, z)
        both: all(implies(-c <= d and d <= c, exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + 0 * d) for d in real) = auto
        goal: any(all(implies(-c <= d and d <= c, exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + B * d) for d in real) for B in real) = by(both, witness=real(0))
    else:
        n: ~(c == 0)
        cp: 0 < 2 * c = arith(n, h1)
        nz: ~(2 * c == 0) = arith(cp)
        w1: real_inverse(2 * c) * (2 * c) == 1 = L.real_mul_linv(nz)
        wp: 0 < real_inverse(2 * c) = L.real_lt_inv(cp)
        w0: 0 <= real_inverse(2 * c) = linarith(wp)
        ce: c - (-c) == 2 * c = ring
        w2a: real_inverse(2 * c) * (c - (-c)) == real_inverse(2 * c) * (2 * c) == real_inverse(2 * c) * (2 * c) = by(ce, L.eq_refl)
        w2: real_inverse(2 * c) * (c - (-c)) == 1 = linarith(w2a, w1)
        for d in real:
            if -c <= d and d <= c:
                q: -c <= d and d <= c
                q1: -c <= d = L.conjD1(q)
                q2: d <= c = L.conjD2(q)
                k: exp(s * d) <= ((c - d) * real_inverse(2 * c)) * exp(s * (-c)) + ((d - (-c)) * real_inverse(2 * c)) * exp(s * c) = exp_chord(w2, q1, q2, w0)
                m: s * (-c) == -(s * c) = ring
                em: exp(s * (-c)) == exp(-(s * c)) == exp(-(s * c)) = by(m, L.eq_refl)
                k1: ((c - d) * real_inverse(2 * c)) * exp(s * (-c)) == ((c - d) * real_inverse(2 * c)) * exp(-(s * c)) == ((c - d) * real_inverse(2 * c)) * exp(-(s * c)) = by(em, L.eq_refl)
                k2: ((c - d) * real_inverse(2 * c)) * exp(-(s * c)) + ((d - (-c)) * real_inverse(2 * c)) * exp(s * c) == (real_inverse(2 * c) * (2 * c)) * (real(1) / 2 * (exp(-(s * c)) + exp(s * c))) + (real_inverse(2 * c) * (exp(s * c) - exp(-(s * c)))) * d = ring
                k3: (real_inverse(2 * c) * (2 * c)) * (real(1) / 2 * (exp(-(s * c)) + exp(s * c))) == 1 * (real(1) / 2 * (exp(-(s * c)) + exp(s * c))) == real(1) / 2 * (exp(-(s * c)) + exp(s * c)) = by(w1, ring)
                r: exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + (real_inverse(2 * c) * (exp(s * c) - exp(-(s * c)))) * d = linarith(k, k1, k2, k3)
        both: all(implies(-c <= d and d <= c, exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + (real_inverse(2 * c) * (exp(s * c) - exp(-(s * c)))) * d) for d in real) = auto
        goal: any(all(implies(-c <= d and d <= c, exp(s * d) <= real(1) / 2 * (exp(-(s * c)) + exp(s * c)) + B * d) for d in real) for B in real) = by(both, witness=real_inverse(2 * c) * (exp(s * c) - exp(-(s * c))))
    return auto


@theorem(theory="concentration")
def cosh_le(c: real, s: real):
    h1, h2 = given(0 <= c, 0 <= s)
    show(real(1) / 2 * (exp(-(s * c)) + exp(s * c)) <= exp(real(1) / 2 * ((s * c) * (s * c))))
    l0: 0 <= real(1) / 2 = auto
    l1: real(1) / 2 <= 1 = auto
    sc: 0 <= s * c = L.real_le_mul(h2, h1)
    h: 0 <= 2 * (s * c) = linarith(sc)
    tp: (1 - real(1) / 2) * exp(-(real(1) / 2 * (2 * (s * c)))) + real(1) / 2 * exp((1 - real(1) / 2) * (2 * (s * c))) <= exp(real(1) / 8 * ((2 * (s * c)) * (2 * (s * c)))) = two_point_exp(l0, l1, h)
    a: -(real(1) / 2 * (2 * (s * c))) == -(s * c) = ring
    b: (1 - real(1) / 2) * (2 * (s * c)) == s * c = ring
    d: real(1) / 8 * ((2 * (s * c)) * (2 * (s * c))) == real(1) / 2 * ((s * c) * (s * c)) = ring
    ea: exp(-(real(1) / 2 * (2 * (s * c)))) == exp(-(s * c)) == exp(-(s * c)) = by(a, L.eq_refl)
    eb: exp((1 - real(1) / 2) * (2 * (s * c))) == exp(s * c) == exp(s * c) = by(b, L.eq_refl)
    ed: exp(real(1) / 8 * ((2 * (s * c)) * (2 * (s * c)))) == exp(real(1) / 2 * ((s * c) * (s * c))) == exp(real(1) / 2 * ((s * c) * (s * c))) = by(d, L.eq_refl)
    f: (1 - real(1) / 2) * exp(-(s * c)) + real(1) / 2 * exp(s * c) == real(1) / 2 * (exp(-(s * c)) + exp(s * c)) = ring
    t2: (1 - real(1) / 2) * exp(-(real(1) / 2 * (2 * (s * c)))) == (1 - real(1) / 2) * exp(-(s * c)) == (1 - real(1) / 2) * exp(-(s * c)) = by(ea, L.eq_refl)
    t3: real(1) / 2 * exp((1 - real(1) / 2) * (2 * (s * c))) == real(1) / 2 * exp(s * c) == real(1) / 2 * exp(s * c) = by(eb, L.eq_refl)
    return linarith(tp, t2, t3, f, ed)


@theorem(theory="concentration")
def if_sum_shift(q: bool, x: real, y: real, c: real):
    show((x if q else 0) - (y if q else 0) + c * (real(1) if q else real(0)) == (((x - y) + c) if q else 0))
    if q:
        h: q
        a1: (x if q else 0) == x = L.if_P(h)
        a2: (y if q else 0) == y = L.if_P(h)
        a3: (real(1) if q else real(0)) == 1 = L.if_P(h)
        a4: (((x - y) + c) if q else 0) == (x - y) + c = L.if_P(h)
        m: c * (real(1) if q else real(0)) == c * 1 == c = by(a3, ring)
        r: (x if q else 0) - (y if q else 0) + c * (real(1) if q else real(0)) == (((x - y) + c) if q else 0) = linarith(a1, a2, m, a4)
    else:
        n: ~q
        a1: (x if q else 0) == 0 = L.if_not_P(n)
        a2: (y if q else 0) == 0 = L.if_not_P(n)
        a3: (real(1) if q else real(0)) == 0 = L.if_not_P(n)
        a4: (((x - y) + c) if q else 0) == 0 = L.if_not_P(n)
        m: c * (real(1) if q else real(0)) == c * 0 == 0 = by(a3, ring)
        r: (x if q else 0) - (y if q else 0) + c * (real(1) if q else real(0)) == (((x - y) + c) if q else 0) = linarith(a1, a2, m, a4)


@theorem(theory="concentration")
def martingale_orthogonal(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
                    U: Fn[a, real], k: nat, c: real, p: real):
    "The next increment of a martingale is orthogonal to a bounded weight of the present."
    h1, h2, h3, h4, h5, h6 = given(
        martingale(M, P, F, X), all(abs(X(Suc(k), w) - X(k, w)) <= c for w in a), random_var(F(k), U),
        all(0 <= U(w) for w in a), has_expect(M, P, U, p), 0 <= c)
    show(has_expect(M, P, lambda w: U(w) * (X(Suc(k), w) - X(k, w)), 0))
    p0 = L.martingale_def(h1)
    f: filtration(M, F) = L.conjD1(p0)
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    hp = L.expect_space(h5)
    sg = L.prob_space_sigma(hp)
    ex1: any(has_expect(M, P, X(Suc(k)), z) for z in real) = exX
    z1, hz1 = choose(ex1)
    ex0: any(has_expect(M, P, X(k), z) for z in real) = exX
    z0, hz0 = choose(ex0)
    r1: random_var(M, X(Suc(k))) = L.expect_rv(hz1)
    r0: random_var(M, X(k)) = L.expect_rv(hz0)
    rd: random_var(M, lambda w: X(Suc(k), w) - X(k, w)) = L.rv_sub(sg, r1, r0)
    rw: random_var(M, lambda w: (X(Suc(k), w) - X(k, w)) + c) = L.rv_add_const(sg, rd)
    for w in a:
        bd: abs(X(Suc(k), w) - X(k, w)) <= c = h2
        bb: -c <= X(Suc(k), w) - X(k, w) and X(Suc(k), w) - X(k, w) <= c = by(auto, L.real_abs_bounds, bd)
        w0: 0 <= (X(Suc(k), w) - X(k, w)) + c = arith(bb)
    ex00: any(has_expect(M, P, X(0), z) for z in real) = exX
    q, hq = choose(ex00)
    hk: has_expect(M, P, X(k), q) = L.martingale_mean(h1, hq)
    hk1: has_expect(M, P, X(Suc(k)), q) = L.martingale_mean(h1, hq)
    dif: has_expect(M, P, lambda w: X(Suc(k), w) - X(k, w), q - q) = L.expect_sub(hk1, hk)
    cc: has_expect(M, P, lambda w: c, c) = L.expect_const(hp)
    sumw: has_expect(M, P, lambda w: (X(Suc(k), w) - X(k, w)) + c, (q - q) + c) = L.expect_add(dif, cc)
    qc: (q - q) + c == c = ring
    hw: has_expect(M, P, lambda w: (X(Suc(k), w) - X(k, w)) + c, c) = by(qc, sumw)
    fk: sigma_algebra(F(k)) = L.filtration_sigma(f)
    for t in real:
        ak: {w for w in a if t < U(w)} in F(k) = L.rv_gt(fk, h3)
        am: {w for w in a if t < U(w)} in M = L.filtration_sub(f, ak)
        stz: has_expect(M, P, lambda w: (X(Suc(k), w) if w in {w for w in a if t < U(w)} else 0) - (X(k, w) if w in {w for w in a if t < U(w)} else 0), 0) = L.martingale_step_zero(h1, ak)
        ind: has_expect(M, P, lambda w: real(1) if w in {w for w in a if t < U(w)} else real(0), P({w for w in a if t < U(w)})) = L.expect_indicator(hp, am)
        sc: has_expect(M, P, lambda w: c * (real(1) if w in {w for w in a if t < U(w)} else real(0)), c * P({w for w in a if t < U(w)})) = L.expect_scale(ind)
        both: has_expect(M, P, lambda w: ((X(Suc(k), w) if w in {w for w in a if t < U(w)} else 0) - (X(k, w) if w in {w for w in a if t < U(w)} else 0)) + c * (real(1) if w in {w for w in a if t < U(w)} else real(0)), 0 + c * P({w for w in a if t < U(w)})) = L.expect_add(stz, sc)
        for w in a:
            mc: (w in {w for w in a if t < U(w)}) == (t < U(w)) = L.member_collect
            j: (X(Suc(k), w) if w in {w for w in a if t < U(w)} else 0) - (X(k, w) if w in {w for w in a if t < U(w)} else 0) + c * (real(1) if w in {w for w in a if t < U(w)} else real(0)) == (((X(Suc(k), w) - X(k, w)) + c) if w in {w for w in a if t < U(w)} else 0) = if_sum_shift(q=(w in {w for w in a if t < U(w)}), x=X(Suc(k), w), y=X(k, w), c=c)
            mm: (((X(Suc(k), w) - X(k, w)) + c) if w in {w for w in a if t < U(w)} else 0) == (((X(Suc(k), w) - X(k, w)) + c) if t < U(w) else 0) == (((X(Suc(k), w) - X(k, w)) + c) if t < U(w) else 0) = by(mc, L.eq_refl)
            e: (X(Suc(k), w) if w in {w for w in a if t < U(w)} else 0) - (X(k, w) if w in {w for w in a if t < U(w)} else 0) + c * (real(1) if w in {w for w in a if t < U(w)} else real(0)) == (((X(Suc(k), w) - X(k, w)) + c) if t < U(w) else 0) = linarith(j, mm)
        vv: 0 + c * P({w for w in a if t < U(w)}) == P({w for w in a if t < U(w)}) * c = ring
        ht: has_expect(M, P, lambda w: ((X(Suc(k), w) - X(k, w)) + c) if t < U(w) else 0, P({w for w in a if t < U(w)}) * c) = L.expect_same(both, e, vv)
    for w in a:
        u0: 0 <= U(w) = h4

    def W(w: a):
        return (X(Suc(k), w) - X(k, w)) + c

    uw: has_expect(M, P, lambda w: U(w) * ((X(Suc(k), w) - X(k, w)) + c), p * c) = L.weighted_product(h5, u0, w0, hw, ht, W=W)
    cu: has_expect(M, P, lambda w: c * U(w), c * p) = L.expect_scale(h5)
    df: has_expect(M, P, lambda w: U(w) * ((X(Suc(k), w) - X(k, w)) + c) - c * U(w), p * c - c * p) = L.expect_sub(uw, cu)
    for w in a:
        e2: U(w) * ((X(Suc(k), w) - X(k, w)) + c) - c * U(w) == U(w) * (X(Suc(k), w) - X(k, w)) = ring
    z: p * c - c * p == real(0) = ring
    return L.expect_same(df, e2, z)


@theorem(theory="concentration")
def increment_bound(X: Fn[nat, a, real], c: Fn[nat, real], n: nat, w: a):
    h = given(all(all(abs(X(Suc(i), v) - X(i, v)) <= c(i) for v in a) for i in nat))
    show(abs(X(n, w) - X(0, w)) <= psum(c, n))
    match n:
        case 0:
            z: psum(c, 0) == 0 = L.psum_def_1
            d: X(0, w) - X(0, w) == 0 = ring
            q1: abs(X(0, w) - X(0, w)) == abs(real(0)) == abs(real(0)) = by(d, L.eq_refl)
            q2: abs(real(0)) == 0 = L.real_abs_0
            r: abs(X(0, w) - X(0, w)) <= psum(c, 0) = linarith(q1, q2, z)
        case Suc(k):
            ih: abs(X(k, w) - X(0, w)) <= psum(c, k) = increment_bound(X, c, k, w)
            st: abs(X(Suc(k), w) - X(k, w)) <= c(k) = by(L.add_1_right, h)
            a1: -(psum(c, k)) <= X(k, w) - X(0, w) and X(k, w) - X(0, w) <= psum(c, k) = by(auto, L.real_abs_bounds, ih)
            a2: -(c(k)) <= X(Suc(k), w) - X(k, w) and X(Suc(k), w) - X(k, w) <= c(k) = by(auto, L.real_abs_bounds, st)
            z: psum(c, Suc(k)) == psum(c, k) + c(k) = L.psum_def_2
            lo: -(psum(c, Suc(k))) <= X(Suc(k), w) - X(0, w) = arith(a1, a2, z)
            hi: X(Suc(k), w) - X(0, w) <= psum(c, Suc(k)) = arith(a1, a2, z)
            both: -(psum(c, Suc(k))) <= X(Suc(k), w) - X(0, w) and X(Suc(k), w) - X(0, w) <= psum(c, Suc(k)) = L.conjI(lo, hi)
            r: abs(X(Suc(k), w) - X(0, w)) <= psum(c, Suc(k)) = by(auto, L.real_abs_bounds, both)


@theorem(theory="concentration")
def azuma_zero(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
                 c: Fn[nat, real], s: real):
    h1, h2, h3 = given(martingale(M, P, F, X), all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= s)
    show(any(has_expect(M, P, lambda w: exp(s * (X(0, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), 0)) for z in real))
    p0 = L.martingale_def(h1)
    f: filtration(M, F) = L.conjD1(p0)
    ad = L.conjD1(L.conjD2(p0))
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    ex00: any(has_expect(M, P, X(0), z) for z in real) = exX
    q0, hq0 = choose(ex00)
    hp = L.expect_space(hq0)
    sg = L.prob_space_sigma(hp)
    z: psum(lambda i: power(c(i), 2), 0) == 0 = L.psum_def_1
    for w in a:
        d: X(0, w) - X(0, w) == 0 = ring
        sd: s * (X(0, w) - X(0, w)) == s * 0 == 0 = by(d, ring)
        e1: exp(s * (X(0, w) - X(0, w))) == exp(0) == exp(0) = by(sd, L.eq_refl)
        e00: exp(0) == 1 = L.real_exp_0
        e2: 1 == exp(s * (X(0, w) - X(0, w))) = linarith(e1, e00)
    one: has_expect(M, P, lambda w: real(1), 1) = L.expect_const(hp)
    rr: real(1) == 1 = L.eq_refl
    one2: has_expect(M, P, lambda w: exp(s * (X(0, w) - X(0, w))), 1) = L.expect_same(one, e2, rr)
    zz: s * s / 2 * psum(lambda i: power(c(i), 2), 0) == s * s / 2 * 0 == s * s / 2 * 0 = by(z, L.eq_refl)
    zz2: s * s / 2 * 0 == 0 = ring
    zz3: s * s / 2 * psum(lambda i: power(c(i), 2), 0) == 0 = linarith(zz, zz2)
    e3: exp(s * s / 2 * psum(lambda i: power(c(i), 2), 0)) == exp(0) == exp(0) = by(zz3, L.eq_refl)
    e4: exp(0) == 1 = L.real_exp_0
    le: 1 <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), 0)) = linarith(e3, e4)
    both: has_expect(M, P, lambda w: exp(s * (X(0, w) - X(0, w))), 1) and 1 <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), 0)) = L.conjI(one2, le)
    goal: any(has_expect(M, P, lambda w: exp(s * (X(0, w) - X(0, w))), z) and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), 0)) for z in real) = by(both, witness=real(1))

    return auto


@theorem(theory="concentration")
def azuma_step(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
                 c: Fn[nat, real], s: real, k: nat):
    h1, h2, h3, ih = given(martingale(M, P, F, X), all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= s,
        any(has_expect(M, P, lambda w: exp(s * (X(k, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) for z in real))
    show(any(has_expect(M, P, lambda w: exp(s * (X(Suc(k), w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) for z in real))
    p0 = L.martingale_def(h1)
    f: filtration(M, F) = L.conjD1(p0)
    ad = L.conjD1(L.conjD2(p0))
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    ex00: any(has_expect(M, P, X(0), z) for z in real) = exX
    q0, hq0 = choose(ex00)
    hp = L.expect_space(hq0)
    sg = L.prob_space_sigma(hp)
    z1, hz1 = choose(ih)
    hu: has_expect(M, P, lambda w: exp(s * (X(k, w) - X(0, w))), z1) = L.conjD1(hz1)
    zb: z1 <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) = L.conjD2(hz1)

    def U(w: a):
        return exp(s * (X(k, w) - X(0, w)))

    fk: sigma_algebra(F(k)) = L.filtration_sigma(f)
    adk: random_var(F(k), X(k)) = ad
    ad0: random_var(F(0), X(0)) = ad
    for t in real:
        m0: {w for w in a if X(0, w) <= t} in F(0) = L.rv_le(ad0)
        zk: 0 <= k = auto
        mk: {w for w in a if X(0, w) <= t} in F(k) = L.filtration_later(f, m0, zk)
    x0k: random_var(F(k), X(0)) = L.random_var_def
    du: random_var(F(k), lambda w: X(k, w) - X(0, w)) = L.rv_sub(fk, adk, x0k)
    um: random_var(F(k), lambda w: exp(s * (X(k, w) - X(0, w)))) = L.rv_exp(fk, du)
    x0, tx = choose(L.drinker(Fn[a, bool](lambda w: real(1) <= 0)))
    ckx: abs(X(Suc(k), x0) - X(k, x0)) <= c(k) = h2
    ck0: 0 <= c(k) = arith(ckx, L.real_abs_pos(x=X(Suc(k), x0) - X(k, x0)))
    for w in a:
        sq: abs(X(Suc(k), w) - X(k, w)) <= c(k) = h2
    stepk: all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) = auto
    for w in a:
        u0: 0 <= exp(s * (X(k, w) - X(0, w))) = L.real_exp_pos_le
    orth: has_expect(M, P, lambda w: U(w) * (X(Suc(k), w) - X(k, w)), 0) = martingale_orthogonal(h1, stepk, um, u0, hu, ck0)
    ch: any(all(implies(-(c(k)) <= d and d <= c(k), exp(s * d) <= real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k))) + B * d) for d in real) for B in real) = exp_chord_symmetric(ck0, h3)
    B, hB = choose(ch)
    for w in a:
        st: abs(X(Suc(k), w) - X(k, w)) <= c(k) = h2
        dd: -(c(k)) <= X(Suc(k), w) - X(k, w) and X(Suc(k), w) - X(k, w) <= c(k) = by(auto, L.real_abs_bounds, st)
        cv: exp(s * (X(Suc(k), w) - X(k, w))) <= real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k))) + B * (X(Suc(k), w) - X(k, w)) = by(hB, dd)
        sp: s * (X(Suc(k), w) - X(0, w)) == s * (X(k, w) - X(0, w)) + s * (X(Suc(k), w) - X(k, w)) = ring
        ep: exp(s * (X(Suc(k), w) - X(0, w))) == exp(s * (X(k, w) - X(0, w)) + s * (X(Suc(k), w) - X(k, w))) == exp(s * (X(k, w) - X(0, w))) * exp(s * (X(Suc(k), w) - X(k, w))) = by(sp, L.real_exp_add)
        um0: 0 <= exp(s * (X(k, w) - X(0, w))) = L.real_exp_pos_le
        mm: exp(s * (X(k, w) - X(0, w))) * exp(s * (X(Suc(k), w) - X(k, w))) <= exp(s * (X(k, w) - X(0, w))) * (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k))) + B * (X(Suc(k), w) - X(k, w))) = L.real_le_lmul(um0, cv)
        dist: exp(s * (X(k, w) - X(0, w))) * (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k))) + B * (X(Suc(k), w) - X(k, w))) == (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * exp(s * (X(k, w) - X(0, w))) + B * (exp(s * (X(k, w) - X(0, w))) * (X(Suc(k), w) - X(k, w))) = ring
        pt: exp(s * (X(Suc(k), w) - X(0, w))) <= (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * exp(s * (X(k, w) - X(0, w))) + B * (exp(s * (X(k, w) - X(0, w))) * (X(Suc(k), w) - X(k, w))) = linarith(ep, mm, dist)
    r1: has_expect(M, P, lambda w: (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * exp(s * (X(k, w) - X(0, w))), (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * z1) = L.expect_scale(hu)
    r2: has_expect(M, P, lambda w: B * (exp(s * (X(k, w) - X(0, w))) * (X(Suc(k), w) - X(k, w))), B * 0) = L.expect_scale(orth)
    r3: has_expect(M, P, lambda w: (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * exp(s * (X(k, w) - X(0, w))) + B * (exp(s * (X(k, w) - X(0, w))) * (X(Suc(k), w) - X(k, w))), (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * z1 + B * 0) = L.expect_add(r1, r2)
    exa: any(has_expect(M, P, X(Suc(k)), z) for z in real) = exX
    za, hza = choose(exa)
    ra: random_var(M, X(Suc(k))) = L.expect_rv(hza)
    rb: random_var(M, X(0)) = L.expect_rv(hq0)
    rdn: random_var(M, lambda w: X(Suc(k), w) - X(0, w)) = L.rv_sub(sg, ra, rb)
    rvn: random_var(M, lambda w: exp(s * (X(Suc(k), w) - X(0, w)))) = L.rv_exp(sg, rdn)
    for w in a:
        bd: abs(X(Suc(k), w) - X(0, w)) <= psum(c, Suc(k)) = increment_bound(X, c, Suc(k), w)
        dm: -(psum(c, Suc(k))) <= X(Suc(k), w) - X(0, w) and X(Suc(k), w) - X(0, w) <= psum(c, Suc(k)) = by(auto, L.real_abs_bounds, bd)
        e0: 0 <= exp(s * (X(Suc(k), w) - X(0, w))) = L.real_exp_pos_le
        sx: s * (X(Suc(k), w) - X(0, w)) <= s * psum(c, Suc(k)) = L.real_le_lmul(h3, L.conjD2(dm))
        mo: (exp(s * (X(Suc(k), w) - X(0, w))) <= exp(s * psum(c, Suc(k)))) == (s * (X(Suc(k), w) - X(0, w)) <= s * psum(c, Suc(k))) = L.real_exp_mono_le
        up: exp(s * (X(Suc(k), w) - X(0, w))) <= exp(s * psum(c, Suc(k))) = by(auto, mo, sx)
        e1: 0 <= exp(s * psum(c, Suc(k))) = L.real_exp_pos_le
        lw: -(exp(s * psum(c, Suc(k)))) <= exp(s * (X(Suc(k), w) - X(0, w))) = linarith(e0, e1)
    exz: any(has_expect(M, P, lambda w: exp(s * (X(Suc(k), w) - X(0, w))), v) for v in real) = L.expect_bounded(hp, rvn, lw, up)
    zn, hzn = choose(exz)
    le1: zn <= (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * z1 + B * 0 = L.expect_mono(hzn, r3, pt)
    bz: B * 0 == 0 = ring
    coh: real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k))) <= exp(real(1) / 2 * ((s * c(k)) * (s * c(k)))) = cosh_le(ck0, h3)
    u00: 0 <= exp(s * (X(k, x0) - X(0, x0))) = L.real_exp_pos_le
    z10: 0 <= z1 = L.expect_nonneg(hu, u0)
    pe1: 0 <= exp(-(s * c(k))) = L.real_exp_pos_le
    pe2: 0 <= exp(s * c(k)) = L.real_exp_pos_le
    pa: 0 <= real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k))) = linarith(pe1, pe2)
    pr: (real(1) / 2 * (exp(-(s * c(k))) + exp(s * c(k)))) * z1 <= exp(real(1) / 2 * ((s * c(k)) * (s * c(k)))) * exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) = L.real_le_mul2(pa, coh, z10, zb)
    def d(i: nat):
        return power(c(i), 2)

    ps: psum(lambda i: power(c(i), 2), Suc(k)) == psum(lambda i: power(c(i), 2), k) + power(c(k), 2) = L.psum_def_2
    pw: power(c(k), 2) == c(k) * c(k) = L.real_pow_2
    e1: s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k)) == s * s / 2 * (psum(lambda i: power(c(i), 2), k) + power(c(k), 2)) == s * s / 2 * (psum(lambda i: power(c(i), 2), k) + power(c(k), 2)) = by(ps, L.eq_refl)
    e2: s * s / 2 * (psum(lambda i: power(c(i), 2), k) + power(c(k), 2)) == real(1) / 2 * ((s * c(k)) * (s * c(k))) + s * s / 2 * psum(lambda i: power(c(i), 2), k) = by(pw, ring)
    ex: s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k)) == real(1) / 2 * ((s * c(k)) * (s * c(k))) + s * s / 2 * psum(lambda i: power(c(i), 2), k) = linarith(e1, e2)
    ea: exp(real(1) / 2 * ((s * c(k)) * (s * c(k))) + s * s / 2 * psum(lambda i: power(c(i), 2), k)) == exp(real(1) / 2 * ((s * c(k)) * (s * c(k)))) * exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) = L.real_exp_add
    eq: exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) == exp(real(1) / 2 * ((s * c(k)) * (s * c(k))) + s * s / 2 * psum(lambda i: power(c(i), 2), k)) == exp(real(1) / 2 * ((s * c(k)) * (s * c(k))) + s * s / 2 * psum(lambda i: power(c(i), 2), k)) = by(ex, L.eq_refl)
    fin: zn <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) = linarith(le1, bz, pr, ea, eq)
    both: has_expect(M, P, lambda w: exp(s * (X(Suc(k), w) - X(0, w))), zn) and zn <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) = L.conjI(hzn, fin)
    goal: any(has_expect(M, P, lambda w: exp(s * (X(Suc(k), w) - X(0, w))), z) and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) for z in real) = by(both, witness=zn)

    return auto


@theorem(theory="concentration")
def azuma_moment(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
                 c: Fn[nat, real], s: real, n: nat):
    h1, h2, h3 = given(martingale(M, P, F, X), all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= s)
    show(any(has_expect(M, P, lambda w: exp(s * (X(n, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), n)) for z in real))
    base: any(has_expect(M, P, lambda w: exp(s * (X(0, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), 0)) for z in real) = azuma_zero(M, P, F, X, c, s)
    for k in nat:
        if any(has_expect(M, P, lambda w: exp(s * (X(k, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) for z in real):
            ih: any(has_expect(M, P, lambda w: exp(s * (X(k, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) for z in real)
            r: any(has_expect(M, P, lambda w: exp(s * (X(Suc(k), w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) for z in real) = azuma_step(M, P, F, X, c, s, k)
    step: all(implies(any(has_expect(M, P, lambda w: exp(s * (X(k, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), k)) for z in real), any(has_expect(M, P, lambda w: exp(s * (X(Suc(k), w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), Suc(k))) for z in real)) for k in nat) = auto

    def Q(m: nat):
        return any(has_expect(M, P, lambda w: exp(s * (X(m, w) - X(0, w))), z)
             and z <= exp(s * s / 2 * psum(lambda i: power(c(i), 2), m)) for z in real)

    return L.nat_induct(base, step, P=Q, x=n)


@theorem(theory="concentration")
def azuma_pos(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
                c: Fn[nat, real], n: nat, t: real, S: real):
    h1, h2, h3, h4, h5 = given(martingale(M, P, F, X), all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= t,
        S == psum(lambda i: power(c(i), 2), n), 0 < S)
    show(P({w for w in a if t <= X(n, w) - X(0, w)}) <= exp(-(power(t, 2) / (2 * S))))
    p0 = L.martingale_def(h1)
    exX = L.conjD1(L.conjD2(L.conjD2(p0)))
    ex0: any(has_expect(M, P, X(0), z) for z in real) = exX
    q0, hq0 = choose(ex0)
    exn: any(has_expect(M, P, X(n), z) for z in real) = exX
    qn, hqn = choose(exn)
    hp = L.expect_space(hq0)
    sg = L.prob_space_sigma(hp)
    ra: random_var(M, X(n)) = L.expect_rv(hqn)
    rb: random_var(M, X(0)) = L.expect_rv(hq0)
    rd: random_var(M, lambda w: X(n, w) - X(0, w)) = L.rv_sub(sg, ra, rb)
    nz: ~(S == 0) = arith(h5)
    iv: real_inverse(S) * S == 1 = L.real_mul_linv(nz)
    ip: 0 < real_inverse(S) = L.real_lt_inv(h5)
    ip0: 0 <= real_inverse(S) = linarith(ip)
    s0: 0 <= t * real_inverse(S) = L.real_le_mul(h3, ip0)
    m: any(has_expect(M, P, lambda w: exp(t * real_inverse(S) * (X(n, w) - X(0, w))), z)
           and z <= exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * psum(lambda i: power(c(i), 2), n)) for z in real) = azuma_moment(M, P, F, X, c, t * real_inverse(S), n)
    z, hz = choose(m)
    v: has_expect(M, P, lambda w: exp(t * real_inverse(S) * (X(n, w) - X(0, w))), z) = L.conjD1(hz)
    zb: z <= exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * psum(lambda i: power(c(i), 2), n)) = L.conjD2(hz)

    def Y(w: a):
        return X(n, w) - X(0, w)

    mk: P({w for w in a if t <= X(n, w) - X(0, w)}) <= exp(-(t * real_inverse(S) * t)) * z = L.exp_markov(v, rd, s0, S=Y)
    e0: 0 <= exp(-(t * real_inverse(S) * t)) = L.real_exp_pos_le
    k2: exp(-(t * real_inverse(S) * t)) * z <= exp(-(t * real_inverse(S) * t)) * exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * psum(lambda i: power(c(i), 2), n)) = L.real_le_lmul(e0, zb)
    es: exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * psum(lambda i: power(c(i), 2), n)) == exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) == exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) = by(h4, L.eq_refl)
    ad: exp(-(t * real_inverse(S) * t) + t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) == exp(-(t * real_inverse(S) * t)) * exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) = L.real_exp_add
    k3a: exp(-(t * real_inverse(S) * t)) * exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * psum(lambda i: power(c(i), 2), n)) == exp(-(t * real_inverse(S) * t)) * exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) == exp(-(t * real_inverse(S) * t)) * exp(t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) = by(es, L.eq_refl)
    pw: power(t, 2) == t * t = L.real_pow_2
    dv: power(t, 2) / (2 * S) == power(t, 2) * real_inverse(2 * S) = L.real_divide_def
    n2: ~(2 * S == 0) = arith(h5)
    i2: real_inverse(2 * S) * (2 * S) == 1 = L.real_mul_linv(n2)
    x1: -(t * real_inverse(S) * t) + t * real_inverse(S) * (t * real_inverse(S)) / 2 * S == -(t * t * real_inverse(S)) + t * t * real_inverse(S) / 2 * (real_inverse(S) * S) = ring
    x2: -(t * t * real_inverse(S)) + t * t * real_inverse(S) / 2 * (real_inverse(S) * S) == -(t * t * real_inverse(S)) + t * t * real_inverse(S) / 2 * 1 == -(t * t * real_inverse(S)) + t * t * real_inverse(S) / 2 * 1 = by(iv, L.eq_refl)
    y1a: real_inverse(2 * S) * (2 * S) * (real_inverse(S) / 2) == 1 * (real_inverse(S) / 2) == 1 * (real_inverse(S) / 2) = by(i2, L.eq_refl)
    y1b: real_inverse(2 * S) * (2 * S) * (real_inverse(S) / 2) == real_inverse(2 * S) * (real_inverse(S) * S) = ring
    y1c: real_inverse(2 * S) * (real_inverse(S) * S) == real_inverse(2 * S) * 1 == real_inverse(2 * S) * 1 = by(iv, L.eq_refl)
    y1: real_inverse(2 * S) == real_inverse(S) / 2 = linarith(y1a, y1b, y1c)
    y2a: power(t, 2) * real_inverse(2 * S) == t * t * real_inverse(2 * S) == t * t * real_inverse(2 * S) = by(pw, L.eq_refl)
    y2b: t * t * real_inverse(2 * S) == t * t * (real_inverse(S) / 2) == t * t * (real_inverse(S) / 2) = by(y1, L.eq_refl)
    y2: power(t, 2) * real_inverse(2 * S) == t * t * (real_inverse(S) / 2) = linarith(y2a, y2b)
    y3: -(t * t * real_inverse(S)) + t * t * real_inverse(S) / 2 * 1 == -(t * t * (real_inverse(S) / 2)) = ring
    ex: -(t * real_inverse(S) * t) + t * real_inverse(S) * (t * real_inverse(S)) / 2 * S == -(power(t, 2) / (2 * S)) = linarith(x1, x2, y3, dv, y2)
    k4: exp(-(t * real_inverse(S) * t) + t * real_inverse(S) * (t * real_inverse(S)) / 2 * S) == exp(-(power(t, 2) / (2 * S))) == exp(-(power(t, 2) / (2 * S))) = by(ex, L.eq_refl)
    return linarith(mk, k2, k3a, ad, k4)


@theorem(theory="concentration")
def azuma(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
              c: Fn[nat, real], n: nat, t: real):
    h1, h2, h3 = given(martingale(M, P, F, X), all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= t)
    show(P({w for w in a if t <= X(n, w) - X(0, w)})
         <= exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))))

    def d(i: nat):
        return power(c(i), 2)

    for i in nat:
        q: 0 <= c(i) * c(i) = L.real_le_square
        pw: power(c(i), 2) == c(i) * c(i) = L.real_pow_2
        dn: 0 <= d(i) = linarith(q, pw)
    s0: 0 <= psum(lambda i: power(c(i), 2), n) = L.psum_nonneg(dn)
    if psum(lambda i: power(c(i), 2), n) == 0:
        z: psum(lambda i: power(c(i), 2), n) == 0
        p0 = L.martingale_def(h1)
        exX = L.conjD1(L.conjD2(L.conjD2(p0)))
        ex0: any(has_expect(M, P, X(0), v) for v in real) = exX
        q0, hq0 = choose(ex0)
        exn: any(has_expect(M, P, X(n), v) for v in real) = exX
        qn, hqn = choose(exn)
        hp = L.expect_space(hq0)
        sg = L.prob_space_sigma(hp)
        ra: random_var(M, X(n)) = L.expect_rv(hqn)
        rb: random_var(M, X(0)) = L.expect_rv(hq0)
        rd: random_var(M, lambda w: X(n, w) - X(0, w)) = L.rv_sub(sg, ra, rb)

        def Y(w: a):
            return X(n, w) - X(0, w)

        ev: {w for w in a if t <= X(n, w) - X(0, w)} in M = L.rv_ge(sg, rd, X=Y)
        le: P({w for w in a if t <= X(n, w) - X(0, w)}) <= 1 = L.prob_le_1(hp, ev)
        dv: power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)) == power(t, 2) * real_inverse(2 * psum(lambda i: power(c(i), 2), n)) = L.real_divide_def
        z2: 2 * psum(lambda i: power(c(i), 2), n) == 0 = linarith(z)
        iz: real_inverse(2 * psum(lambda i: power(c(i), 2), n)) == real_inverse(0) == real_inverse(0) = by(z2, L.eq_refl)
        i0: real_inverse(0) == 0 = L.real_inv_0
        iz0: real_inverse(2 * psum(lambda i: power(c(i), 2), n)) == 0 = linarith(iz, i0)
        dz0: power(t, 2) * real_inverse(2 * psum(lambda i: power(c(i), 2), n)) == power(t, 2) * 0 == power(t, 2) * 0 = by(iz0, L.eq_refl)
        dz1: power(t, 2) * 0 == 0 = ring
        dz: power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)) == 0 = linarith(dv, dz0, dz1)
        nd: -(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n))) == 0 = linarith(dz)
        ez1: exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) == exp(0) == exp(0) = by(nd, L.eq_refl)
        e00: exp(0) == 1 = L.real_exp_0
        ez: exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) == 1 = linarith(ez1, e00)
        r: P({w for w in a if t <= X(n, w) - X(0, w)}) <= exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) = linarith(le, ez)
    else:
        nz: ~(psum(lambda i: power(c(i), 2), n) == 0)
        pos: 0 < psum(lambda i: power(c(i), 2), n) = arith(s0, nz)
        rr: psum(lambda i: power(c(i), 2), n) == psum(lambda i: power(c(i), 2), n) = L.eq_refl
        r: P({w for w in a if t <= X(n, w) - X(0, w)}) <= exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) = azuma_pos(M=M, P=P, F=F, X=X, c=c, n=n, t=t, S=psum(lambda i: power(c(i), 2), n))
    r: P({w for w in a if t <= X(n, w) - X(0, w)}) <= exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) = auto


@theorem(theory="concentration")
def hoeffding_series(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real],
                     b: Fn[nat, real], c: Fn[nat, real], n: nat, t: real, e: real):
    "Hoeffding's inequality with the exponential given by its series."
    h1, h2, h3, h4, h5 = given(
        indep(M, P, X), all(all(b(i) <= X(i, w) and X(i, w) <= c(i) for w in a) for i in nat),
        all(has_expect(M, P, X(i), p(i)) for i in nat), 0 <= t,
        seq_lim(psum(lambda k: power(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n)), k) / of_nat(fact(k))), e))
    show(P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= e)
    s: seq_lim(psum(lambda k: power(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n)), k) / of_nat(fact(k))), exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n)))) = L.exp_seq_lim
    same: e == exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) = L.seq_lim_unique(h5, s)
    bound: P({w for w in a if t <= psum(lambda i: X(i, w) - p(i), n)}) <= exp(-(2 * power(t, 2) / psum(lambda i: power(c(i) - b(i), 2), n))) = hoeffding(M=M, P=P, X=X, p=p, b=b, c=c, n=n, t=t)
    return linarith(bound, same)


@theorem(theory="concentration")
def azuma_series(M: Set[Set[a]], P: Fn[Set[a], real], F: Fn[nat, Set[Set[a]]], X: Fn[nat, a, real],
                 c: Fn[nat, real], n: nat, t: real, e: real):
    "The Azuma-Hoeffding inequality with the exponential given by its series."
    h1, h2, h3, h4 = given(
        martingale(M, P, F, X), all(all(abs(X(Suc(k), w) - X(k, w)) <= c(k) for w in a) for k in nat), 0 <= t,
        seq_lim(psum(lambda k: power(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n))), k) / of_nat(fact(k))), e))
    show(P({w for w in a if t <= X(n, w) - X(0, w)}) <= e)
    s: seq_lim(psum(lambda k: power(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n))), k) / of_nat(fact(k))), exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n))))) = L.exp_seq_lim
    same: e == exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) = L.seq_lim_unique(h4, s)
    bound: P({w for w in a if t <= X(n, w) - X(0, w)}) <= exp(-(power(t, 2) / (2 * psum(lambda i: power(c(i), 2), n)))) = azuma(M=M, P=P, F=F, X=X, c=c, n=n, t=t)
    return linarith(bound, same)
