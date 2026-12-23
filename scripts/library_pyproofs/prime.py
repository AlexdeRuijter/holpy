# ruff: noqa: F821, F841
"""Proofs of ``prime`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, given, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="prime")
def coprime_rexp(m: nat, n: nat, k: nat):
    show(coprime(m, power(n, k)) == (coprime(m, n) | (k == 0)))
    match k:
        case 0:
            one: power(n, 0) == 1 = L.nat_nat_power_def_1
            base: coprime(m, power(n, 0)) = by(one, L.coprime_1)
            return auto
        case Suc(j):
            if coprime(m, power(n, j + 1)):
                split: coprime(m, n * power(n, j)) = by(L.nat_power_add1)
                base: coprime(m, n) = L.coprime_rmul2
            if coprime(m, n):
                pow_ok: coprime(m, power(n, j + 1)) = L.coprime_exp
            nz: ~(j + 1 == 0) = by(auto, L.add_is_zero, L.one_nonzero)
            return auto


@theorem(theory="prime")
def distinct_prime_coprime(p: nat, q: nat):
    given(hp=prime(p), hq=prime(q), ne=~(p == q))
    show(coprime(p, q))
    p_not_1: ~(p == 1) & all(implies(divides(x, p), (x == 1) | (x == p)) for x in nat) = by(L.prime_def, hp)
    of_q: ~(q == 1) & all(implies(divides(x, q), (x == 1) | (x == q)) for x in nat) = by(L.prime_def, hq)
    only: all(implies(divides(x, q), (x == 1) | (x == q)) for x in nat) = L.conjD2(of_q)
    if divides(p, q):
        p_cases: (p == 1) | (p == q) = only
    split: divides(p, q) | coprime(p, q) = L.prime_coprime_strong(hp)
    return auto


@theorem(theory="prime")
def finite_exp_le(p: nat, P: Pred[nat], n: nat):
    given(h=2 <= p)
    show(finite({j for j in nat if P(j) & (power(p, j) <= n)}))
    for j in {j for j in nat if P(j) & (power(p, j) <= n)}:
        iff: (j in {j for j in nat if P(j) & (power(p, j) <= n)}) == (P(j) & (power(p, j) <= n)) = L.member_collect
        small: power(p, j) <= n = auto
        exp: j < power(2, j) = L.lt_pow2_refl
        le: j <= power(2, j) <= power(p, j) <= n = by(L.lt_imp_le, L.exp_mono_le_imp, small)
        mem: j in {j for j in nat if j <= n} = L.member_collect(le)
    sub: {j for j in nat if P(j) & (power(p, j) <= n)} <= {j for j in nat if j <= n} = L.subsetI
    fin: finite({j for j in nat if j <= n}) = L.finite_natseg_le
    return L.finite_subset
