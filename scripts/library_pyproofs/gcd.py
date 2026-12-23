# ruff: noqa: F821, F841
"""Proofs of ``gcd`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, auto, by, given, show, theorem

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="gcd")
def divides_cases(n: nat, m: nat):
    given(h=divides(n, m))
    show((m == 0) | ((m == n) | (2 * n <= m)))
    if ~(m == 0):
        if ~(n == m):
            twice: 2 * n <= m = L.properly_divides_le_imp(h)
    return auto


@theorem(theory="gcd")
def gcd_le_min_eq(m: nat, n: nat):
    show((gcd(m, n) <= min(m, n)) == ((m == 0) == (n == 0)))
    if m <= n:
        if n == 0:
            m_le_0: m <= n == 0 = by(m <= n, n == 0)
            m0: m == 0 = L.nat_le_zero
        both_m: implies(m == 0, n == 0) == ((m == 0) == (n == 0)) = auto
        is_m: min(m, n) == m = L.min_simp1
        by_m: (gcd(m, n) <= min(m, n)) == (gcd(m, n) <= m) == implies(m == 0, n == 0) == ((m == 0) == (n == 0)) = by(
            is_m, L.gcd_le, both_m)
    else:
        if m == 0:
            m_le_n: m == 0 <= n = by(m == 0, L.le_0)
            n0: n == 0 = L.negE_gen
        both_n: implies(n == 0, m == 0) == ((m == 0) == (n == 0)) = auto
        is_n: min(m, n) == (m if m <= n else n) == n = by(L.min_def, L.if_not_P)
        by_n: ((gcd(m, n) <= min(m, n)) == (gcd(n, m) <= n) == implies(n == 0, m == 0) == ((m == 0) == (n == 0))) = by(
            (is_n, L.gcd_comm(m, n)), L.gcd_le, both_n)
