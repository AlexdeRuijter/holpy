"""Proofs of ``iterate`` theorems."""

from __future__ import annotations

from holpy.pyproof import L, blast, by, given, linarith, nat, show, theorem


@theorem(theory="iterate")
def natseg_rrec(m: nat, n: nat):
    le = given(m <= n)
    show(insert(n, nat_interval(m, n - 1)) == nat_interval(m, n))
    left = insert(n, nat_interval(m, n - 1))
    if n == 0:  # n - 1 is 0 for n = 0, so the bound x <= n - 1 needs two cases
        le1: n <= 1 = linarith(n == 0)
        zero: n - 1 == 0 = by(L.sub_eq_0, le1)
        bounds: n - 1 <= n and n <= n - 1 + 1 = linarith(zero, n == 0)
    else:
        one: 1 <= n = linarith
        pre: n - 1 + 1 == n = L.sub_add(one)
        bounds: n - 1 <= n and n <= n - 1 + 1 = linarith(pre)
    for x in nat:
        inner: (x in nat_interval(m, n - 1)) == (m <= x and x <= n - 1) = by(L.nat_interval_def, L.member_collect)
        whole: (x in nat_interval(m, n)) == (m <= x and x <= n) = by(L.nat_interval_def, L.member_collect)
        ins: (x in left) == (x == n or x in nat_interval(m, n - 1)) = L.member_insert
        if x == n:
            top: m <= x and x <= n = linarith(le, x == n)
        if m <= x and x <= n - 1:
            low: m <= x and x <= n = linarith(bounds, m <= x and x <= n - 1)
        if m <= x and x <= n:
            if x != n:
                below: m <= x and x <= n - 1 = linarith(bounds, m <= x and x <= n, x != n)
        same: (x in left) == (x in nat_interval(m, n)) = by(blast)
    return L.set_equal_iff
