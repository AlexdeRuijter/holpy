# ruff: noqa: F821
"""Proofs of ``nat`` theorems.

``less_lesseqI`` does not cite ``less_lesseq`` (stored with a ``z3`` step and a ``sorry``)."""

from __future__ import annotations

from holpy.pyproof import L, Pred, by, choose, given, implies, show, theorem


@theorem(theory="nat")
def less_lesseqI(m: nat, n: nat):
    given(hle=m <= n, hne=~(m == n))
    show(m < n)
    assert any(n == m + p for p in nat), by(L.less_eq_exist, hle, name="ex")
    p = choose(ex)
    if p == 0:
        assert m == m + 0 == m + p == n, by(L.add_0_right, p == 0, n == m + p)
        assert False, by(L.negE)
        assert m < n, by(L.falseE)
    else:
        assert 0 < p, by(L.le_1_1)
        assert any(p == 0 + Suc(d) for d in nat), by(L.less_exist, name="exd")
        d = choose(exd)
        assert n == m + p == m + (0 + Suc(d)) == m + Suc(d), by(n == m + p, p == 0 + Suc(d), L.nat_plus_def_1)
        assert any(n == m + Suc(k) for k in nat), by(witness=d)
        assert m < n, by(L.less_exist)


@theorem(theory="nat")
def all_between_one(P: Pred[nat], n: nat):
    given(h=P(n))
    show(all(implies(n <= i, implies(i < Suc(n), P(i))) for i in nat))
    for i in nat:
        if n <= i:
            if i < Suc(n):
                assert i <= n, by(L.less_Suc_lesseq)
                assert (n <= i) & (i <= n), by(L.conjI)
                assert n == i, by(L.le_antisym)
                assert P(i), by(n == i, h)


@theorem(theory="nat")
def all_between_join(P: Pred[nat], a: nat, b: nat, c: nat):
    given(h1=all(implies(a <= i, implies(i < b, P(i))) for i in nat))
    given(h2=all(implies(b <= i, implies(i < c, P(i))) for i in nat))
    show(all(implies(a <= i, implies(i < c, P(i))) for i in nat))
    for i in nat:
        if a <= i:
            if i < c:
                assert (b <= i) | (i < b), by(L.let_cases)
                if b <= i:
                    assert P(i), by(h2)
                elif i < b:
                    assert P(i), by(h1)
