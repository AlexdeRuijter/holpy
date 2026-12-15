# ruff: noqa: F821
"""Proofs of ``nat`` theorems.

``less_lesseqI`` does not cite ``less_lesseq`` (stored with a ``z3`` step and a ``sorry``)."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem


@theorem(theory="nat")
def less_lesseqI_pp(m: nat, n: nat):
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
