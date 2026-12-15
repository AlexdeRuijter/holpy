# ruff: noqa: F821
"""Proofs of the ``limits`` theorems: ε/N arguments with ``N1 + N2`` past both thresholds."""

from __future__ import annotations

from holpy.pyproof import L, by, choose, given, show, theorem


@theorem(theory="limits")
def has_limit_D2_pp(f: Fn[nat, real], x: real, e: real):
    given(hl=has_limit(f, x), he=0 < e)
    show(any(abs(f(n) - x) < e for n in nat))
    assert any(all(abs(f(n) - x) < e for n in nat if N <= n) for N in nat), \
        by(L.has_limit_D1, hl, he, name="ev")
    N = choose(ev)
    assert N <= N, by(L.less_eq_refl)
    assert abs(f(N) - x) < e, by(auto)
    assert any(abs(f(n) - x) < e for n in nat), by(witness=N)


@theorem(theory="limits")
def has_limit_unique_pp(f: Fn[nat, real], x: real, y: real):
    given(hx=has_limit(f, x), hy=has_limit(f, y))
    show(x == y)
    if x < y:
        assert 0 < (y - x) / 2, by(linarith)
        assert any(all(abs(f(n) - x) < (y - x) / 2 for n in nat if N <= n) for N in nat), \
            by(L.has_limit_D1, hx, name="ex1")
        assert any(all(abs(f(n) - y) < (y - x) / 2 for n in nat if N <= n) for N in nat), \
            by(L.has_limit_D1, hy, name="ex2")
        N1 = choose(ex1)
        N2 = choose(ex2)
        assert N1 <= N1 + N2, by(L.le_add)
        assert N2 <= N2 + N1 == N1 + N2, by(L.le_add, L.add_comm)
        assert abs(f(N1 + N2) - x) < (y - x) / 2, by(auto)
        assert abs(f(N1 + N2) - y) < (y - x) / 2, by(auto)
        assert x == y, by(linarith)
    else:
        assert y <= x, by(linarith)
        if y < x:
            assert 0 < (x - y) / 2, by(linarith)
            assert any(all(abs(f(n) - x) < (x - y) / 2 for n in nat if N <= n) for N in nat), \
                by(L.has_limit_D1, hx, name="ex3")
            assert any(all(abs(f(n) - y) < (x - y) / 2 for n in nat if N <= n) for N in nat), \
                by(L.has_limit_D1, hy, name="ex4")
            N3 = choose(ex3)
            N4 = choose(ex4)
            assert N3 <= N3 + N4, by(L.le_add)
            assert N4 <= N4 + N3 == N3 + N4, by(L.le_add, L.add_comm)
            assert abs(f(N3 + N4) - x) < (x - y) / 2, by(auto)
            assert abs(f(N3 + N4) - y) < (x - y) / 2, by(auto)
            assert x == y, by(linarith)
        else:
            assert x == y, by(linarith)


@theorem(theory="limits")
def has_limit_add_pp(f: Fn[nat, real], g: Fn[nat, real], x: real, y: real):
    given(hf=has_limit(f, x), hg=has_limit(g, y))
    show(has_limit(lambda n: f(n) + g(n), x + y))
    for e in real:
        if 0 < e:
            assert 0 < e / 2, by(linarith)
            assert any(all(abs(f(n) - x) < e / 2 for n in nat if N <= n) for N in nat), \
                by(L.has_limit_D1, hf, name="ef")
            assert any(all(abs(g(n) - y) < e / 2 for n in nat if N <= n) for N in nat), \
                by(L.has_limit_D1, hg, name="eg")
            N1 = choose(ef)
            N2 = choose(eg)
            for n in nat:
                if N1 + N2 <= n:
                    assert N1 <= N1 + N2, by(L.le_add)
                    assert N2 <= N2 + N1 == N1 + N2, by(L.le_add, L.add_comm)
                    assert N1 <= n, by(L.less_eq_trans)
                    assert N2 <= n, by(L.less_eq_trans)
                    assert abs(f(n) - x) < e / 2, by(auto)
                    assert abs(g(n) - y) < e / 2, by(auto)
                    assert abs(f(n) + g(n) - (x + y)) < e, by(linarith)
            assert any(all(abs(f(n) + g(n) - (x + y)) < e for n in nat if N <= n) for N in nat), \
                by(witness=N1 + N2)
    assert has_limit(lambda n: f(n) + g(n), x + y), by(L.has_limit_def)
