# ruff: noqa: F821
"""pyproof proofs of foundation theorems of the bundled library.

Each function is a pyproof proof (see :mod:`holpy.pyproof`): it is never executed, its
source is compiled by ``scripts/prove_foundations.py`` in the library theory as it stands
just before the theorem of the same name, so it may only cite earlier items. The compiled
proof is stored in the theory JSON. Theorems that pyproof cannot express yet are proved by
ProofTerm builders in ``prove_foundations.py`` instead.
"""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, auto, by, implies, nat, real, show  # noqa: F401

a = TypeVar("a")
b = TypeVar("b")


# --- logic --------------------------------------------------------------------


def not_imp(A: bool, B: bool):
    show((~implies(A, B)) == (A & ~B))
    if ~implies(A, B):
        if ~A:
            if A:
                assert B, by(L.negE_gen)
            assert False, by(L.negE)
            assert A, by(L.falseE)
        assert A, by(L.contradiction)
        if B:
            if A:
                assert B
            assert False, by(L.negE)
        assert ~B, by(L.negI)
        assert A & ~B, by(L.conjI)
    if A & ~B:
        assert A, by(L.conjD1)
        assert ~B, by(L.conjD2)
        if implies(A, B):
            assert B, by(auto)
            assert False, by(L.negE)
        assert ~implies(A, B), by(L.negI)
    assert (~implies(A, B)) == (A & ~B), by(L.iffI)


def imply_neg(P: bool, Q: bool):
    show(implies(P, Q) == implies(~Q, ~P))
    if implies(P, Q):
        if ~Q:
            if P:
                assert Q, by(auto)
                assert False, by(L.negE)
            assert ~P, by(L.negI)
    if implies(~Q, ~P):
        if P:
            if ~Q:
                assert ~P, by(auto)
                assert False, by(L.negE)
                assert Q, by(L.falseE)
            assert Q, by(L.contradiction)
    assert implies(P, Q) == implies(~Q, ~P), by(L.iffI)


# --- nat ----------------------------------------------------------------------


def bit0_neq(m: nat, n: nat):
    show(implies(~(m == n), ~(bit0(m) == bit0(n))))
    match m:
        case 0:
            assert bit0(0) == 0 + 0 == 0, by(L.bit0_def, L.add_0_right, name="b0")
            match n:
                case 0:
                    if ~(0 == 0):
                        assert 0 == 0, by(L.eq_refl)
                        assert False, by(L.negE)
                        assert ~(bit0(0) == bit0(0)), by(L.falseE)
                case Suc(j):
                    assert ((bit0(0) == bit0(j + 1)) == (bit0(j + 1) == bit0(0))), by(L.eq_sym_eq, name="sy1")
                    assert ((j + 1) == 0) == (0 == (j + 1)), by(L.eq_sym_eq, name="sy0")
                    if ~(0 == (j + 1)):
                        if (j + 1) == 0:
                            assert 0 == (j + 1), by(L.eq_implies1)
                            assert False, by(L.negE)
                        assert ~((j + 1) == 0), by(L.negI)
                        assert ~(bit0(j + 1) == 0), by(L.bit0_nonzero)
                        if bit0(0) == bit0(j + 1):
                            assert bit0(j + 1) == bit0(0), by(L.eq_implies1, name="rv")
                            assert bit0(j + 1) == bit0(0) == 0, by(rv, b0, name="rv2")
                            assert False, by(L.negE)
                        assert ~(bit0(0) == bit0(j + 1)), by(L.negI)
        case Suc(k):
            ih = bit0_neq(k, Pre(n))  # noqa: F841 (a fact in scope for the steps below)
            match n:
                case 0:
                    assert bit0(0) == 0 + 0 == 0, by(L.bit0_def, L.add_0_right, name="b0")
                    if ~((k + 1) == 0):
                        assert ~(bit0(k + 1) == 0), by(L.bit0_nonzero)
                        if bit0(k + 1) == bit0(0):
                            assert bit0(k + 1) == bit0(0) == 0, by(bit0(k + 1) == bit0(0), b0)
                            assert False, by(L.negE)
                        assert ~(bit0(k + 1) == bit0(0)), by(L.negI)
                case Suc(j):
                    assert Pre(j + 1) == j, by(L.Pre_add1, name="hp")
                    if ~((k + 1) == (j + 1)):
                        if k == j:
                            assert (k + 1) == (j + 1) == (j + 1), by(k == j, L.eq_refl)
                            assert False, by(L.negE)
                        assert ~(k == j), by(L.negI)
                        assert (~(k == Pre(j + 1))) == (~(k == j)) == (~(k == j)), by(hp, L.eq_refl, name="n1")
                        assert ((~(k == Pre(j + 1))) == (~(k == j))) == ((~(k == j)) == (~(k == Pre(j + 1)))), by(L.eq_sym_eq, name="sn1")
                        assert (~(k == j)) == (~(k == Pre(j + 1))), by(L.eq_implies1, name="sn2")
                        assert ~(k == Pre(j + 1)), by(L.eq_implies1)
                        assert ~(bit0(k) == bit0(Pre(j + 1))), by(auto)
                        assert (~(bit0(k) == bit0(Pre(j + 1)))) == (~(bit0(k) == bit0(j))) == (~(bit0(k) == bit0(j))), by(hp, L.eq_refl, name="n2")
                        assert ~(bit0(k) == bit0(j)), by(L.eq_implies1)
                        if bit0(k + 1) == bit0(j + 1):
                            assert bit0(k + 1) == (k + k) + 1 + 1, by(L.bit0_def, ring, name="d1")
                            assert bit0(j + 1) == (j + j) + 1 + 1, by(L.bit0_def, ring, name="d2")
                            assert ((bit0(k + 1) == (k + k) + 1 + 1)) == ((k + k) + 1 + 1 == bit0(k + 1)), by(L.eq_sym_eq, name="sd1")
                            assert (k + k) + 1 + 1 == bit0(k + 1), by(L.eq_implies1, name="d1r")
                            assert (k + k) + 1 + 1 == bit0(k + 1) == bit0(j + 1) == (j + j) + 1 + 1, by(d1r, bit0(k + 1) == bit0(j + 1), d2, name="dd")
                            assert k + k + 1 == j + j + 1, by(L.add_cancel_right)
                            assert k + k == j + j, by(L.add_cancel_right)
                            assert bit0(j) == j + j == j + j, by(L.bit0_def, L.eq_refl, name="ej")
                            assert (bit0(j) == j + j) == (j + j == bit0(j)), by(L.eq_sym_eq, name="sj")
                            assert j + j == bit0(j), by(L.eq_implies1, name="ej2")
                            assert bit0(k) == k + k == j + j == bit0(j), by(L.bit0_def, k + k == j + j, ej2, name="kj")
                            assert False, by(L.negE)
                        assert ~(bit0(k + 1) == bit0(j + 1)), by(L.negI)


def bit1_neq(m: nat, n: nat):
    show(implies(~(m == n), ~(bit1(m) == bit1(n))))
    if ~(m == n):
        assert ~(bit0(m) == bit0(n)), by(L.bit0_neq)
        if bit1(m) == bit1(n):
            assert bit0(m) + 1 == m + m + 1 == bit1(m) == bit1(n) == n + n + 1 == bit0(n) + 1, by(L.bit0_def, L.bit1_def, bit1(m) == bit1(n), L.bit1_def, L.bit0_def)
            assert bit0(m) == bit0(n), by(L.add_cancel_right)
            assert False, by(L.negE)
        assert ~(bit1(m) == bit1(n)), by(L.negI)


def bit0_neq_one(m: nat):
    show(~(bit0(m) == 1))
    assert ~(bit0(m) == bit1(0)), by(L.bit0_bit1_neq)
    assert bit1(0) == 0 + 0 + 1 == 0 + 1 == 1, by(L.bit1_def, L.nat_plus_def_1, L.nat_plus_def_1, name="b10")
    if bit0(m) == 1:
        assert bit0(m) == 1 == bit1(0), by(bit0(m) == 1, b10)
        assert False, by(L.negE)
    assert ~(bit0(m) == 1), by(L.negI)


def bit1_neq_one(m: nat):
    show(implies(~(m == 0), ~(bit1(m) == 1)))
    if ~(m == 0):
        if bit1(m) == 1:
            assert m + m + 1 == bit1(m) == 1 == 0 + 1, by(L.bit1_def, bit1(m) == 1, L.nat_plus_def_1)
            assert m + m == 0, by(L.add_cancel_right)
            assert (m == 0) & (m == 0), by(L.add_is_zero)
            assert m == 0, by(L.conjD1)
            assert False, by(L.negE)
        assert ~(bit1(m) == 1), by(L.negI)


def less_lesseq(m: nat, n: nat):
    show((m < n) == ((m <= n) & ~(m == n)))
    if m < n:
        assert m <= n, by(L.lt_imp_le)
        assert any(n == m + Suc(d) for d in nat), by(L.less_exist, name="hx")
        k = choose(hx)
        if m == n:
            assert m == n == m + Suc(k), by(m == n, n == m + Suc(k), name="hf")
            assert (m + Suc(k) == m) == (m == m + Suc(k)), by(L.eq_sym_eq)
            assert m + Suc(k) == m, by(auto)
            assert (m + Suc(k) == m) == (Suc(k) == 0), by(L.eq_add_lcancel_0)
            assert Suc(k) == 0, by(auto)
            assert (Suc(k) == 0) == (0 == Suc(k)), by(L.eq_sym_eq)
            assert ~(0 == Suc(k)), by(L.nat_zero_Suc_neq)
            assert 0 == Suc(k), by(auto)
            assert False, by(L.negE)
        assert ~(m == n), by(L.negI)
        assert (m <= n) & ~(m == n), by(L.conjI)
    if (m <= n) & ~(m == n):
        assert m <= n, by(L.conjD1)
        assert ~(m == n), by(L.conjD2)
        assert any(n == m + p for p in nat), by(L.less_eq_exist, name="hp")
        q = choose(hp)
        if q == 0:
            assert m == m + 0 == m + q == n, by(L.add_0_right, q == 0, n == m + q)
            assert False, by(L.negE)
            assert m < n, by(L.falseE)
        else:
            assert 0 < q, by(L.le_1_1)
            assert any(q == 0 + Suc(d) for d in nat), by(L.less_exist, name="hq")
            j = choose(hq)
            assert n == m + q == m + (0 + Suc(j)) == m + Suc(j), by(n == m + q, q == 0 + Suc(j), auto)
            assert any(n == m + Suc(d) for d in nat), by(witness=j)
            assert m < n, by(L.less_exist)
    assert (m < n) == ((m <= n) & ~(m == n)), by(L.iffI)


def less_lesseqI(m: nat, n: nat):
    show(implies(m <= n, implies(~(m == n), m < n)))
    if m <= n:
        if ~(m == n):
            assert (m <= n) & ~(m == n), by(L.conjI)
            assert m < n, by(L.less_lesseq)


def le_antisym(m: nat, n: nat):
    show(((m <= n) & (n <= m)) == (m == n))
    match m:
        case 0:
            assert (n <= 0) == (n == 0), by(L.nat_less_eq_def_1)
            assert (n == 0) == (0 == n), by(L.eq_sym_eq)
            assert ((n <= 0) == (n == 0)) == ((n == 0) == (n <= 0)), by(L.eq_sym_eq, name="sn")
            assert (n == 0) == (n <= 0), by(L.eq_implies1, name="sn2")
            assert 0 <= n, by(L.le_0)
            if (0 <= n) & (n <= 0):
                assert n <= 0, by(L.conjD2)
                assert n == 0, by(L.eq_implies1)
                assert 0 == n, by(L.eq_implies1)
            if 0 == n:
                assert (0 == n) == (n == 0), by(L.eq_sym_eq)
                assert n == 0, by(L.eq_implies1)
                assert n <= 0, by(L.eq_implies1)
                assert (0 <= n) & (n <= 0), by(L.conjI)
            assert (((0 <= n) & (n <= 0))) == (0 == n), by(L.iffI)
        case Suc(k):
            ih = le_antisym(k, Pre(n))  # noqa: F841 (a fact in scope for the steps below)
            match n:
                case 0:
                    assert ((k + 1) <= 0) == ((k + 1) == 0), by(L.nat_less_eq_def_1)
                    assert ((k + 1) == 0) == (0 == (k + 1)), by(L.eq_sym_eq)
                    assert ~(0 == (k + 1)), by(L.add_1_right, L.nat_zero_Suc_neq)
                    if ((k + 1) <= 0) & (0 <= (k + 1)):
                        assert (k + 1) <= 0, by(L.conjD1)
                        assert (k + 1) == 0, by(L.eq_implies1)
                        assert 0 == (k + 1), by(L.eq_implies1)
                        assert False, by(L.negE)
                        assert (k + 1) == 0, by(L.falseE)
                    if (k + 1) == 0:
                        assert 0 == (k + 1), by(L.eq_implies1)
                        assert False, by(L.negE)
                        assert ((k + 1) <= 0) & (0 <= (k + 1)), by(L.falseE)
                    assert ((k + 1 <= 0) & (0 <= (k + 1))) == ((k + 1) == 0), by(L.iffI)
                case Suc(j):
                    assert Pre(j + 1) == j, by(L.Pre_add1, name="hp")
                    assert (k <= Pre(j + 1)) == (k <= j) == (k <= j), by(hp, L.eq_refl, name="a1")
                    assert (Pre(j + 1) <= k) == (j <= k) == (j <= k), by(hp, L.eq_refl, name="a2")
                    assert (k == Pre(j + 1)) == (k == j) == (k == j), by(hp, L.eq_refl, name="a3")
                    assert ((k <= Pre(j + 1)) == (k <= j)) == ((k <= j) == (k <= Pre(j + 1))), by(L.eq_sym_eq, name="s1")
                    assert (k <= j) == (k <= Pre(j + 1)), by(L.eq_implies1, name="b1")
                    assert ((Pre(j + 1) <= k) == (j <= k)) == ((j <= k) == (Pre(j + 1) <= k)), by(L.eq_sym_eq, name="s2")
                    assert (j <= k) == (Pre(j + 1) <= k), by(L.eq_implies1, name="b2")
                    assert ((k == Pre(j + 1)) == (k == j)) == ((k == j) == (k == Pre(j + 1))), by(L.eq_sym_eq, name="s3")
                    assert (k == j) == (k == Pre(j + 1)), by(L.eq_implies1, name="b3")
                    if (k <= j) & (j <= k):
                        assert k <= j, by(L.conjD1)
                        assert j <= k, by(L.conjD2)
                        assert k <= Pre(j + 1), by(L.eq_implies1, name="c1")
                        assert Pre(j + 1) <= k, by(L.eq_implies1, name="c2")
                        assert (k <= Pre(j + 1)) & (Pre(j + 1) <= k), by(L.conjI)
                        assert k == Pre(j + 1), by(L.eq_implies1)
                        assert k == j, by(L.eq_implies1)
                    if k == j:
                        assert k == j <= j, by(k == j, L.less_eq_refl)
                        assert (k == j) == (j == k), by(L.eq_sym_eq)
                        assert j == k, by(L.eq_implies1)
                        assert j <= j == k, by(L.less_eq_refl, j == k)
                        assert (k <= j) & (j <= k), by(L.conjI)
                    assert ((k <= j) & (j <= k)) == (k == j), by(L.iffI)
                    assert ((k + 1) <= (j + 1)) == (Suc(k) <= Suc(j)) == (k <= j), by((L.add_1_right, L.add_1_right), L.le_suc, name="l1")
                    assert ((j + 1) <= (k + 1)) == (Suc(j) <= Suc(k)) == (j <= k), by((L.add_1_right, L.add_1_right), L.le_suc, name="l2")
                    if (k + 1) == (j + 1):
                        assert k == j, by(L.add_cancel_right)
                    if k == j:
                        assert (k + 1) == (j + 1) == (j + 1), by(k == j, L.eq_refl)
                    assert ((k + 1) == (j + 1)) == (k == j), by(L.iffI)
                    if ((k + 1) <= (j + 1)) & ((j + 1) <= (k + 1)):
                        assert (k + 1) <= (j + 1), by(L.conjD1)
                        assert (j + 1) <= (k + 1), by(L.conjD2)
                        assert k <= j, by(L.eq_implies1)
                        assert j <= k, by(L.eq_implies1)
                        assert (k <= j) & (j <= k), by(L.conjI)
                        assert k == j, by(L.eq_implies1)
                        assert (k + 1) == (j + 1) == (j + 1), by(k == j, L.eq_refl)
                    if (k + 1) == (j + 1):
                        assert k == j, by(L.add_cancel_right)
                        assert (k + 1) == (j + 1) <= (j + 1), by((k + 1) == (j + 1), L.less_eq_refl)
                        assert (k == j) == (j == k), by(L.eq_sym_eq)
                        assert j == k, by(L.eq_implies1)
                        assert (j + 1) == (k + 1) == (k + 1), by(j == k, L.eq_refl)
                        assert (j + 1) == (k + 1) <= (k + 1), by((j + 1) == (k + 1), L.less_eq_refl)
                        assert ((k + 1) <= (j + 1)) & ((j + 1) <= (k + 1)), by(L.conjI)
                    assert (((k + 1) <= (j + 1)) & ((j + 1) <= (k + 1))) == ((k + 1) == (j + 1)), by(L.iffI)


def lt_antisym(m: nat, n: nat):
    show(~((m < n) & (n < m)))
    if (m < n) & (n < m):
        assert m < n, by(L.conjD1)
        assert n < m, by(L.conjD2)
        assert m <= n, by(L.lt_imp_le)
        assert n <= m, by(L.lt_imp_le)
        assert (m <= n) & (n <= m), by(L.conjI)
        assert ((m <= n) & (n <= m)) == (m == n), by(L.le_antisym, name="ha")
        assert m == n, by(L.eq_implies1)
        assert (m < n) == ((m <= n) & ~(m == n)), by(L.less_lesseq, name="hl")
        assert (m <= n) & ~(m == n), by(L.eq_implies1)
        assert ~(m == n), by(L.conjD2)
        assert False, by(L.negE)
    assert ~((m < n) & (n < m)), by(L.negI)


def let_antisym(m: nat, n: nat):
    show(~((m <= n) & (n < m)))
    if (m <= n) & (n < m):
        assert m <= n, by(L.conjD1)
        assert n < m, by(L.conjD2)
        assert n <= m, by(L.lt_imp_le)
        assert (m <= n) & (n <= m), by(L.conjI)
        assert ((m <= n) & (n <= m)) == (m == n), by(L.le_antisym, name="ha")
        assert m == n, by(L.eq_implies1)
        assert (m == n) == (n == m), by(L.eq_sym_eq, name="sy")
        assert n == m, by(L.eq_implies1)
        assert (n < m) == ((n <= m) & ~(n == m)), by(L.less_lesseq, name="hl")
        assert (n <= m) & ~(n == m), by(L.eq_implies1)
        assert ~(n == m), by(L.conjD2)
        assert False, by(L.negE)
    assert ~((m <= n) & (n < m)), by(L.negI)


def nat_minus_suc(x: nat, y: nat):
    show(Suc(x) - Suc(y) == x - y)
    assert Suc(x) - Suc(y) == x - y, by((L.nat_minus_def_2, L.nat_minus_presuc))


def sub_eq_0(x: nat, y: nat):
    show((x - y == 0) == (x <= y))
    match y:
        case 0:
            assert (x - 0 == 0) == (x <= 0), by((L.nat_minus_def_1, L.nat_less_eq_def_1))
        case Suc(b):
            if x == 0:
                assert x - (b + 1) == 0 - (b + 1) == 0, by(x == 0, L.nat_minus_l0)
                assert x <= b + 1, by(x == 0, L.le_0)
                if x - (b + 1) == 0:
                    assert x <= b + 1
                if x <= b + 1:
                    assert x - (b + 1) == 0
                assert (x - (b + 1) == 0) == (x <= b + 1), by(L.iffI)
            else:
                assert 0 < x, by(L.le_1_1)
                assert Suc(Pre(x)) == x, by(L.Suc_Pre, name="hsp")
                ih = sub_eq_0(Pre(x), b)
                assert Suc(Pre(x)) - Suc(b) == x - Suc(b) == x - (b + 1), by(hsp, L.add_1_right, name="e0")
                assert x - (b + 1) == Suc(Pre(x)) - Suc(b) == Pre(x) - b, by(e0, L.nat_minus_suc, name="e1")
                assert (Suc(Pre(x)) <= Suc(b)) == (x <= Suc(b)) == (x <= b + 1), by(hsp, L.add_1_right, name="f0")
                assert (x <= b + 1) == (Suc(Pre(x)) <= Suc(b)) == (Pre(x) <= b), by(f0, L.le_suc, name="e2")
                assert (x - (b + 1) == 0) == (Pre(x) - b == 0) == (Pre(x) <= b) == (x <= b + 1), by(e1, ih, e2)


# --- real ---------------------------------------------------------------------


def real_le_lt(x: real, y: real):
    show((x <= y) == ((x < y) | (x == y)))
    if x <= y:
        if x == y:
            assert (x < y) | (x == y), by(L.disjI2)
        else:
            assert (x <= y) & ~(x == y), by(L.conjI)
            assert x < y, by(L.real_lt_le)
            assert (x < y) | (x == y), by(L.disjI1)
    if (x < y) | (x == y):
        if x < y:
            assert (x <= y) & ~(x == y), by(L.real_lt_le)
            assert x <= y, by(L.conjD1)
        if x == y:
            assert x == y <= y, by(x == y, L.real_le_refl)
        assert x <= y, by(L.disjE)
    assert (x <= y) == ((x < y) | (x == y)), by(L.iffI)


def real_inv_neg(x: real):
    show(real_inverse(-x) == -real_inverse(x))
    if x == 0:
        assert real_inverse(-x) == real_inverse(-0) == real_inverse(0) == 0 == -0 == -real_inverse(0) == -real_inverse(x), by(x == 0, L.real_neg_0, L.real_inv_0, L.real_neg_0, L.real_inv_0, x == 0)
    else:
        assert real_inverse(x) * x == 1, by(L.real_mul_linv)
        assert -real_inverse(x) * -x == -(real_inverse(x) * -x) == --(real_inverse(x) * x) == real_inverse(x) * x == 1, by(L.real_mul_lneg, L.real_mul_rneg, L.real_neg_neg, L.real_mul_linv)
        assert real_inverse(-x) == -real_inverse(x), by(L.real_mul_linv_uniq)
