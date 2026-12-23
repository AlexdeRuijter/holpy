# ruff: noqa: F821, F841
"""Proofs of ``logic`` theorems."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, auto, by, choose, given, implies, show, theorem

a = TypeVar("a")

# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = []


@theorem(theory="logic")
def disj_conj_distribL2(A: bool, B: bool, C: bool):
    show(((A & B) | C) == ((A | C) & (B | C)))
    return auto


@theorem(theory="logic")
def not_or_elim1(p: bool, q: bool):
    given(~(p | q))
    show(~p)
    return auto


@theorem(theory="logic")
def not_or_elim2(p: bool, q: bool):
    given(~(p | q))
    show(~q)
    return auto


@theorem(theory="logic")
def disj_true_right(P: bool):
    show((P | True) == True)
    return auto


@theorem(theory="logic")
def conj_pos_neg(P: bool):
    show((P & ~P) == False)
    return auto


@theorem(theory="logic")
def conj_neg_pos(P: bool):
    show((~P & P) == False)
    return auto


@theorem(theory="logic")
def conj_same_atom(P: bool):
    show((P & P) == P)
    return auto


@theorem(theory="logic")
def disj_pos_neg(P: bool):
    show((P | ~P) == True)
    return auto


@theorem(theory="logic")
def disj_neg_pos(P: bool):
    show((~P | P) == True)
    return auto


@theorem(theory="logic")
def disj_same_atom(P: bool):
    show((P | P) == P)
    return auto


@theorem(theory="logic")
def neg_iff(P: bool, Q: bool):
    show((~(P == Q)) == (~P == Q))
    return auto


@theorem(theory="logic")
def neg_disj_pos_conj_other(P: bool, Q: bool):
    show((~P | (Q & P)) == (~P | Q))
    return auto


@theorem(theory="logic")
def neg_iff_both_sides(P: bool, Q: bool):
    show((P == Q) == (~P == ~Q))
    return auto


@theorem(theory="logic")
def pos_eq_neg(P: bool):
    show((P == ~P) == False)
    return auto


@theorem(theory="logic")
def neg_eq_pos(P: bool):
    show((~P == P) == False)
    return auto


@theorem(theory="logic")
def ite_to_disj(P: bool, Q: bool, R: bool):
    show((Q if P else R) == ((P & Q) | (~P & R)))
    if P:
        val: (Q if P else R) == Q = L.if_P
        return auto
    else:
        val: (Q if P else R) == R = L.if_not_P
        return auto


@theorem(theory="logic")
def ite_eq_value(P: bool, x: a, y: a, z: a):
    show(((x if P else y) == z) == ((P & (x == z)) | (~P & (y == z))))
    # `val` is not left in scope: `auto` runs forever on it next to `x == z`.
    if P:
        chain: (((x if P else y) == z) == (x == z)
                == ((P & (x == z)) | (~P & (y == z)))) = by(L.if_P, auto)
    else:
        chain: (((x if P else y) == z) == (y == z)
                == ((P & (x == z)) | (~P & (y == z)))) = by(L.if_not_P, auto)


@theorem(theory="logic")
def ite_cond_disj_to_conj(P: bool, Q: bool, x: a, y: a):
    show((x if P | Q else y) == (y if ~P & ~Q else x))
    if P | Q:
        neither: ~(~P & ~Q) = auto
        chain: (x if P | Q else y) == x == (y if ~P & ~Q else x) = by(L.if_P, L.if_not_P)
    else:
        neither: ~P & ~Q = auto
        chain: (x if P | Q else y) == y == (y if ~P & ~Q else x) = by(L.if_not_P, L.if_P)


@theorem(theory="logic")
def norm_neg_equality(P: bool, Q: bool):
    show((~P == Q) == (P == ~Q))
    return auto


@theorem(theory="logic")
def ite_elim_else_if(P: bool, Q: bool, x: a, y: a):
    show((x if P else (x if Q else y)) == (x if P | Q else y))
    if P:
        either: P | Q = auto
        chain: (x if P else (x if Q else y)) == x == (x if P | Q else y) = by(L.if_P, L.if_P)
    else:
        outer: (x if P else (x if Q else y)) == (x if Q else y) = L.if_not_P
        if Q:
            either: P | Q = auto
            chain: ((x if P else (x if Q else y)) == (x if Q else y) == x
                    == (x if P | Q else y)) = by(outer, L.if_P, L.if_P)
        else:
            neither: ~(P | Q) = auto
            chain: ((x if P else (x if Q else y)) == (x if Q else y) == y
                    == (x if P | Q else y)) = by(outer, L.if_not_P, L.if_not_P)


@theorem(theory="logic")
def conj_extend_exists(P: bool, Q: Pred[a], R: Pred[a]):
    given(p=P, ex=any(Q(t) & R(t) for t in a))
    show(any(Q(t) & (P & R(t)) for t in a))
    t = choose(ex)
    at_t: Q(t) & (P & R(t)) = auto
    return by(witness=t)


@theorem(theory="logic")
def exists_forall(P: Pred[a]):
    show(any(P(t) for t in a) == ~all(~P(t) for t in a))
    # Not from `not_exists`: its stored proof uses the z3 oracle.
    if any(P(t) for t in a):
        ex: any(P(t) for t in a)
        t = choose(ex)
        if all(~P(t) for t in a):
            no: ~P(t) = by(all(~P(u) for u in a))
            _: False = L.negE
        to: ~all(~P(t) for t in a) = L.negI
    if ~all(~P(t) for t in a):
        if any(P(t) for t in a):
            _: any(P(t) for t in a)
        else:
            for t in a:
                if P(t):
                    ex: any(P(t) for t in a) = by(witness=t)
                    _: False = L.negE
                no: ~P(t) = L.negI
            _: any(P(t) for t in a) = L.negE_gen
    return L.iffI


@theorem(theory="logic")
def veriT_not_implies1(P: bool, Q: bool):
    given(~implies(P, Q))
    show(P)
    return auto


@theorem(theory="logic")
def veriT_not_implies2(P: bool, Q: bool):
    given(~implies(P, Q))
    show(~Q)
    return auto


@theorem(theory="logic")
def conj_extend_exists1(P: Pred[a], Q: Pred[a], R: bool):
    given(r=R, ex=any(implies(Q(t), P(t)) for t in a))
    show(any(implies(Q(t), R & P(t)) for t in a))
    t = choose(ex)
    at_t: implies(Q(t), R & P(t)) = auto
    return by(witness=t)


@theorem(theory="logic")
def implies_or_assm(A: bool, B: bool):
    show(implies(A, B) | A)
    return auto


@theorem(theory="logic")
def implies_or_neg_concl(A: bool, B: bool):
    show(implies(A, B) | ~B)
    return auto


@theorem(theory="logic")
def forall_exists(P: Pred[a]):
    show(all(P(t) for t in a) == ~any(~P(t) for t in a))
    # Not from `not_all`: its stored proof uses the z3 oracle.
    if all(P(t) for t in a):
        if any(~P(t) for t in a):
            ex: any(~P(t) for t in a)
            t = choose(ex)
            yes: P(t) = by(all(P(u) for u in a))
            _: False = L.negE
        to: ~any(~P(t) for t in a) = L.negI
    if ~any(~P(t) for t in a):
        for t in a:
            if P(t):
                _: P(t)
            else:
                ex: any(~P(t) for t in a) = by(witness=t)
                _: P(t) = L.negE_gen
    return L.iffI


@theorem(theory="logic")
def disjI1_syllogism(P: bool, Q: bool, R: bool):
    given(implies(P | Q, R), P)
    show(R)
    return auto


@theorem(theory="logic")
def disjI2_syllogism(P: bool, Q: bool, R: bool):
    given(implies(P | Q, R), Q)
    show(R)
    return auto
