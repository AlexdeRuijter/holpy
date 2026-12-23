# ruff: noqa: F722, F821, F841
"""Proofs of ``hoare`` theorems.

Each elimination lemma goes through ``Sem_cases``, one block per rule of ``Sem``. The rules
for the other commands are closed by the lemma that their constructors differ."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import L, auto, by, given, register_domain, show, theorem
from holpy.pyproof.registries import Domain
from holpy.syntax import parser

a = TypeVar("a")
b = TypeVar("b")


# `for x in D` has no spelling for a compound type, so the types quantified over get names.
for _name, _type in (("programs", "'a com"), ("tests", "'a => bool"), ("maps", "'a => 'a"),
                     ("updates", "('a => 'b) => 'a => 'b")):
    register_domain(_name)(lambda _compiler, _expr, T=_type: Domain(parser.parse_type(T)))


# Helper theorems this theory lacks: (theorem it follows, item without proof).
NEW: list[tuple[str, dict]] = [
    ("Sem_Seq_elim", {
        "name": "Sem_Basic_elim", "ty": "thm",
        "vars": {"f": "'a ⇒ 'a", "s": "'a", "s2": "'a"},
        "prop": "Sem (Basic f) s s2 ⟶ s2 = f s"}),
    ("Sem_Basic_elim", {
        "name": "Sem_Cond_elim", "ty": "thm",
        "vars": {"b": "'a ⇒ bool", "c1": "'a com", "c2": "'a com", "s": "'a", "s2": "'a"},
        "prop": "Sem (Cond b c1 c2) s s2 ⟶ b s ∧ Sem c1 s s2 ∨ ¬(b s) ∧ Sem c2 s s2"}),
]


@theorem(theory="hoare")
def Sem_Seq_elim(c1: "'a com", c2: "'a com", s: a, s2: a):
    given(h=Sem(Seq(c1, c2), s, s2))
    show(any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a))
    for g, t in product(maps, a):
        if Seq(c1, c2) == Basic(g):
            if s == t:
                if s2 == g(t):
                    clash: Basic(g) == Seq(c1, c2) = L.eq_sym_eq
                    ne: ~(Basic(g) == Seq(c1, c2)) = L.com_Basic_Seq_neq
                    _: any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a) = L.negE_gen
    for d1, t, t3, d2, t2 in product(programs, a, a, programs, a):
        if Seq(c1, c2) == Seq(d1, d2):
            if s == t:
                if s2 == t2:
                    if Sem(d1, t, t3):
                        if Sem(d2, t3, t2):
                            mid: Sem(c1, s, t3) & Sem(c2, t3, s2) = by(auto, L.com_Seq_inject)
                            _: any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a) = by(witness=t3)
    for p, t, d1, t2, d2 in product(tests, a, programs, a, programs):
        if Seq(c1, c2) == Cond(p, d1, d2):
            if s == t:
                if s2 == t2:
                    if p(t):
                        if Sem(d1, t, t2):
                            ne: ~(Seq(c1, c2) == Cond(p, d1, d2)) = L.com_Seq_Cond_neq
                            _: any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a) = L.negE_gen
    for p, t, d2, t2, d1 in product(tests, a, programs, a, programs):
        if Seq(c1, c2) == Cond(p, d1, d2):
            if s == t:
                if s2 == t2:
                    if ~p(t):
                        if Sem(d2, t, t2):
                            ne: ~(Seq(c1, c2) == Cond(p, d1, d2)) = L.com_Seq_Cond_neq
                            _: any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a) = L.negE_gen
    for p, t, inv, d in product(tests, a, tests, programs):
        if Seq(c1, c2) == While(p, inv, d):
            if s == t:
                if s2 == t:
                    if ~p(t):
                        ne: ~(Seq(c1, c2) == While(p, inv, d)) = L.com_Seq_While_neq
                        _: any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a) = L.negE_gen
    for p, t, d, t3, inv, t2 in product(tests, a, programs, a, tests, a):
        if Seq(c1, c2) == While(p, inv, d):
            if s == t:
                if s2 == t2:
                    if p(t):
                        if Sem(d, t, t3):
                            if Sem(While(p, inv, d), t3, t2):
                                ne: ~(Seq(c1, c2) == While(p, inv, d)) = L.com_Seq_While_neq
                                _: any(Sem(c1, s, s3) & Sem(c2, s3, s2) for s3 in a) = L.negE_gen
    return L.Sem_cases(h)


@theorem(theory="hoare")
def Sem_Basic_elim(f: Fn[a, a], s: a, s2: a):
    given(h=Sem(Basic(f), s, s2))
    show(s2 == f(s))
    for g, t in product(maps, a):
        if Basic(f) == Basic(g):
            if s == t:
                if s2 == g(t):
                    _: s2 == f(s) = by(auto, L.com_Basic_inject)
    for d1, t, t3, d2, t2 in product(programs, a, a, programs, a):
        if Basic(f) == Seq(d1, d2):
            if s == t:
                if s2 == t2:
                    if Sem(d1, t, t3):
                        if Sem(d2, t3, t2):
                            ne: ~(Basic(f) == Seq(d1, d2)) = L.com_Basic_Seq_neq
                            _: s2 == f(s) = L.negE_gen
    for p, t, d1, t2, d2 in product(tests, a, programs, a, programs):
        if Basic(f) == Cond(p, d1, d2):
            if s == t:
                if s2 == t2:
                    if p(t):
                        if Sem(d1, t, t2):
                            ne: ~(Basic(f) == Cond(p, d1, d2)) = L.com_Basic_Cond_neq
                            _: s2 == f(s) = L.negE_gen
    for p, t, d2, t2, d1 in product(tests, a, programs, a, programs):
        if Basic(f) == Cond(p, d1, d2):
            if s == t:
                if s2 == t2:
                    if ~p(t):
                        if Sem(d2, t, t2):
                            ne: ~(Basic(f) == Cond(p, d1, d2)) = L.com_Basic_Cond_neq
                            _: s2 == f(s) = L.negE_gen
    for p, t, inv, d in product(tests, a, tests, programs):
        if Basic(f) == While(p, inv, d):
            if s == t:
                if s2 == t:
                    if ~p(t):
                        ne: ~(Basic(f) == While(p, inv, d)) = L.com_Basic_While_neq
                        _: s2 == f(s) = L.negE_gen
    for p, t, d, t3, inv, t2 in product(tests, a, programs, a, tests, a):
        if Basic(f) == While(p, inv, d):
            if s == t:
                if s2 == t2:
                    if p(t):
                        if Sem(d, t, t3):
                            if Sem(While(p, inv, d), t3, t2):
                                ne: ~(Basic(f) == While(p, inv, d)) = L.com_Basic_While_neq
                                _: s2 == f(s) = L.negE_gen
    return L.Sem_cases(h)


@theorem(theory="hoare")
def Sem_Cond_elim(b: Pred[a], c1: "'a com", c2: "'a com", s: a, s2: a):
    given(h=Sem(Cond(b, c1, c2), s, s2))
    show((b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)))
    for g, t in product(maps, a):
        if Cond(b, c1, c2) == Basic(g):
            if s == t:
                if s2 == g(t):
                    clash: Basic(g) == Cond(b, c1, c2) = L.eq_sym_eq
                    ne: ~(Basic(g) == Cond(b, c1, c2)) = L.com_Basic_Cond_neq
                    _: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.negE_gen
    for d1, t, t3, d2, t2 in product(programs, a, a, programs, a):
        if Cond(b, c1, c2) == Seq(d1, d2):
            if s == t:
                if s2 == t2:
                    if Sem(d1, t, t3):
                        if Sem(d2, t3, t2):
                            clash: Seq(d1, d2) == Cond(b, c1, c2) = L.eq_sym_eq
                            ne: ~(Seq(d1, d2) == Cond(b, c1, c2)) = L.com_Seq_Cond_neq
                            _: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.negE_gen
    for p, t, d1, t2, d2 in product(tests, a, programs, a, programs):
        if Cond(b, c1, c2) == Cond(p, d1, d2):
            if s == t:
                if s2 == t2:
                    if p(t):
                        if Sem(d1, t, t2):
                            same: (b == p) & ((c1 == d1) & (c2 == d2)) = L.com_Cond_inject
                            bp: b == p = L.conjD1
                            rest: (c1 == d1) & (c2 == d2) = L.conjD2
                            cd: c1 == d1 = L.conjD1
                            go: p(t)
                            run: Sem(d1, t, t2)
                            test: b(s) = by(bp, s == t, go)
                            step: Sem(c1, s, s2) = by(cd, s == t, s2 == t2, run)
                            both: b(s) & Sem(c1, s, s2) = L.conjI
                            _: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.disjI1
    for p, t, d2, t2, d1 in product(tests, a, programs, a, programs):
        if Cond(b, c1, c2) == Cond(p, d1, d2):
            if s == t:
                if s2 == t2:
                    if ~p(t):
                        if Sem(d2, t, t2):
                            same: (b == p) & ((c1 == d1) & (c2 == d2)) = L.com_Cond_inject
                            bp: b == p = L.conjD1
                            rest: (c1 == d1) & (c2 == d2) = L.conjD2
                            cd: c2 == d2 = L.conjD2
                            go: ~p(t)
                            run: Sem(d2, t, t2)
                            test: ~b(s) = by(bp, s == t, go)
                            step: Sem(c2, s, s2) = by(cd, s == t, s2 == t2, run)
                            both: ~b(s) & Sem(c2, s, s2) = L.conjI
                            _: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.disjI2
    for p, t, inv, d in product(tests, a, tests, programs):
        if Cond(b, c1, c2) == While(p, inv, d):
            if s == t:
                if s2 == t:
                    if ~p(t):
                        ne: ~(Cond(b, c1, c2) == While(p, inv, d)) = L.com_Cond_While_neq
                        _: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.negE_gen
    for p, t, d, t3, inv, t2 in product(tests, a, programs, a, tests, a):
        if Cond(b, c1, c2) == While(p, inv, d):
            if s == t:
                if s2 == t2:
                    if p(t):
                        if Sem(d, t, t3):
                            if Sem(While(p, inv, d), t3, t2):
                                ne: ~(Cond(b, c1, c2) == While(p, inv, d)) = L.com_Cond_While_neq
                                _: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.negE_gen
    return L.Sem_cases(h)


@theorem(theory="hoare")
def Sem_Assign_elim(a: "'a", b: "('a => 'b) => 'b", s: "'a => 'b", s2: "'a => 'b"):
    given(h=Sem(Assign(a, b), s, s2))
    show(s2 == fun_upd(s, a, b(s)))
    for g in updates:
        if Assign(a, b) == Basic(g):
            defn: Assign(a, b) == Basic(g)
            run: Sem(Basic(g), s, s2) = by(defn, h)
            basic: s2 == g(s) = L.Sem_Basic_elim
    defn = L.Assign_def(a, b)
    end = basic(defn)
    return


@theorem(theory="hoare")
def skip_rule(P: Pred[a]):
    show(Valid(P, Skip, P))
    for s, s2 in product(a, a):
        if P(s):
            if Sem(Skip, s, s2):
                run: Sem(Basic(id_fun), s, s2) = by(L.id_fun_def, L.Skip_def)
                end: s2 == id_fun(s) = L.Sem_Basic_elim
                same: s2 == s = by(L.id_fun_def, end)
                pre: P(s)
                _: P(s2) = by(same, pre)
    return L.Valid_def


@theorem(theory="hoare")
def if_rule(P: Pred[a], Q: Pred[a], R: Pred[a], b: Pred[a], c1: "'a com", c2: "'a com"):
    given(h1=Valid(P, c1, R), h2=Valid(Q, c2, R))
    show(Valid(lambda s: P(s) if b(s) else Q(s), Cond(b, c1, c2), R))
    v1: all(all(implies(P(s), implies(Sem(c1, s, s2), R(s2))) for s2 in a) for s in a) = L.Valid_def
    v2: all(all(implies(Q(s), implies(Sem(c2, s, s2), R(s2))) for s2 in a) for s in a) = L.Valid_def
    for s, s2 in product(a, a):
        if P(s) if b(s) else Q(s):
            if Sem(Cond(b, c1, c2), s, s2):
                run: (b(s) & Sem(c1, s, s2)) | (~b(s) & Sem(c2, s, s2)) = L.Sem_Cond_elim
                if b(s):
                    val: (P(s) if b(s) else Q(s)) == P(s) = L.if_P
                    pre: P(s) = auto
                    step: Sem(c1, s, s2) = auto
                    _: R(s2) = v1
                else:
                    val: (P(s) if b(s) else Q(s)) == Q(s) = L.if_not_P
                    pre: Q(s) = auto
                    step: Sem(c2, s, s2) = auto
                    _: R(s2) = v2
    return L.Valid_def


@theorem(theory="hoare")
def while_rule(I: Pred[a], Q: Pred[a], b: Pred[a], c: "'a com"):
    given(he=Entail(lambda s: I(s) & ~b(s), Q), hv=Valid(lambda s: I(s) & b(s), c, I))
    show(Valid(I, While(b, I, c), Q))
    exit_: all(implies(I(s) & ~b(s), Q(s)) for s in a) = L.Entail_def
    body: all(all(implies(I(s) & b(s), implies(Sem(c, s, s2), I(s2))) for s2 in a)
              for s in a) = L.Valid_def
    # Induction on the run of the loop: the invariant holds at the end, and the test fails.
    for f, s in product(maps, a):
        if Basic(f) == While(b, I, c):
            _: implies(I(s), I(f(s)) & ~b(f(s))) = by(auto, L.com_Basic_While_neq)
    for d1, s, s3, d2, s2 in product(programs, a, a, programs, a):
        if Sem(d1, s, s3):
            if implies(d1 == While(b, I, c), implies(I(s), I(s3) & ~b(s3))):
                if Sem(d2, s3, s2):
                    if implies(d2 == While(b, I, c), implies(I(s3), I(s2) & ~b(s2))):
                        if Seq(d1, d2) == While(b, I, c):
                            _: implies(I(s), I(s2) & ~b(s2)) = by(auto, L.com_Seq_While_neq)
    for p, s, d1, s2, d2 in product(tests, a, programs, a, programs):
        if p(s):
            if Sem(d1, s, s2):
                if implies(d1 == While(b, I, c), implies(I(s), I(s2) & ~b(s2))):
                    if Cond(p, d1, d2) == While(b, I, c):
                        _: implies(I(s), I(s2) & ~b(s2)) = by(auto, L.com_Cond_While_neq)
    for p, s, d2, s2, d1 in product(tests, a, programs, a, programs):
        if ~p(s):
            if Sem(d2, s, s2):
                if implies(d2 == While(b, I, c), implies(I(s), I(s2) & ~b(s2))):
                    if Cond(p, d1, d2) == While(b, I, c):
                        _: implies(I(s), I(s2) & ~b(s2)) = by(auto, L.com_Cond_While_neq)
    for p, s, inv, d in product(tests, a, tests, programs):
        if ~p(s):
            if While(p, inv, d) == While(b, I, c):
                if I(s):
                    same: (p == b) & ((inv == I) & (d == c)) = L.com_While_inject
                    pb: p == b = L.conjD1
                    done: ~p(s)
                    test: ~b(s) = by(pb, done)
                    _: I(s) & ~b(s) = L.conjI
    for p, s, d, s3, inv, s2 in product(tests, a, programs, a, tests, a):
        if p(s):
            if Sem(d, s, s3):
                if implies(d == While(b, I, c), implies(I(s), I(s3) & ~b(s3))):
                    if Sem(While(p, inv, d), s3, s2):
                        if implies(While(p, inv, d) == While(b, I, c),
                                   implies(I(s3), I(s2) & ~b(s2))):
                            if While(p, inv, d) == While(b, I, c):
                                if I(s):
                                    same: (p == b) & ((inv == I) & (d == c)) = L.com_While_inject
                                    pb: p == b = L.conjD1
                                    rest: (inv == I) & (d == c) = L.conjD2
                                    dc: d == c = L.conjD2
                                    go: p(s)
                                    test: b(s) = by(pb, go)
                                    pre: I(s) & b(s) = L.conjI
                                    one: Sem(d, s, s3)
                                    step: Sem(c, s, s3) = by(dc, one)
                                    kept: I(s3) = body
                                    _: I(s2) & ~b(s2) = auto
    for s, s2 in product(a, a):
        if I(s):
            if Sem(While(b, I, c), s, s2):
                loop: While(b, I, c) == While(b, I, c) = auto
                end: I(s2) & ~b(s2) = L.Sem_rule_induct(
                    P=lambda d, u, v: implies(d == While(b, I, c), implies(I(u), I(v) & ~b(v))))
                _: Q(s2) = exit_
    return L.Valid_def
