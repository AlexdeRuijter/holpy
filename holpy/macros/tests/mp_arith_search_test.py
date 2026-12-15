"""Tests for the search half of ``mp_arith`` (phase 1: shadow only, no proof terms).

The table here is written by hand in the shape ``Table.from_theory`` derives
from a theory with ``ereal`` (two constructors) and its ``def.ind`` rules,
so the tests do not need the max-plus theories.
"""

from __future__ import annotations

import unittest
from fractions import Fraction

from holpy.macros.mp_arith.search import Goal, check_farkas, decide, fourier_motzkin
from holpy.macros.mp_arith.shadow import (FALSE, TRUE, Normaliser, Row, Table, app, mk_disj, mk_eq,
                                          mk_implies, mk_not)

E, R = "ereal", "real"
EBOT = ("c", "ereal_bot", E)
PLUS_E = "ereal => ereal => ereal"
LE_E = "ereal => ereal => bool"
RR = "real => real => real"


def P(n, ty=R):
    return ("p", n, ty)


def real(x):
    return app("ereal_real", "real => ereal", (x,), E)


def plus(x, y):
    return app("plus", PLUS_E, (x, y), E)


def emax(x, y):
    return app("ereal_max", PLUS_E, (x, y), E)


def neg(x):
    return app("ereal_neg", "ereal => ereal", (x,), E)


def le(x, y):
    return app("less_eq", LE_E, (x, y), "bool")


def rplus(x, y):
    return app("plus", RR, (x, y), R)


def rmax(x, y):
    return app("max", RR, (x, y), R)


def ev(n):
    return ("v", n, E)


def make_table() -> Table:
    t = Table()
    t.datatypes[E] = [("ereal_bot", E, []), ("ereal_real", "real => ereal", [R])]
    x, y = P("x"), P("y")
    eb, ex, ey = EBOT, real(x), real(y)

    def rows(name, fty, cases):
        t.rows[(name, fty)] = [Row(f"{name}_def_{i + 1}", name, fty, pats, rhs) for i, (pats, rhs) in enumerate(cases)]

    rows("plus", PLUS_E, [((eb, eb), eb), ((eb, ey), eb), ((ex, eb), eb), ((ex, ey), real(rplus(x, y)))])
    rows("ereal_max", PLUS_E, [((eb, eb), eb), ((eb, ey), ey), ((ex, eb), ex), ((ex, ey), real(rmax(x, y)))])
    rows("less_eq", LE_E, [((eb, P("y", E)), TRUE), ((ex, eb), FALSE),
                           ((ex, ey), app("less_eq", "real => real => bool", (x, y), "bool"))])
    rows("ereal_neg", "ereal => ereal", [((eb,), eb), ((ex,), real(app("uminus", "real => real", (x,), R)))])
    t.rows[("one", E)] = [Row("ereal_one_def", "one", E, (), real(("n", Fraction(0), R)))]
    return t


TAB = make_table()
U, V, W = ev("u"), ev("v"), ev("w")
ONE = ("c", "one", E)


class FourierMotzkinTest(unittest.TestCase):
    def testRefuteWithFarkas(self):
        # x - y <= 0, y - z < 0, z - x <= 0  is infeasible
        lits = [("le", {"x": 1, "y": -1}, Fraction(0)), ("lt", {"y": 1, "z": -1}, Fraction(0)),
                ("le", {"z": 1, "x": -1}, Fraction(0))]
        lits = [(o, {k: Fraction(v) for k, v in c.items()}, d) for o, c, d in lits]
        out = fourier_motzkin(lits)
        self.assertTrue(out.refuted)
        self.assertTrue(check_farkas(lits, out.farkas))

    def testModel(self):
        lits = [("le", {"x": Fraction(1)}, Fraction(-3)), ("lt", {"x": Fraction(-1)}, Fraction(1))]
        out = fourier_motzkin(lits)  # x <= 3, -x < -1  i.e. 1 < x <= 3
        self.assertFalse(out.refuted)
        x = out.model["x"]
        self.assertTrue(1 < x <= 3)

    def testEquality(self):
        lits = [("eq", {"x": Fraction(1)}, Fraction(-1)), ("lt", {"x": Fraction(1)}, Fraction(-1))]
        out = fourier_motzkin(lits)  # x = 1, x < 1
        self.assertTrue(out.refuted)
        self.assertTrue(check_farkas(lits, out.farkas))

    def testNatVariable(self):
        lits = [("lt", {"k": Fraction(1)}, Fraction(0))]  # k < 0 with k a nat
        self.assertTrue(fourier_motzkin(lits, nat_vars={"k"}).refuted)
        self.assertFalse(fourier_motzkin(lits).refuted)


class NormaliserTest(unittest.TestCase):
    def testRows(self):
        n = Normaliser(TAB)
        r = ("v", "r", R)
        self.assertEqual(n(plus(EBOT, real(r))), EBOT)
        self.assertEqual(n(le(EBOT, U)), TRUE)
        self.assertEqual(n(plus(ONE, real(r))), real(rplus(("n", Fraction(0), R), r)))
        self.assertEqual(n(mk_eq(real(r), EBOT)), FALSE)
        self.assertEqual(n(mk_eq(real(r), real(r))), TRUE)

    def testMaxCanonical(self):
        n = Normaliser(TAB)
        a, b = ("v", "a", R), ("v", "b", R)
        self.assertEqual(n(rmax(b, a)), n(rmax(a, b)))
        self.assertEqual(n(rmax(a, a)), a)


class DecideTest(unittest.TestCase):
    def check(self, facts, concl, status="proved", **kw):
        res = decide(Goal("t", list(facts), concl), TAB, **kw)
        self.assertEqual(res.status, status, (res.reason, res.counterexample))
        return res

    def testMaxComm(self):
        self.check([], mk_eq(emax(U, V), emax(V, U)))

    def testMaxAssoc(self):
        r = self.check([], mk_eq(emax(emax(U, V), W), emax(U, emax(V, W))))
        self.assertEqual(r.stats.atoms, 3)
        self.assertEqual(r.stats.branches, 8)
        for leaf in r.plan:
            self.assertTrue(leaf["farkas"])

    def testDistrib(self):
        self.check([], mk_eq(plus(U, emax(V, W)), emax(plus(U, V), plus(U, W))))

    def testLeTotal(self):
        self.check([], mk_disj(le(U, V), le(V, U)))

    def testUnitIsOne(self):
        self.check([], mk_eq(plus(ONE, U), U))

    def testPruning(self):
        # u ≠ ε ⟶ u + neg u = 1
        r = self.check([mk_not(mk_eq(U, EBOT))], mk_eq(plus(U, neg(U)), ONE))
        self.assertEqual(r.stats.pruned, 1)
        self.assertEqual(r.stats.branches, 1)

    def testCancelNeedsFact(self):
        # u + w = v + w ⟶ u = v  fails for w = ε
        concl = mk_implies(mk_eq(plus(U, W), plus(V, W)), mk_eq(U, V))
        r = self.check([], concl, status="counterexample")
        self.assertEqual(r.counterexample["branch"]["w"], "ε")
        self.check([mk_not(mk_eq(W, EBOT))], concl)

    def testStrictNeq(self):
        # u, v, w ≠ ε, u ≤ v, u ≠ v ⟶ u + w ≠ v + w
        facts = [mk_not(mk_eq(x, EBOT)) for x in (U, V, W)] + [le(U, V), mk_not(mk_eq(U, V))]
        self.check(facts, mk_not(mk_eq(plus(U, W), plus(V, W))))

    def testFalseInequality(self):
        r = self.check([], le(plus(U, V), U), status="counterexample")
        self.assertIn("values", r.counterexample)

    def testOpaqueAtomGivesPossible(self):
        a = ("v", "A i j", E)  # a compound atom: no congruence
        self.check([], le(a, plus(a, V)), status="possible_counterexample")

    def testBudget(self):
        concl = mk_eq(emax(emax(U, V), W), emax(U, emax(V, W)))
        self.check([], concl, status="budget", budget=1)

    def testStuckRow(self):
        k = ("v", "k", "nat")
        pw = app("ereal_pow", "ereal => nat => ereal", (U, k), E)
        tab = make_table()
        tab.rows[("ereal_pow", "ereal => nat => ereal")] = [
            Row("ereal_pow_def_1", "ereal_pow", "ereal => nat => ereal", (P("a", E), ("n", Fraction(0), "nat")), ONE)]
        res = decide(Goal("t", [], mk_eq(pw, U)), tab)
        self.assertEqual(res.status, "out_of_fragment")


if __name__ == "__main__":
    unittest.main()
