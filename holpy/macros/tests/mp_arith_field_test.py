"""Tests for division by a positive term and for lemma rows in ``mp_arith``.

The fixture is the one of ``mp_arith_test`` plus two closed forms of the
recursive ``epow``, stated as the max-plus library states them and marked with
the attribute ``mp_arith_row``.  Here they are axioms of the fixture; a library
that marks a theorem as a row is expected to have proved it.

Every proof is checked at ``check_level=0`` and the tests assert that no macro
was evaluated as an oracle.
"""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import context
from holpy.macros.mp_arith import field as F
from holpy.macros.mp_arith import macro as M
from holpy.macros.mp_arith import shadow
from holpy.macros.tests import mp_arith_test as base
from holpy.server import items
from holpy.syntax import parser

ROWS = [
    {"ty": "thm.ax", "name": "epow_real", "vars": {"r": "real", "k": "nat"},
     "prop": "epow (ereal_real r) k = ereal_real (of_nat k * r)", "attributes": ["mp_arith_row"]},
    {"ty": "thm.ax", "name": "epow_bot_if", "vars": {"k": "nat"},
     "prop": "epow ereal_bot k = (if k = 0 then 1 else ereal_bot)", "attributes": ["mp_arith_row"]},
    # marked, but not usable as a row: it has a premise
    {"ty": "thm.ax", "name": "epow_bot", "vars": {"k": "nat"},
     "prop": "0 < k ⟶ epow ereal_bot k = ereal_bot", "attributes": ["mp_arith_row"]},
]

VARS = dict(base.VARS, d="real", r="real", s="real", t="real", m="nat")


def setUpModule():
    base.setUpModule()
    for data in ROWS:
        item = items.parse_item(dict(data))
        assert item.error is None, (data["name"], item.error)
        theory.thy.unchecked_extend(item.get_extension())


def term(s):
    with context.fresh_context(vars=VARS):
        return parser.parse_term(s)


def facts(*ss):
    return [ProofTerm.assume(term(s)) for s in ss]


def full_check(test, pt):
    rpt = ProofReport()
    th = theory.check_proof(pt.export(), rpt)
    test.assertEqual(rpt.macros_eval, set())
    test.assertEqual(rpt.gaps, [])
    return th


# the real leaves of the five max-plus goals, and two shapes next to them
LEAVES = [
    (["0 < d"], "d * s / d = s"),
    (["0 < d"], "(r + d * t) / d = r / d + t"),
    (["0 < d"], "0 / d = (0::real)"),
    (["0 < d"], "of_nat k * r / d = of_nat k * (r / d)"),
    (["0 < d", "r ≤ s"], "r / d ≤ s / d"),
    (["0 < d", "r / d ≤ 0"], "r ≤ 0"),
    (["0 < d"], "0 ≤ 1 / d"),
    (["0 < d", "r < s"], "r / d < s / d"),
    (["(0::real) < of_nat k"], "of_nat k * s / of_nat k = s"),
]

NOT_PROVED = [
    ([], "d * s / d = s"),                      # d may be 0 or negative
    (["0 ≤ d"], "d * s / d = s"),               # d may be 0
    (["0 < d", "r ≤ s"], "r / d < s / d"),      # strict from non-strict
    (["0 < d"], "r / d ≤ r"),                   # false for d < 1, r > 0
]


class FieldTest(unittest.TestCase):
    def testLeaves(self):
        for hyps, goal in LEAVES:
            with self.subTest(goal=goal):
                g = term(goal)
                pt = F.prove(g, facts(*hyps))
                self.assertEqual(pt.prop, g)
                self.assertEqual(set(pt.hyps), {term(h) for h in hyps})
                self.assertEqual(full_check(self, pt).prop, g)

    def testNotProved(self):
        for hyps, goal in NOT_PROVED:
            with self.subTest(goal=goal):
                with self.assertRaises(F.NoFieldProof):
                    F.prove(term(goal), facts(*hyps))

    def testNumeralDenominatorIsNotAQuotient(self):
        self.assertEqual(F.quotients([term("x / 2 ≤ y")]), [])
        self.assertEqual(len(F.quotients([term("x / d ≤ y / d")])), 2)


PROVABLE = [
    # division by a positive index, the index fact used at the real leaf
    (["0 < k"], "u ≤ v ⟶ ediv k u ≤ ediv k v"),
    (["0 < k"], "ediv k u ≤ 1 ⟶ u ≤ 1"),
    (["¬(k = 0)"], "u ≤ v ⟶ ediv k u ≤ ediv k v"),
    # lemma rows: a power with a symbolic exponent
    ([], "epow (ereal_real x) k = ereal_real (of_nat k * x)"),
    (["0 < k"], "epow 0 k = (0::ereal)"),
    ([], "epow 1 k = (1::ereal)"),
    (["0 < k", "¬(u = ereal_bot)"], "ediv k (epow u k) = u"),
    (["0 < k"], "ediv k (u + epow (ereal_real x) k) = ediv k u + ereal_real x"),
    (["0 < m"], "ediv m (epow u k) = epow (ediv m u) k"),
]


class StepTest(unittest.TestCase):
    def testProvable(self):
        for hyps, goal in PROVABLE:
            with self.subTest(goal=goal):
                g = term(goal)
                pt = M.mp_arith_step(g, facts(*hyps))
                self.assertEqual(pt.rule, "mp_arith_plan")
                self.assertEqual(pt.prop, g)
                self.assertEqual(full_check(self, pt).prop, g)

    def testPlanRecordsTheDivisionStep(self):
        pt = M.mp_arith_step(term("u ≤ v ⟶ ediv k u ≤ ediv k v"), facts("0 < k"))
        plan = pt.args[0]
        self.assertIn(" Q", plan)
        self.assertEqual(full_check(self, pt).prop, pt.prop)

    def testWrongDivisionStepFailsInKernel(self):
        g = term("u ≤ v ∨ v ≤ u")
        pt = M.mp_arith_step(g, [])
        plan = pt.args[0]
        self.assertIn("F", plan)
        bad = " ".join("Q" if tok.startswith("F") else tok for tok in plan.split(" "))
        with self.assertRaises(Exception):
            full_check(self, ProofTerm("mp_arith_plan", (bad, g), []))

    def testFailures(self):
        # without the sign of k the leaf is not a theorem: k = 0 gives ediv 0 u = bot
        with self.assertRaises(M.MpArithFailure):
            M.mp_arith_step(term("ediv k (epow u k) = u"), facts("¬(u = ereal_bot)"))
        # false: ε^0 = 1
        with self.assertRaises(M.MpArithFailure):
            M.mp_arith_step(term("epow 0 k = (0::ereal)"), [])


class RowTest(unittest.TestCase):
    def testMarkedTheoremsBecomeRows(self):
        tab = shadow.Table.from_theory(theory.thy)
        names = {r.thm for rows in tab.rows.values() for r in rows}
        self.assertIn("epow_real", names)
        self.assertIn("epow_bot_if", names)
        self.assertNotIn("epow_bot", names)
        self.assertIn("epow_bot", [nm for nm, _ in tab.skipped])

    def testDefiningRowsComeFirst(self):
        tab = shadow.Table.from_theory(theory.thy)
        rows = [r.thm for (name, _), rs in tab.rows.items() if name == "epow" for r in rs]
        self.assertEqual(rows[:2], ["epow_def_1", "epow_def_2"])
        # a numeral exponent is still unfolded by the definition
        g = term("epow u 2 = u + u")
        self.assertEqual(full_check(self, M.mp_arith_step(g, [])).prop, g)


if __name__ == "__main__":
    unittest.main()
