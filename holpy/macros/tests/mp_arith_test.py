"""Tests for the kernel half of ``mp_arith`` and its two macros.

The fixture extends ``real`` with two datatypes defined as the max-plus
library defines them: ``ereal`` (two constructors) with ``≤``, ``<``, ``+``,
``ereal_max``, ``ereal_neg`` and the constants ``0`` and ``1``, and ``rhat``
(three constructors: bottom, a real, top) with ``≤``.  Nothing about either
type is written into the engine: the table is derived from these items.

Every proof is checked at ``check_level=0`` and the tests assert that no
macro was evaluated as an oracle.
"""

from __future__ import annotations

import unittest

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import basic, context
from holpy.macros import linarith
from holpy.macros.mp_arith import kernel as K
from holpy.macros.mp_arith import macro as M
from holpy.server import items
from holpy.syntax import parser

ITEMS = [
    {"ty": "type.ind", "name": "ereal", "args": [], "constrs": [
        {"name": "ereal_bot", "args": [], "type": "ereal"},
        {"name": "ereal_real", "args": ["r"], "type": "real ⇒ ereal"}]},
    {"ty": "def.ind", "name": "less_eq", "type": "ereal ⇒ ereal ⇒ bool", "rules": [
        {"prop": "(ereal_bot ≤ y) = true"},
        {"prop": "(ereal_real x ≤ ereal_bot) = false"},
        {"prop": "(ereal_real x ≤ ereal_real y) = (x ≤ y)"}]},
    {"ty": "def.ind", "name": "less", "type": "ereal ⇒ ereal ⇒ bool", "rules": [
        {"prop": "(x < ereal_bot) = false"},
        {"prop": "(ereal_bot < ereal_real y) = true"},
        {"prop": "(ereal_real x < ereal_real y) = (x < y)"}]},
    {"ty": "def.ind", "name": "plus", "type": "ereal ⇒ ereal ⇒ ereal", "rules": [
        {"prop": "(ereal_bot + ereal_bot) = ereal_bot"},
        {"prop": "(ereal_bot + ereal_real y) = ereal_bot"},
        {"prop": "(ereal_real x + ereal_bot) = ereal_bot"},
        {"prop": "(ereal_real x + ereal_real y) = ereal_real (x + y)"}]},
    {"ty": "def.ind", "name": "ereal_max", "type": "ereal ⇒ ereal ⇒ ereal", "rules": [
        {"prop": "(ereal_max ereal_bot ereal_bot) = ereal_bot"},
        {"prop": "(ereal_max ereal_bot (ereal_real y)) = ereal_real y"},
        {"prop": "(ereal_max (ereal_real x) ereal_bot) = ereal_real x"},
        {"prop": "(ereal_max (ereal_real x) (ereal_real y)) = ereal_real (max x y)"}]},
    {"ty": "def.ind", "name": "ereal_neg", "type": "ereal ⇒ ereal", "rules": [
        {"prop": "ereal_neg ereal_bot = ereal_bot"},
        {"prop": "ereal_neg (ereal_real x) = ereal_real (-x)"}]},
    {"ty": "def", "name": "zero", "type": "ereal", "prop": "zero = ereal_bot"},
    {"ty": "def", "name": "one", "type": "ereal", "prop": "one = ereal_real 0"},
    {"ty": "def.ind", "name": "pick", "type": "nat ⇒ ereal ⇒ ereal", "rules": [
        {"prop": "pick k ereal_bot = ereal_bot"},
        {"prop": "pick k (ereal_real x) = (if k = 0 then ereal_bot else ereal_real x)"}]},
    {"ty": "def.ind", "name": "epow", "type": "ereal ⇒ nat ⇒ ereal", "rules": [
        {"prop": "epow a 0 = one"},
        {"prop": "epow a (Suc k) = a + epow a k"}]},
    {"ty": "def.ind", "name": "ediv", "type": "nat ⇒ ereal ⇒ ereal", "rules": [
        {"prop": "ediv k ereal_bot = ereal_bot"},
        {"prop": "ediv k (ereal_real r) = (if k = 0 then ereal_bot else ereal_real (r / of_nat k))"}]},
    {"ty": "type.ind", "name": "rhat", "args": [], "constrs": [
        {"name": "rhat_bot", "args": [], "type": "rhat"},
        {"name": "rhat_real", "args": ["r"], "type": "real ⇒ rhat"},
        {"name": "rhat_top", "args": [], "type": "rhat"}]},
    {"ty": "def.ind", "name": "less_eq", "type": "rhat ⇒ rhat ⇒ bool", "rules": [
        {"prop": "(rhat_bot ≤ y) = true"},
        {"prop": "(rhat_real x ≤ rhat_bot) = false"},
        {"prop": "(rhat_real x ≤ rhat_real y) = (x ≤ y)"},
        {"prop": "(rhat_real x ≤ rhat_top) = true"},
        {"prop": "(rhat_top ≤ rhat_bot) = false"},
        {"prop": "(rhat_top ≤ rhat_real y) = false"},
        {"prop": "(rhat_top ≤ rhat_top) = true"}]},
]

VARS = {"u": "ereal", "v": "ereal", "w": "ereal", "p": "rhat", "q": "rhat", "s": "rhat",
        "x": "real", "y": "real", "z": "real", "k": "nat",
        "A": "nat ⇒ nat ⇒ ereal", "b": "nat ⇒ ereal", "c": "nat ⇒ ereal", "i": "nat", "j": "nat"}

_thy = None


def setUpModule():
    global _thy
    basic.load_theory("real")
    for data in ITEMS:
        item = items.parse_item(data)
        assert item.error is None, (data["name"], item.error)
        theory.thy.unchecked_extend(item.get_extension())
    _thy = theory.thy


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


PROVABLE = [
    ([], "ereal_max u v = ereal_max v u"),
    ([], "ereal_max (ereal_max u v) w = ereal_max u (ereal_max v w)"),
    ([], "u + ereal_max v w = ereal_max (u + v) (u + w)"),
    ([], "(1::ereal) + u = u"),
    ([], "(0::ereal) + u = 0"),
    ([], "u ≤ v ∨ v ≤ u"),
    ([], "u ≤ v ∧ v ≤ u ⟶ u = v"),
    ([], "u ≤ v ⟷ ereal_max u v = v"),
    ([], "∀u::ereal. ∀v. ∀w. u ≤ v ∧ v ≤ w ⟶ u ≤ w"),
    ([], "u < v ⟷ u ≤ v ∧ ¬(u = v)"),
    ([], "¬(u < u)"),
    (["¬(w = ereal_bot)"], "u + w = v + w ⟶ u = v"),
    (["¬(u = ereal_bot)", "¬(v = ereal_bot)", "¬(w = ereal_bot)", "u ≤ v", "¬(u = v)"],
     "¬(u + w = v + w)"),
    (["¬(A i j = ereal_bot)", "¬(b i = ereal_bot)", "A i j + c j ≤ b i"],
     "c j ≤ ereal_neg (A i j + ereal_neg (b i))"),
    (["¬(k = 0)"], "pick k u = u"),
    # nat numerals: compared at the leaves and in IF conditions
    ([], "pick 2 u = u"),
    ([], "pick 0 u = ereal_bot"),
    ([], "(2::nat) ≤ 3 ∧ ¬((3::nat) < 2) ∧ ¬((1::nat) = 0) ⟶ u ≤ u"),
    ([], "ediv 1 u = u"),
    ([], "ediv 2 (u + u) = u"),
    ([], "ediv 0 u = 0"),
    # numeral exponents: 3 is read as Suc 2 where the rows match on Suc
    ([], "epow u 0 = 1"),
    ([], "epow u 1 = u"),
    ([], "epow u 3 = u + u + u"),
    ([], "epow (ereal_real x) 3 = ereal_real (3 * x)"),
    ([], "ediv 3 (epow u 3) = u"),
    ([], "epow u 2 ≤ epow v 2 ⟷ u ≤ v"),
    ([], "p ≤ q ∨ q ≤ p"),
    ([], "p ≤ q ∧ q ≤ s ⟶ p ≤ s"),
    ([], "max x y = max y x"),
    (["x ≤ y"], "min x (max y z) = x"),
]


class EngineTest(unittest.TestCase):
    def testProvable(self):
        for fs, goal in PROVABLE:
            with self.subTest(goal=goal):
                pts, g = facts(*fs), term(goal)
                pt, plan = M.prove(g, pts)
                th = full_check(self, pt)
                self.assertEqual(th.prop, g)
                self.assertEqual(set(th.hyps), {p.prop for p in pts})
                # the plan replays to the same theorem, with no search
                pt2, _ = M.prove(g, pts, plan=plan)
                self.assertEqual(full_check(self, pt2), th)

    def testReplayDoesNotSearch(self):
        g = term("ereal_max (ereal_max u v) w = ereal_max u (ereal_max v w)")
        _, plan = M.prove(g, [])
        saved = linarith.find_certificate, linarith.can_refute, M.search

        def boom(*a, **k):
            raise AssertionError("search during replay")

        linarith.find_certificate = linarith.can_refute = M.search = boom
        try:
            M.prove(g, [], plan=plan)
        finally:
            linarith.find_certificate, linarith.can_refute, M.search = saved

    def testThreeConstructors(self):
        _, plan = M.prove(term("p ≤ q ∨ q ≤ p"), [])
        # two atoms of three constructors each: one split, then one more per open branch
        self.assertGreaterEqual(plan.count("S"), 3)

    def testPruning(self):
        g = term("u + ereal_neg u = 1")
        with self.assertRaises(M.MpArithFailure) as cm:
            M.prove(g, [])
        self.assertEqual(cm.exception.kind, "counterexample")
        pt, plan = M.prove(g, facts("¬(u = ereal_bot)"))
        full_check(self, pt)
        self.assertEqual(plan.count("F"), 2)  # the ε branch closes with no arithmetic


class PlanTest(unittest.TestCase):
    def setUp(self):
        self.pts = facts("¬(w = ereal_bot)")
        self.goal = term("u + w = v + w ⟶ u = v")
        self.pt, self.plan = M.prove(self.goal, self.pts)

    def testMarkedAutoGenerated(self):
        self.assertTrue(self.plan.startswith("auto-generated mp1:"))

    def testStep(self):
        step = M.mp_arith_step(self.goal, self.pts)
        self.assertEqual(step.rule, "mp_arith_plan")
        self.assertEqual(step.args[0], self.plan)
        th = full_check(self, step)
        self.assertEqual(th.prop, self.goal)

    def bad(self, plan, exc):
        step = ProofTerm("mp_arith_plan", (plan, self.goal), self.pts, th=self.pt.th)
        with self.assertRaises(exc):
            theory.check_proof(step.export(), ProofReport())

    def testWrongMultiplierFailsInKernel(self):
        toks = self.plan.split()
        i = max(k for k, t in enumerate(toks) if t.startswith("F"))
        for wrong in ("F5.7.1", "F0.0.0", "F1"):
            with self.subTest(wrong=wrong):
                self.bad(" ".join(toks[:i] + [wrong] + toks[i + 1:]), linarith.LinarithException)

    def testTruncatedPlan(self):
        self.bad(" ".join(self.plan.split()[:-1]), K.PlanMismatch)

    def testExtraStep(self):
        self.bad(self.plan + " X", K.PlanMismatch)

    def testWrongForcedStep(self):
        self.bad(self.plan.replace(" S ", " D ", 1), K.PlanMismatch)

    def testPlanForOtherGoal(self):
        other = term("u + w ≤ v + w ⟶ u ≤ v")
        step = ProofTerm("mp_arith_plan", (self.plan, other), self.pts, th=self.pt.th)
        with self.assertRaises((K.PlanMismatch, linarith.LinarithException)):
            theory.check_proof(step.export(), ProofReport())

    def testNotAPlan(self):
        self.bad("S X F1", K.PlanMismatch)


class FailureTest(unittest.TestCase):
    def fail(self, fs, goal, kind, **kw):
        with self.assertRaises(M.MpArithFailure) as cm:
            M.prove(term(goal), facts(*fs), **kw)
        self.assertEqual(cm.exception.kind, kind, str(cm.exception))
        return cm.exception

    def testCounterexample(self):
        e = self.fail([], "u + w = v + w ⟶ u = v", "counterexample")
        self.assertEqual(e.counterexample["assignment"]["w"], "ε")
        e = self.fail([], "u + v ≤ u", "counterexample")
        self.assertIn("ereal_real", e.counterexample["assignment"]["v"])

    def testPossibleCounterexample(self):
        # true by congruence, which the procedure does not have
        self.fail(["i = j"], "b i ≤ b j", "possible_counterexample")

    def testBudget(self):
        goal = "ereal_max (ereal_max u v) w = ereal_max u (ereal_max v w)"
        e = self.fail([], goal, "budget", budget=2)
        needed = e.leaves_needed
        self.assertGreater(needed, 2)
        self.assertIn(str(needed), str(e))
        M.prove(term(goal), [], budget=needed)  # exactly enough
        with M.budget(needed - 1):
            self.fail([], goal, "budget")
        self.assertEqual(M.settings.budget, 64)

    def testBudgetCountsEveryLeaf(self):
        # no arithmetic here: both branches close on the table rows alone
        goal = "ereal_bot ≤ u"
        _, plan = M.prove(term(goal), [])
        tokens = plan.split(":", 1)[1].split()
        self.assertFalse(any(t.startswith("F") for t in tokens))
        leaves = sum(t == "X" for t in tokens)
        self.assertGreater(leaves, 0)
        e = self.fail([], goal, "budget", budget=leaves - 1)
        self.assertEqual(e.leaves_needed, leaves)
        # the leaves of a plan are its X and F tokens
        goal = "ereal_max u v = ereal_max v u"
        _, plan = M.prove(term(goal), [])
        tokens = plan.split(":", 1)[1].split()
        leaves = sum(t == "X" or t.startswith("F") for t in tokens)
        self.assertEqual(self.fail([], goal, "budget", budget=1).leaves_needed, leaves)

    def testOutOfFragment(self):
        self.fail([], "∃t::ereal. t = u", "out_of_fragment")

    def testSymbolicExponentStaysOut(self):
        # needs induction on k: not a case split, so not this procedure
        e = self.fail([], "epow 1 k = 1", "out_of_fragment")
        self.assertIn("no table row applies to epow", str(e))
        e = self.fail([], "epow u 2 = u", "counterexample")
        self.assertIn("u = ereal_real", str(e))

    def testEval(self):
        macro = theory.get_macro("mp_arith")
        self.assertEqual(macro.level, 1)
        self.assertEqual(theory.get_macro("mp_arith_plan").level, 1)
        g = term("u ≤ v ∨ v ≤ u")
        self.assertEqual(macro.eval(g, []).prop, g)
        with self.assertRaises(M.MpArithFailure):
            macro.eval(term("u ≤ v"), [])


class LinarithCertTest(unittest.TestCase):
    def setUp(self):
        self.pts = facts("x ≤ y", "y < z")
        self.goal = term("x < z")

    def testLevel(self):
        self.assertEqual(theory.get_macro("real_linarith_cert").level, 1)

    def testReplay(self):
        pt = ProofTerm("real_linarith_cert", ("1 1 1", self.goal), self.pts)
        th = full_check(self, pt)
        self.assertEqual(th.prop, self.goal)

    def testWrongMultipliers(self):
        for ks in ("1 0 1", "2 1 1", "1 1", "0 0 0", "1 -1 1", "a b c"):
            with self.subTest(ks=ks):
                with self.assertRaises(linarith.LinarithException):
                    ProofTerm("real_linarith_cert", (ks, self.goal), self.pts)

    def testNotAContradiction(self):
        # multipliers that cancel the variables but leave a true constant fact
        pts = facts("x ≤ y + 1", "y ≤ x + 1")
        with self.assertRaises(linarith.LinarithException):
            linarith.prove_false(pts, [1, 1])


if __name__ == "__main__":
    unittest.main()
