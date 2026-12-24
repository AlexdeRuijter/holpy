# Author: Bohua Zhan

import unittest
from holpy.logic import auto
from holpy.logic.tests.logic_test import run_macro


class AutoTest(unittest.TestCase):
    def testSolve(self):
        test_data = [
            ("A --> B --> A & B"),
            ("A & B --> B & A"),
            ("A | B --> B | A"),
            ("A & B & C --> (A & B) & C"),
            ("A | B | C --> (A | B) | C")
        ]

        vars = {'A': 'bool', 'B': 'bool'}
        for expr in test_data:
            run_macro(self, 'logic_base', 'auto', vars=vars, args=expr, res=expr)

    def testSolveReflexiveAfterNorm(self):
        # The normaliser brings both sides to x ^ 2; the equation is then closed by
        # reflexivity (it once failed with "Cannot solve x ^ 2 = x ^ 2").
        from holpy.data import real  # noqa: F401  (registers the real normaliser)
        from holpy.kernel.report import ProofReport
        from holpy.kernel.term import Eq, Nat, Var
        from holpy.kernel.type import RealType
        from holpy.logic import basic
        basic.load_theory('real')
        x = Var('x', RealType)
        goal = Eq(x ** Nat(2), x * x)
        pt = auto.solve(goal)
        self.assertEqual(pt.prop, goal)
        pt.check(rpt=ProofReport())


class AutoRecordTest(unittest.TestCase):
    """What `norm` and `solve` remember must not leak from one theory into another.

    `real_inverse 2` is the example: the rule that rewrites it, `rpow_neg_one`, is a theorem
    of `transcendentals`, so it applies there and does not apply in `real`.
    """

    def setUp(self):
        from holpy.data import real
        from holpy.kernel.term import Real
        self.t = real.inverse(Real(2))

    def tearDown(self):
        auto.clear_cache()

    def norm_changes(self) -> bool:
        return auto.norm(self.t).rhs != self.t

    def testNormFollowsTheTheory(self):
        from holpy.logic import basic
        for first, second in (('real', 'transcendentals'), ('transcendentals', 'real')):
            with self.subTest(first=first, second=second):
                basic.load_theory(first)
                self.assertEqual(self.norm_changes(), first == 'transcendentals')
                basic.load_theory(second)
                self.assertEqual(self.norm_changes(), second == 'transcendentals')

    def testNormFollowsTheTheoryThroughAutoConv(self):
        # The order in which two test files ran once decided this result.
        from holpy.logic import basic
        basic.load_theory('real')
        self.assertEqual(auto.auto_conv().get_proof_term(self.t).rhs, self.t)
        basic.load_theory('transcendentals')
        self.assertNotEqual(auto.auto_conv().get_proof_term(self.t).rhs, self.t)

    def testNormSeesATheoremAddedToTheTheoryInForce(self):
        from holpy.kernel import theory
        from holpy.logic import basic
        basic.load_theory('transcendentals', limit=('thm', 'rpow_neg_one'))
        self.assertFalse(self.norm_changes())
        item = next(i for i in basic.theory_cache['master']['transcendentals']['content']
                    if i.ty == 'thm' and i.name == 'rpow_neg_one')
        theory.thy.unchecked_extend(item.get_extension())
        self.assertTrue(self.norm_changes())

    def testNormIsKeptWhileNothingChanges(self):
        from holpy.logic import basic
        basic.load_theory('transcendentals')
        self.assertIs(auto.norm(self.t), auto.norm(self.t))

    def testRecordsOfATheoryComeBackWithIt(self):
        from holpy.kernel import theory
        from holpy.logic import basic
        basic.load_theory('transcendentals')
        thy, first = theory.thy, auto.norm(self.t)
        basic.load_theory('real')
        self.assertFalse(self.norm_changes())
        theory.thy = thy
        self.assertIs(auto.norm(self.t), first)

    def testNormSeesANewProcedure(self):
        from holpy.data import real
        from holpy.logic import basic
        from holpy.logic.conv import refl
        basic.load_theory('real')
        self.assertFalse(self.norm_changes())
        calls = []

        def procedure(t, pts):
            calls.append(t)
            return refl(t)

        auto.add_global_autos_norm(real.inverse, procedure)
        try:
            auto.norm(self.t)
            self.assertEqual(calls, [self.t])
        finally:
            auto.global_autos_norm[real.inverse].remove(procedure)
            auto.clear_cache()

    def testSolveFollowsTheTheory(self):
        from unittest import mock
        from holpy.data import real
        from holpy.kernel.proofterm import ProofTerm
        from holpy.kernel.term import Real
        from holpy.kernel.thm import Thm
        from holpy.logic import basic
        goal = real.less(Real(0), Real(1))
        calls = []

        def procedure(goal, pts):
            calls.append(goal)
            return ProofTerm.sorry(Thm(goal))

        with mock.patch.dict(auto.global_autos, {real.less: [procedure]}):
            basic.load_theory('real')
            auto.clear_cache()
            auto.solve(goal)
            auto.solve(goal)
            self.assertEqual(len(calls), 1, "a second call in the same theory reads the record")
            basic.load_theory('transcendentals')
            auto.solve(goal)
            self.assertEqual(len(calls), 2, "another theory has its own record")


if __name__ == "__main__":
    unittest.main()
