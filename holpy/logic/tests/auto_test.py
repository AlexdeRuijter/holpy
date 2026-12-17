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


if __name__ == "__main__":
    unittest.main()
