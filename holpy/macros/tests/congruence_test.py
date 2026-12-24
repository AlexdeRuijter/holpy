"""``congruence``: closure, use of a last fact, beta conversion, and what it refuses."""

import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import context
from holpy.syntax import parser

VARS = {"a": "nat", "b": "nat", "c": "nat", "f": "nat => nat", "P": "nat => bool"}


class CongruenceTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("nat", vars=VARS)

    def prove(self, goal: str, *facts: str) -> ProofTerm:
        pts = [ProofTerm.assume(parser.parse_term(h)) for h in facts]
        pt = ProofTerm("congruence", parser.parse_term(goal), pts)
        rpt = ProofReport()
        pt.check(rpt=rpt)
        self.assertEqual(pt.prop, parser.parse_term(goal))
        self.assertEqual(rpt.macros_eval, set())  # expanded, not evaluated
        return pt

    def test_equations(self) -> None:
        self.prove("f a = f a")
        self.prove("f (f c) = f (f a)", "a = b", "c = b")
        self.prove("f a + b = b + b", "f a = c", "b = c")

    def test_equal_functions_and_nested_use(self) -> None:
        self.prove("f (f (f a)) = a", "f a = a")
        # f^5 a = a and f^3 a = a give f a = a: needs merges found by congruence alone
        self.prove("f a = a", "f (f (f (f (f a)))) = a", "f (f (f a)) = a")

    def test_last_fact_is_carried_to_the_goal(self) -> None:
        self.prove("P (f b)", "a = b", "P (f a)")
        self.prove("f b = c", "a = b", "f a = c")
        self.prove("P a", "P a")

    def test_beta(self) -> None:
        self.prove("(%x. f x + b) a = f a + b")
        self.prove("P (f a)", "P ((%x. f x) a)")

    def test_refuses_what_does_not_follow(self) -> None:
        for goal, facts in (("f a = f b", ()), ("a = b", ("f a = f b",)),
                            ("P b", ("P a",)), ("P b", ("P a", "a = b")), ("P a", ())):
            with self.assertRaises(Exception, msg=goal) as cm:
                self.prove(goal, *facts)
            self.assertIn("congruence", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
