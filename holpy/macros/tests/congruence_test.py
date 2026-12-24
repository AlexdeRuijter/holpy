"""``congruence``: closure, use of a last fact, beta conversion, and what it refuses."""

import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Var
from holpy.kernel.type import NatType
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

    def test_under_binders(self) -> None:
        self.prove("(%x. f x + b) = (%y. f y + a)", "a = b")
        # nested binders of different types
        self.prove("(%x. %p. p x & (%z. P z) x) = (%x::nat. %p::nat => bool. p x & P x)")

    def test_equation_about_a_free_variable_under_a_binder(self) -> None:
        comm = ProofTerm.theorem("add_comm").substitution(x=Var("c", NatType), y=Var("a", NatType))
        self.assertEqual(comm.prop, parser.parse_term("c + a = a + c"))
        for goal, facts in (("(%y. f (y + a)) = (%y. f (a + y))", ()),
                            ("!y. P (a + y)", ("!y. P (y + a)",))):
            pts = [comm] + [ProofTerm.assume(parser.parse_term(h)) for h in facts]
            pt = ProofTerm("congruence", parser.parse_term(goal), pts)
            pt.check(rpt=ProofReport())
            self.assertEqual(pt.prop, parser.parse_term(goal))

    def test_binder_needs_an_equation_for_every_value(self) -> None:
        for goal, facts in (("(%x. f x) = (%x. x)", ("f a = a", "a = b")),
                            ("(%x. x + a) = (%x. x + b)", ())):
            pts = [ProofTerm.assume(parser.parse_term(h)) for h in facts]
            with self.assertRaises(Exception, msg=goal) as cm:
                ProofTerm("congruence", parser.parse_term(goal), pts).check(rpt=ProofReport())
            self.assertIn("congruence", str(cm.exception))

    def test_refuses_what_does_not_follow(self) -> None:
        for goal, facts in (("f a = f b", ()), ("a = b", ("f a = f b",)),
                            ("P b", ("P a",)), ("P b", ("P a", "a = b")), ("P a", ())):
            with self.assertRaises(Exception, msg=goal) as cm:
                self.prove(goal, *facts)
            self.assertIn("congruence", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
