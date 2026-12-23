"""The size optimiser: same statement, kernel-checked, never larger; switchable."""

import importlib
import unittest
from unittest import mock

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import basic
from holpy.pyproof import compile_module, compile_source, optimise
from holpy.pyproof.optimise import optimise as run_optimise

SRC = '''
def f(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            assert m + 1 + 0 == m + 1, by(auto)
'''


def kernel_steps(ct) -> int:
    rpt = ProofReport()
    ct.pt.check(rpt=rpt)
    return rpt.steps


class PeepholeTest(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("nat")
        from holpy.logic import context
        context.set_context("nat")

    def test_reflexive_congruence_collapses(self) -> None:
        from holpy.syntax import parser
        f = parser.parse_term("(%x::nat. x + 0)")
        a = parser.parse_term("(n::nat)")
        pt = ProofTerm.reflexive(f).combination(ProofTerm.reflexive(a))
        out = run_optimise(pt)
        self.assertEqual(out.th, pt.th)
        self.assertEqual(out.rule, "reflexive")

    def test_reflexive_in_transitive_and_double_symmetric(self) -> None:
        from holpy.syntax import parser
        t = parser.parse_term("(n::nat) + 0")
        refl = ProofTerm.reflexive(t)
        pt = refl.symmetric().symmetric().transitive(refl)
        out = run_optimise(pt)
        self.assertEqual(out.th, pt.th)
        self.assertEqual(out.rule, "reflexive")


class SwitchTest(unittest.TestCase):
    def test_both_ways_prove_the_same_statement(self) -> None:
        with optimise.disabled():
            raw = compile_source(SRC, filename="t.py", theory_name="nat")
        opt = compile_source(SRC, filename="t.py", theory_name="nat")
        self.assertEqual(raw.prop, opt.prop)
        self.assertEqual(opt.check().hyps, ())
        self.assertLessEqual(kernel_steps(opt), kernel_steps(raw))

    def test_inlining_switch(self) -> None:
        with optimise.inlining(True):
            self.assertTrue(optimise.INLINE)
        self.assertFalse(optimise.INLINE)  # the default objective is the stored size

    def test_switch_restores(self) -> None:
        self.assertTrue(optimise.ENABLED)
        with optimise.disabled():
            self.assertFalse(optimise.ENABLED)
        self.assertTrue(optimise.ENABLED)


class ObjectiveTest(unittest.TestCase):
    def test_default_is_the_smallest_stored_proof(self) -> None:
        stored = {}
        for name in ("off", "peephole", "stored", "kernel"):
            with optimise.objective(name):
                ct = compile_source(SRC, filename="t.py", theory_name="nat")
                stored[name] = len(ct.export().items)
        self.assertLessEqual(stored["stored"], stored["peephole"])
        self.assertLessEqual(stored["peephole"], stored["off"])
        self.assertTrue(optimise.ENABLED and not optimise.INLINE and optimise.FUSE)

    def test_unknown_objective(self) -> None:
        with self.assertRaises(ValueError):
            optimise.set_objective("fast")

    def test_every_objective_round_trips(self) -> None:
        mod = importlib.import_module("holpy.pyproof.tests.pyproof_fixture_functions")
        for name in optimise.OBJECTIVES:
            with optimise.objective(name):
                verdicts = compile_module(mod).check()
            self.assertEqual({v.status for v in verdicts.values()}, {"checked"}, name)

    def test_fusion_uses_the_library_macros(self) -> None:
        from holpy.kernel.term import Var
        from holpy.kernel.type import NatType
        from holpy.logic import context
        from holpy.syntax import parser
        context.set_context("nat")
        a, b = Var("a", NatType), Var("b", NatType)
        le = parser.parse_term("(b::nat) <= a")
        pt = ProofTerm.theorem("sub_add").substitution(x=a, y=b).implies_elim(
            ProofTerm.assume(le))
        out = run_optimise(pt)
        self.assertEqual(out.th, pt.th)
        self.assertEqual(out.rule, "apply_theorem_for")
        eq = ProofTerm.theorem("nat_minus_refl").substitution(x=a)
        fact = ProofTerm.assume(parser.parse_term("(a::nat) - a + 0 = 0 + 0"))
        plus = parser.parse_term("(plus::nat => nat => nat)")
        eqc = parser.parse_term("(equals::nat => nat => bool)")
        zero = parser.parse_term("(0::nat)")
        inner = ProofTerm.reflexive(plus).combination(eq).combination(ProofTerm.reflexive(zero))
        rhs = parser.parse_term("(0::nat) + 0")
        rew = ProofTerm.reflexive(eqc).combination(inner).combination(
            ProofTerm.reflexive(rhs)).equal_elim(fact)
        with mock.patch.object(optimise, "COMPRESS", False):
            out = run_optimise(rew)
        self.assertEqual(out.th, rew.th)
        self.assertEqual(out.rule, "rewrite_fact_with_prev")
        out = run_optimise(rew)  # with .compress: the instance of the theorem goes too
        self.assertEqual(out.th, rew.th)
        self.assertEqual((out.rule, out.args), ("rewrite_fact", "nat_minus_refl"))


class RoundTripTest(unittest.TestCase):
    def test_optimised_module_survives_export_and_recheck(self) -> None:
        mod = importlib.import_module("holpy.pyproof.tests.pyproof_fixture_match")
        for on in (True, False):
            ctx = optimise.enabled() if on else optimise.disabled()
            with ctx:
                cm = compile_module(mod)
                verdicts = cm.check()
            self.assertEqual({v.status for v in verdicts.values()}, {"checked"}, on)


if __name__ == "__main__":
    unittest.main()
