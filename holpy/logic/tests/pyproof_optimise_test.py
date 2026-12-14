"""The size optimiser: same statement, kernel-checked, never larger; switchable."""

import importlib
import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.logic import basic
from holpy.logic.pyproof import compile_module, compile_source, optimise
from holpy.logic.pyproof.optimise import optimise as run_optimise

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
        with optimise.inlining(False):
            self.assertFalse(optimise.INLINE)
        self.assertTrue(optimise.INLINE)

    def test_switch_restores(self) -> None:
        self.assertTrue(optimise.ENABLED)
        with optimise.disabled():
            self.assertFalse(optimise.ENABLED)
        self.assertTrue(optimise.ENABLED)


class RoundTripTest(unittest.TestCase):
    def test_optimised_module_survives_export_and_recheck(self) -> None:
        mod = importlib.import_module("holpy.logic.tests.pyproof_fixture_match")
        for on in (True, False):
            ctx = optimise.enabled() if on else optimise.disabled()
            with ctx:
                cm = compile_module(mod)
                verdicts = cm.check()
            self.assertEqual({v.status for v in verdicts.values()}, {"checked"}, on)


if __name__ == "__main__":
    unittest.main()
