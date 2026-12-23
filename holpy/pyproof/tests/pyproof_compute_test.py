"""``by(compute)``: a claim about concrete values, proved by evaluation in the kernel."""

from __future__ import annotations

import unittest
from unittest import mock

from holpy.kernel import theory
from holpy.kernel.report import ProofReport
from holpy.macros import compute as compute_macro
from holpy.pyproof import PyProofError, compile_module, compile_source
from holpy.pyproof.tests import pyproof_fixture_compute as fixture
from holpy.pyproof.tests import pyproof_fixture_compute_gap as gap_fixture


class ByComputeTest(unittest.TestCase):
    def test_no_oracle_and_recorded(self):
        ct = compile_source("def f():\n    show(all(i * i <= 16 for i in range(5)))\n    return compute\n",
                            filename="t.py", theory_name="real")
        rpt = ProofReport()
        th = theory.check_proof(ct.pt.export(), rpt, no_gaps=True)
        self.assertEqual((th.hyps, rpt.macros_eval, ct.gaps, sorted(ct.oracles)), ((), set(), [], []))

    def test_definitions_of_the_module(self):
        mod = compile_module(fixture, name="pp_compute")
        self.assertEqual([(i.name, i.status) for i in mod.items if i.kind == "thm"],
                         [("weights_bounded", "proved"), ("row_one", "proved")])
        for name, verdict in mod.check().items():
            self.assertTrue(verdict.describe().startswith("kernel-checked"), (name, verdict.describe()))

    def test_a_theorem_named_like_a_definition_is_not_evaluated_with(self):
        [_, item] = compile_module(gap_fixture, name="pp_compute_gap").items
        [gap] = item.result.gaps
        self.assertIn("no value for `7 DIV 2`", gap.message)

    def test_a_gap_reached_by_evaluation_is_reported(self):
        """If evaluation does use an unproved theorem of the module, the claim is conditional."""
        with mock.patch.object(compute_macro, "_is_definition", return_value=True):
            [_, item] = compile_module(gap_fixture, name="pp_compute_gap2").items
        self.assertEqual((item.status, item.result.rests_on), ("conditional", ["halve_def"]))

    def refused(self, *lines: str, args: str = "") -> str:
        src = f"def f({args}):\n" + "".join(f"    {ln}\n" for ln in lines)
        with self.assertRaises(PyProofError) as cm:
            compile_source(src, filename="t.py", theory_name="real")
        return str(cm.exception)

    def test_a_false_claim_names_the_values(self):
        msg = self.refused("show(all(i * i <= 10 for i in range(5)))",
                           "assert all(i * i <= 10 for i in range(5)), by(compute)")
        self.assertIn("t.py:3", msg)
        self.assertIn("i = 4", msg)

    def test_a_variable_has_no_value(self):
        msg = self.refused("show(n + 1 == 2)", "assert n + 1 == 2, by(compute)", args="n: nat")
        self.assertIn("variable", msg)

    def test_facts_are_refused(self):
        msg = self.refused("given(h=n == 1)", "show(real(1) + 1 == 2)",
                           "assert real(1) + 1 == 2, by(compute, h)", args="n: nat")
        self.assertIn("takes no facts", msg)


if __name__ == "__main__":
    unittest.main()
