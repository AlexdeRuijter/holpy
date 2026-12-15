"""``by(z3)``: an oracle step that works when Z3 is installed and says so when it is not."""

from __future__ import annotations

import unittest
from unittest import mock

from holpy.kernel.proofterm import ProofTerm
from holpy.prover import z3wrapper
from holpy.pyproof import PyProofError, compile_module, compile_source
from holpy.pyproof.check import check_module
from holpy.pyproof.tests import pyproof_fixture_z3 as fx

SRC = ("def f(x: real, y: real):\n"
       "    given(h1=x <= y, h2=0 <= x)\n"
       "    show(x * x <= y * y)\n"
       "    assert x * x <= y * y, by(z3, h1, h2)\n")
needs_z3 = unittest.skipUnless(z3wrapper.z3_loaded, "z3-solver is not installed")


class Z3ResolverTest(unittest.TestCase):
    @needs_z3
    def test_proves_and_is_recorded_as_an_oracle(self) -> None:
        ct = compile_source(SRC, filename="t.py", theory_name="real")
        self.assertEqual(ct.oracles, {"z3"})
        self.assertEqual(ct.oracle_steps, [(4, "z3")])
        self.assertEqual(ct.check().hyps, ())
        self.assertEqual(list(ct.rests_by_source()), ["oracle:z3"])

    @needs_z3
    def test_a_false_claim_reports_the_counterexample(self) -> None:
        bad = SRC.replace("assert x * x <= y * y", "assert y * y <= x * x").replace(
            "show(x * x <= y * y)", "show(y * y <= x * x)")
        with self.assertRaises(PyProofError) as cm:
            compile_source(bad, filename="t.py", theory_name="real")
        self.assertIn("counterexample", str(cm.exception))
        self.assertIn("t.py:4", str(cm.exception))

    def test_without_z3_the_step_says_how_to_install_it(self) -> None:
        with mock.patch.object(z3wrapper, "z3_loaded", False):
            with self.assertRaises(PyProofError) as cm:
                compile_source(SRC, filename="t.py", theory_name="real")
        self.assertIn("pip install z3-solver", str(cm.exception))

    def test_without_z3_a_stored_z3_line_is_not_accepted_unchecked(self) -> None:
        from holpy.logic import basic
        from holpy.syntax import parser
        from holpy.logic import context
        basic.load_theory("real")
        context.set_context("real", vars={"x": "real"})
        t = parser.parse_term("x <= x")
        with mock.patch.object(z3wrapper, "z3_loaded", False):
            with self.assertRaises(z3wrapper.Z3Exception) as cm:
                ProofTerm("z3", args=t, prevs=[])
        self.assertIn("not installed", str(cm.exception))

    @needs_z3
    def test_module_verdict_report_and_strict_check_name_the_oracle(self) -> None:
        mod = compile_module(fx, name="pp_z3")
        v = mod.check()["square_mono"]
        self.assertEqual((v.status, v.oracles), ("checked", ("z3",)))
        self.assertIn("oracle z3", v.describe())
        groups = mod.report["square_mono"].groups
        self.assertEqual(groups["oracle:z3"], [{"where": "oracle step", "line": 13, "name": ""}])
        info: list[str] = []
        self.assertEqual(check_module(fx, info=info), [])
        self.assertIn("square_mono: rests on oracle:z3: oracle step (line 13)", info)
        self.assertEqual(check_module(fx, no_assumptions=True),
                         ["square_mono: line 13: oracle:z3 (step not checked by the kernel)"])


if __name__ == "__main__":
    unittest.main()
