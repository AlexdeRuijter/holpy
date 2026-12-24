"""What automation cites (holpy.pyproof.basis): attribution, declared bases, reporting."""

from __future__ import annotations

import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.logic import basic
from holpy.pyproof import basis, compile_module, compile_source
from holpy.pyproof.tests import pyproof_fixture_limits as limits_fx
from holpy.pyproof.tests import pyproof_fixture_automation as linarith_fx


class BasisTest(unittest.TestCase):

    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = compile_module(linarith_fx, name="pp_basis")

    def test_linarith_step_lists_what_its_macro_cites(self) -> None:
        ct = self.mod["le_from_lt"].result
        [sc] = ct.automation
        self.assertEqual(sc.tactic, "linarith")
        self.assertIn("real_sub_lt", sc.cites["real_linarith"])
        self.assertEqual(sc.outside, [])

    def test_theorems_the_proof_names_are_not_listed(self) -> None:
        ct = self.mod["le_from_lt_named"].result  # by(L.real_lt_imp_le, h): nothing automated
        self.assertEqual(ct.automation, [])

    def test_report_and_json_carry_the_automation(self) -> None:
        self.assertIn("automation cites", str(self.mod.report))
        full = self.mod["le_from_lt"].full
        self.assertEqual(full["automation"][0]["tactic"], "linarith")
        self.assertIn("real_linarith", full["automation"][0]["cites"])

    def test_compiled_expansions_stay_inside_the_declared_bases(self) -> None:
        for mod in (self.mod, compile_module(limits_fx, name="pp_basis_limits")):
            for it in mod.items:
                for sc in getattr(it.result, "automation", None) or []:
                    self.assertEqual(sc.outside, [], (it.name, sc.line))

    def test_polynomial_steps_stay_inside_the_declared_bases(self) -> None:
        for claim, how in (("(x + 1) * (x - 1) == power(x, 2) - 1", "ring"),
                           ("2 * x * y <= x * x + power(y, 2)", "nlinarith, x - y")):
            src = f"def f(x: real, y: real):\n    show({claim})\n    assert {claim}, by({how})\n"
            [sc] = compile_source(src, filename="t.py", theory_name="real").automation
            self.assertEqual([o for o in sc.outside if o[0].startswith("real_")], [], claim)

    def test_stored_macro_steps_stay_inside_the_declared_bases(self) -> None:
        for thy in ("real", "limits"):
            for name, steps in basis.stored_cites(thy).items():
                for sc in steps:
                    self.assertEqual(sc.outside, [], (thy, name, sc.tactic))

    def test_undeclared_tactic_and_wrong_home_are_outside(self) -> None:
        basic.load_theory("real")
        pt = ProofTerm.theorem("real_add_comm")
        undeclared = basis.step_cites(1, "no_such_tactic", pt, set())
        self.assertEqual(undeclared.outside, [("no_such_tactic", "real_add_comm")])
        self.assertIsNone(basis.step_cites(1, "no_such_tactic", pt, {"real_add_comm"}))
        self.assertTrue(basis.pinned("real_add_comm", "real"))
        self.assertFalse(basis.pinned("real_add_comm", "nat"))


if __name__ == "__main__":
    unittest.main()
