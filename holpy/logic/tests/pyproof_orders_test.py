"""The order library and a total order on nat (the proofs the design review asked for)."""

from __future__ import annotations

import unittest

from holpy.logic.pyproof import compile_module
from holpy.logic.tests import pyproof_fixture_orders_nat as fixture
from holpy.syntax.settings import settings


class OrdersTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        self.cm = compile_module(fixture, theory="nat", name="pp_orders")

    def prop(self, name: str) -> str:
        with self.cm.active():
            return str(self.cm[name].result.prop)

    def test_library_and_instance_are_proved_and_kernel_checked(self) -> None:
        # every member is proved (total follows from le_cases)
        status = {i.name: i.status for i in self.cm.items}
        self.assertEqual({n for n, st in status.items() if st not in ("proved", "defined")},
                         set())
        verdicts = self.cm.check()
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)

    def test_order_axioms_use_the_operator_dunder(self) -> None:
        self.assertEqual(self.prop("Preorder_trans"),
                         "Preorder le --> le x y --> le y z --> le x z")

    def test_class_level_definition_with_and_not(self) -> None:
        self.assertEqual(self.prop("PartialOrder_lt"),
                         "PartialOrder_lt le x y <--> le x y & ~(x = y)")

    def test_theorem_of_a_parent_used_in_a_child_and_at_the_instance(self) -> None:
        self.assertEqual(self.prop("NatLe"), "TotalOrder (less_eq::nat => nat => bool)")
        self.assertEqual(self.prop("NatLe_trans3"), "a <= b --> b <= c --> c <= d --> a <= d")
        self.assertEqual(self.prop("use_at_instance"),
                         "a <= b --> b <= c --> c <= d --> a <= d")

    def test_importing_one_structure_brings_its_bases(self) -> None:
        from holpy.logic.pyproof.orders import TotalOrder
        cm = compile_module({"__name__": "user_module", "TotalOrder": TotalOrder},
                            theory="nat", name="pp_orders_one")
        self.assertEqual({i.name for i in cm.items if i.status == "defined"},
                         {"Preorder", "PartialOrder", "PartialOrder_lt", "TotalOrder"})


class OpenAxiomTest(unittest.TestCase):
    """A specialised theorem depends only on the axioms of the structure it comes from."""

    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        from holpy.logic.tests import pyproof_fixture_orders_open as open_fixture
        self.cm = compile_module(open_fixture, theory="nat", name="pp_orders_open")

    def test_status_follows_the_axioms_each_theorem_uses(self) -> None:
        status = {i.name: i.status for i in self.cm.items if i.name.startswith(("NatLe", "uses"))}
        self.assertEqual(status["NatLe_total"], "unproved")
        self.assertEqual(status["NatLe"], "conditional")
        self.assertEqual(status["NatLe_trans3"], "proved")  # a Preorder theorem: refl, trans only
        self.assertEqual(status["uses_preorder_theorem"], "proved")
        self.assertEqual(status["NatLe_uses_pre"], "conditional")  # a TotalOrder theorem
        self.assertEqual(status["uses_total_order_theorem"], "conditional")
        self.assertEqual(self.cm["uses_total_order_theorem"].result.rests_on, ["NatLe_uses_pre"])

    def test_kernel_verdict_agrees(self) -> None:
        verdict = {k: v.status for k, v in self.cm.check().items()}
        self.assertEqual(verdict["uses_preorder_theorem"], "checked")
        self.assertEqual(verdict["NatLe_trans3"], "checked")
        # a proof that contains the sorry of NatLe_total is never reported proved
        for name in ("NatLe", "NatLe_uses_pre", "uses_total_order_theorem"):
            self.assertEqual(verdict[name], "assumed", name)


if __name__ == "__main__":
    unittest.main()
