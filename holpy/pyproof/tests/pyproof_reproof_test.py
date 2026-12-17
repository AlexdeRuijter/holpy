"""A re-proof of a stored library theorem is compiled in place: in its theory file cut
off just before the theorem, so neither the proof nor its automation sees later theorems."""

from __future__ import annotations

import unittest

from holpy.pyproof import compile_module
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.tests import pyproof_fixture_reproof as fx


class ReproofInPlaceTest(unittest.TestCase):

    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = compile_module(fx, name="pp_reproof")

    def test_reproof_keeps_the_library_name(self) -> None:
        it = self.mod["real_lt_neq"]
        self.assertEqual(it.status, "proved")
        self.assertEqual(it.result.reproves, "real")

    def test_automation_cannot_read_ahead(self) -> None:
        # real_linarith rewrites with real_sub_lt (item 87), after real_lt_imp_le (item 77)
        it = self.mod["real_lt_imp_le"]
        self.assertEqual(it.status, "conditional")
        self.assertIn("real_sub_lt", it.result.gaps[0].message)

    def test_reproof_cannot_cite_itself(self) -> None:
        it = self.mod["real_le_refl"]
        self.assertEqual(it.status, "conditional")
        self.assertIn("stored before it", it.result.gaps[0].message)

    def test_other_statement_is_an_error(self) -> None:
        self.assertIn("another statement", self.mod["real_not_leq"].error)

    def test_other_statement_error_shows_both(self) -> None:
        err = self.mod["real_not_leq"].error
        self.assertIn("this proof states:  ", err)
        self.assertIn("real.json stores:  ", err)
        self.assertIn("they first differ at: ", err)

    def test_negation_form_is_matched_and_restored(self) -> None:
        it = self.mod["real_eqI_from_lt_gt"]
        self.assertFalse(it.error)
        self.assertTrue(it.result.prop.arg1.arg.is_const("false"))  # stored A --> false

    def test_stored_greater_is_matched_and_restored(self) -> None:
        it = self.mod["real_ge_to_le"]
        self.assertEqual(it.status, "proved")
        self.assertEqual(it.result.prop.arg1.head.name, "greater")  # the stored form

    def test_unreadable_statement_says_why(self) -> None:
        err = self.mod["real_of_nat_minus"].error
        self.assertIn("its statement cannot be read", err)
        self.assertIn("cannot read `[0]` as a term", err)

    def test_module_theorem_cites_a_reproof(self) -> None:
        self.assertEqual(self.mod["uses_module_item"].status, "proved")

    def test_reproofs_are_not_exported(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.mod.export(allow_unproved=True)
        self.assertIn("re-proofs of stored theorems", str(cm.exception))
        self.assertIn("real_lt_neq", str(cm.exception))

    def test_single_compile_is_in_place_too(self) -> None:
        ct = fx.real_lt_neq.compile()
        self.assertEqual(ct.reproves, "real")
        self.assertFalse(ct.gaps)
        self.assertTrue(fx.real_lt_imp_le.compile(keep_going=True).gaps)


if __name__ == "__main__":
    unittest.main()
