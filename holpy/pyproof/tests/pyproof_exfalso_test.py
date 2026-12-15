"""Ex falso: a cited equation rewrites a cited fact to False, and False proves any claim."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import PyProofError, compile_source
from holpy.syntax.settings import settings


class ExFalsoTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("set")

    def compile(self, given: str, claim: str, step: str):  # type: ignore[no-untyped-def]
        src = (f"def f(x: nat, A: Set[nat], B: Set[nat]):\n    given(h={given})\n"
               f"    show({claim})\n    {step}\n")
        return compile_source(src, filename="t.py", theory_name="set", namespace={})

    def test_cited_fact_rewritten_to_false_proves_false(self) -> None:
        ct = self.compile("x in Set[nat]()", "False",
                          "assert False, by(L.member_empty_simp, h)")
        self.assertEqual(str(ct.prop), "x Mem {} --> false")

    def test_cited_fact_rewritten_to_false_proves_any_claim(self) -> None:
        ct = self.compile("x in Set[nat]()", "x in A",
                          "assert x in A, by(L.member_empty_simp, h)")
        self.assertEqual(str(ct.prop), "x Mem {} --> x Mem A")

    def test_cited_fact_rewritten_to_the_claim(self) -> None:
        ct = self.compile("x in A & B", "x in A and x in B",
                          "assert x in A and x in B, by(L.member_inter_iff, h)")
        self.assertEqual(str(ct.prop), "x Mem A Int B --> x Mem A & x Mem B")

    def test_false_claim_refused_when_no_fact_rewrites_to_false(self) -> None:
        with self.assertRaises(PyProofError):
            self.compile("x in A", "False", "assert False, by(L.member_empty_simp, h)")

    def test_false_in_scope_proves_a_claim_without_reason(self) -> None:
        ct = self.compile("False", "x in A", "assert x in A")
        self.assertEqual(str(ct.prop), "false --> x Mem A")

    def test_auto_uses_false_in_scope(self) -> None:
        ct = self.compile("False", "x in A", "assert x in A, by(auto)")
        self.assertEqual(str(ct.prop), "false --> x Mem A")


if __name__ == "__main__":
    unittest.main()
