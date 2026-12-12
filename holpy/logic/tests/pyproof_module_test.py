# ruff: noqa: F821
"""Statements without proofs, deliberate gaps, conditional theorems and the module report."""

from __future__ import annotations

import sys
import unittest

from holpy.logic import basic
from holpy.logic.pyproof import L, PyProofError, by, compile_source, given, report, show, theorem, sorry  # noqa: F401


@theorem(theory="nat")
def zero_right(n: nat):
    """A target: statement only."""
    show(n + 0 == n)
    ...


@theorem(theory="nat")
def uses_unproved(n: nat):
    show(n + 0 == n)
    assert n + 0 == n, by(zero_right)


@theorem(theory="nat")
def uses_conditional(n: nat):
    show(n + 0 == n)
    assert n + 0 == n, by(uses_unproved)


@theorem(theory="nat")
def proved_alone(n: nat):
    show((n + 1) * (n + 1) == n * n + 2 * n + 1)
    assert (n + 1) * (n + 1) == n * n + 2 * n + 1, by(auto)  # noqa: F821


@theorem(theory="nat")
def uses_proved(n: nat):
    show((n + 1) * (n + 1) == n * n + 2 * n + 1)
    assert (n + 1) * (n + 1) == n * n + 2 * n + 1, by(proved_alone)


@theorem(theory="nat")
def with_sorry(n: nat):
    show(n * 1 == n)
    assert n * 1 == n, by(sorry)


class UnprovedTest(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("nat")

    def test_statement_only_theorem_is_unproved_and_checks_as_conditional(self) -> None:
        ct = zero_right.compile()
        self.assertEqual(ct.status, "unproved")
        self.assertTrue(ct.conditional)
        self.assertEqual([g.kind for g in ct.gaps], ["unproved"])
        self.assertEqual(str(ct.prop), "n + 0 = n")
        ct.check()  # conditional results may contain the gap

    def test_citing_an_unproved_theorem_is_conditional_and_lists_it(self) -> None:
        ct = uses_unproved.compile()
        self.assertEqual((ct.status, ct.cites, ct.rests_on),
                         ("conditional", ["zero_right"], ["zero_right"]))
        ct.check()
        ct2 = uses_conditional.compile()
        self.assertEqual(ct2.rests_on, ["uses_unproved"])  # direct; the report is transitive

    def test_citing_a_proved_theorem_stays_proved(self) -> None:
        ct = uses_proved.compile()
        self.assertEqual((ct.status, ct.cites, ct.rests_on), ("proved", ["proved_alone"], []))
        self.assertEqual(ct.check().hyps, ())

    def test_sorry_is_a_gap_in_every_mode(self) -> None:
        ct = with_sorry.compile()  # not keep-going
        self.assertEqual([(g.kind, g.message) for g in ct.gaps], [("sorry", "by(sorry)")])
        self.assertEqual(ct.status, "conditional")
        ct.check()

    def test_a_type_error_in_an_unproved_statement_is_reported(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat):\n    show(n + True == n)\n    ...\n",
                           filename="t.py", theory_name="nat")
        self.assertIn("t.py:2: type mismatch in `n + True`", str(cm.exception))
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(n: nat):\n    show(n == True)\n    ...\n",
                           filename="t.py", theory_name="nat")
        self.assertIn("`n` has type nat, `True` has type bool", str(cm.exception))

    def test_report_lists_status_and_transitive_dependencies(self) -> None:
        rep = report(sys.modules[__name__])
        self.assertEqual({i.name: i.status for i in rep.items},
                         {"zero_right": "unproved", "uses_unproved": "conditional",
                          "uses_conditional": "conditional", "proved_alone": "proved",
                          "uses_proved": "proved", "with_sorry": "conditional"})
        self.assertEqual(rep["uses_conditional"].rests_on, ["uses_unproved", "zero_right"])
        self.assertRegex(rep["with_sorry"].gaps[0], r"^line \d+: sorry$")
        self.assertIn("unproved    zero_right", str(rep))

    def test_each_theorem_appears_once_in_the_report(self) -> None:
        ns = dict(vars(sys.modules[__name__]))
        ns["alias"] = zero_right  # bound under a second name
        ns["again"] = theorem(theory="nat")(zero_right.fn)  # wrapped a second time
        names = [i.name for i in report(ns).items]
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(names.count("zero_right"), 1)


if __name__ == "__main__":
    unittest.main()
