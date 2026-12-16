"""Hypotheses in the signature, ``-> P``, and facts passed for hypotheses by keyword."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import PyProofError, compile_source
from holpy.pyproof.tests import pyproof_fixture_signature as fx
from holpy.syntax.settings import settings


class SignatureTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("real")

    def compile(self, src: str):  # type: ignore[no-untyped-def]
        return compile_source(src, filename="t.py", theory_name="real", namespace={})

    def fails(self, thm) -> str:  # type: ignore[no-untyped-def]
        with self.assertRaises(PyProofError) as cm:
            thm.compile() if hasattr(thm, "compile") else self.compile(thm)
        return str(cm.exception)

    # --- the statement in the signature --------------------------------------------------

    def test_signature_states_the_same_theorem_as_given_show(self) -> None:
        a = fx.lt_imp_le.check()
        b = fx.old_style.check()
        self.assertEqual(str(a.prop), "x < y --> x <= y")
        self.assertEqual(a.prop, b.prop)
        self.assertEqual({k: str(v) for k, v in fx.lt_imp_le.compile().hyps.items()},
                         {"h": "x < y"})

    def test_default_is_optional_and_only_auto(self) -> None:
        ct = self.compile("def f(x: real, y: real, *, h: x < y) -> x <= y:\n"
                          "    return L.real_lt_imp_le(h)\n")
        self.assertEqual(str(ct.prop), "x < y --> x <= y")
        self.assertIn("can only be `auto`", self.fails(
            "def f(x: real, y: real, *, h: x < y = 3) -> x <= y:\n"
            "    return L.real_lt_imp_le(h)\n"))

    def test_signature_and_given_mix(self) -> None:
        ct = self.compile("def f(x: real, y: real, z: real, *, h: x < y) -> x <= z:\n"
                          "    given(g=y < z)\n    return by(linarith, h, g)\n")
        self.assertEqual(str(ct.prop), "x < y --> y < z --> x <= z")

    def test_conclusion_stated_twice(self) -> None:
        self.assertIn("stated twice", self.fails(
            "def f(x: real, y: real, *, h: x < y) -> x <= y:\n    show(x <= y)\n"
            "    return L.real_lt_imp_le(h)\n"))

    def test_hypothesis_needs_a_statement(self) -> None:
        self.assertIn("needs its statement", self.fails(
            "def f(x: real, y: real, *, h) -> x <= y:\n    return auto\n"))

    # --- calls: loose and explicit --------------------------------------------------------

    def test_call_without_the_hypothesis_finds_it(self) -> None:
        self.assertEqual(str(fx.call_loose.check().prop), "a < b --> a <= b")

    def test_call_with_the_hypothesis_uses_it(self) -> None:
        self.assertEqual(str(fx.call_explicit.check().prop), "a < b --> a <= b")

    def test_given_names_are_passable_too(self) -> None:
        self.assertEqual(str(fx.call_old_style_explicit.check().prop), "a < b --> a <= b")

    def test_fact_given_that_does_not_fit(self) -> None:
        msg = self.fails(fx.call_wrong_fact)
        self.assertIn("the fact given for the hypothesis `h` of lt_imp_le does not state it",
                      msg)
        self.assertIn("needed: a < b", msg)
        self.assertIn("given:  b < a   (`h=ba`)", msg)
        self.assertNotIn("was not given", msg)

    def test_hypothesis_not_given_and_not_found(self) -> None:
        for thm in (fx.call_missing, fx.call_missing_in_return):
            with self.subTest(thm.fn.__name__):
                msg = self.fails(thm)
                self.assertIn("the hypothesis `h` of lt_imp_le was not given, and it could "
                              "not be found among the facts in scope", msg)
                self.assertIn("needed: a < b", msg)
                self.assertIn("lt_imp_le(..., h=<fact>)", msg)
                self.assertNotIn("does not state it", msg)

    def test_not_a_fact(self) -> None:
        msg = self.fails("def f(n: nat, *, h: 0 <= n) -> 0 <= n:\n    decreasing(n)\n"
                         "    if n == 0:\n        return linarith\n    else:\n"
                         "        ih = f(n - 1, h=n)\n        return linarith\n")
        self.assertIn("`n` is not a fact", msg)

    # --- self-calls ------------------------------------------------------------------------

    def test_induction_hypothesis_with_a_fact_passed(self) -> None:
        self.assertEqual(str(fx.le_add_right.check().prop), "m <= n --> m <= n + k")

    def test_measure_call_loose_explicit_and_wrong(self) -> None:
        src = ("def f(n: nat, *, h: 0 <= n) -> 0 <= n:\n    decreasing(n)\n"
               "    if n == 0:\n        return linarith\n    else:\n"
               "        pos: 0 <= n - 1 = linarith\n        ih = f(n - 1{arg})\n"
               "        return linarith\n")
        self.compile(src.format(arg=""))
        self.compile(src.format(arg=", h=pos"))
        msg = self.fails(src.format(arg=", h=h"))
        self.assertIn("the fact given for the hypothesis `h` of f does not state it", msg)
        self.assertIn("needed: 0 <= n - 1", msg)

    def test_measure_call_hypothesis_not_found(self) -> None:
        msg = self.fails("def f(n: nat, m: nat, *, h: m < n) -> 0 <= n:\n    decreasing(n)\n"
                         "    if n == 0:\n        return linarith\n    else:\n"
                         "        ih = f(n - 1, m + 5)\n        return linarith\n")
        self.assertIn("the induction hypothesis needs m + 5 < n - 1", msg)
        self.assertIn("hypothesis `h` of f, which was not given and could not be found", msg)


if __name__ == "__main__":
    unittest.main()
