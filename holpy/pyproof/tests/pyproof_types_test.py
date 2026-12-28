"""Types of variables: domains, ``univ``, names of constants, numerals as keyword arguments."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import CompiledTheorem, PyProofError, compile_module, compile_source
from holpy.pyproof.tests import pyproof_fixture_constant_names as constant_names
from holpy.pyproof.tests import pyproof_fixture_open_lambda as open_lambda
from holpy.syntax.settings import settings


class TypesTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("real")

    def compile(self, *lines: str) -> CompiledTheorem:
        src = lines[0] + "\n" + "".join(f"    {line}\n" for line in lines[1:])
        ct = compile_source(src, filename="t.py", theory_name="real", namespace={})
        self.assertEqual(ct.gaps, [])
        ct.check()
        return ct

    def error(self, *lines: str) -> str:
        with self.assertRaises(PyProofError) as cm:
            self.compile(*lines)
        return str(cm.exception)

    def test_function_and_set_types_as_domains(self) -> None:
        for D in ("Fn[nat, real]", "Set[real]", "Pred[nat]", "Fn[nat, Set[real], bool]"):
            with self.subTest(D):
                self.compile(f"def t(P: Pred[{D}]):", f"h = given(all(P(g) for g in {D}))",
                             f"show(all(P(g) for g in {D}))", f"for g in {D}:",
                             "    k: P(g) = h", "return k")
        self.compile("def t(P: Pred[Fn[nat, real]]):",
                     "h = given(any(P(g) for g in Fn[nat, real]))",
                     "show(any(P(g) for g in Fn[nat, real]))",
                     "g, hg = choose(h)", "return by(hg, witness=g)")

    def test_an_unknown_domain(self) -> None:
        msg = self.error("def t(P: Pred[nat]):", "show(all(P(g) for g in foo))", "return auto")
        self.assertIn("unknown iteration domain `foo`", msg)
        self.assertIn("a type such as `Fn[nat, real]`", msg)

    def test_membership_in_univ(self) -> None:
        self.compile("def t(x: real):", "show(x in univ)", "return by(L.member_univ)")

    def test_the_name_of_a_constant(self) -> None:
        msg = self.error("def t(one: real):", "show(one == one)", "return auto")
        self.assertIn("t.py:1: `one` cannot be the name of a variable: it is the numeral", msg)
        msg = self.error("def t(x: real):", "show(all(abs == abs for abs in real))",
                         "return auto")
        self.assertIn("t.py:2: `abs` cannot be the name of a variable: it is a constant of the "
                      "theory", msg)
        self.assertIn("`abs0`", msg)
        msg = self.error("def t(P: Pred[nat]):", "h = given(any(P(n) for n in nat))",
                         "show(any(P(n) for n in nat))", "Suc, hs = choose(h)", "return hs")
        self.assertIn("t.py:4: `Suc` cannot be the name of a variable", msg)

    def test_a_parameter_of_a_definition_with_the_name_of_a_constant(self) -> None:
        cm = compile_module(constant_names)
        self.assertEqual([it.status for it in cm.items], ["defined", "proved"])
        self.assertEqual(cm["neutral"].full["prop"], "neutral zero0 n ⟷ zero0 + n = n")
        self.assertEqual(cm.check()["neutral_zero"].status, "checked")

    def test_a_lambda_that_only_passes_its_variable_to_a_polymorphic_function(self) -> None:
        """`card(U)` leaves the elements of `U` open; the fact given to the lemma fixes them."""
        cm = compile_module(open_lambda)
        self.assertEqual([it.status for it in cm.items], ["proved", "proved"])
        self.assertEqual(cm.check()["same_card"].status, "checked")

    def test_a_numeral_as_a_keyword_argument(self) -> None:
        self.compile("def t(x: real):", "show(0 + x == x + 0)",
                     "return L.real_add_comm(x=0, y=x)")
        msg = self.error("def t(x: real, n: Pred[nat]):", "show(0 + x == x + 0)",
                         "return L.real_add_comm(x=n, y=x)")
        self.assertIn("the argument `n` has type nat => bool, but real_add_comm's variable x "
                      "has type real", msg)


if __name__ == "__main__":
    unittest.main()
