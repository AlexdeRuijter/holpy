"""Typing of terms from their context: lambdas, numerals and polymorphic constants take the
type their place expects, and nothing from the kernel escapes as a raw exception.

The cases are the ones proof agents hit while proving analysis statements (2026-12-17):
each crashed with ``TermException: abstract_over: wrong type`` or
``InvalidDerivationException`` before."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source
from holpy.syntax.settings import settings


def compiles(src: str, theory: str):
    return compile_source(src, filename="t.py", theory_name=theory, namespace={})


class TermTypingTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def fails(self, src: str, theory: str) -> str:
        with self.assertRaises(PyProofError) as cm:
            compiles(src, theory)
        return str(cm.exception)

    # --- a lambda is typed after the arguments that fix its type -----------------------

    def test_lambda_typed_from_a_later_argument(self) -> None:
        ct = compiles("def t(s: Set[real], a: real):\n"
                      "    show(image(lambda y: y + a, s) == image(lambda y: y + a, s))\n"
                      "    return auto\n", "realintegral")
        self.assertEqual(str(ct.pt.prop), "image (%y. y + a) s = image (%y. y + a) s")

    def test_lambda_typed_from_the_net(self) -> None:
        ct = compiles("def t(f: Fn[real, real], f1: real, x: real, s: Set[real]):\n"
                      "    given(h=tendsto_real(lambda b: (f(b) - f(x)) / (b - x), f1,"
                      " within(atreal(x), s)))\n"
                      "    show(tendsto_real(lambda b: (f(b) - f(x)) / (b - x), f1,"
                      " within(atreal(x), s)))\n"
                      "    return h\n", "realderivative")
        self.assertIn("tendsto_real (%b. (f b - f x) / (b - x)) f1", str(ct.pt.prop))

    def test_lambda_typed_from_its_body(self) -> None:
        # THE has only the lambda as argument: `y == x` gives y the type of x
        ct = compiles("def t(x: real):\n    show(The(lambda y: y == x) == x)\n    ...\n", "real")
        self.assertEqual(str(ct.prop), "(THE y. y = x) = x")

    def test_of_nat_in_a_sum_lambda(self) -> None:
        compiles("def t(f: Fn[nat, real], n: nat):\n"
                 "    show(sum(nat_interval(0, n), lambda i: f(i) * of_nat(i))"
                 " == sum(nat_interval(0, n), lambda i: f(i) * of_nat(i)))\n"
                 "    return auto\n", "realintegral")

    def test_untypable_lambda_is_an_error_with_a_location(self) -> None:
        msg = self.fails("def t(x: real):\n    show(The(lambda y: True) == x)\n    ...\n", "real")
        self.assertTrue(msg.startswith("t.py:2:"), msg)
        self.assertNotIn("Traceback", msg)

    # --- numerals and polymorphic constants take the expected type ---------------------

    def test_of_nat_arithmetic_takes_the_other_side_type(self) -> None:
        ct = compiles("def t(a: real, m: nat):\n    given(h=a <= of_nat(m) - 1)\n"
                      "    show(a <= of_nat(m) - 1)\n    return h\n", "real")
        self.assertEqual(str(ct.hyps["h"]), "a <= of_nat m - 1")
        self.assertEqual(str(ct.hyps["h"].arg.get_type()), "real")

    def test_argument_of_a_function_variable(self) -> None:
        ct = compiles("def t(f: Fn[real, real], n: nat):\n"
                      "    show(f(of_nat(n) + 1) == f(of_nat(n) + 1))\n    return auto\n",
                      "real")
        self.assertEqual(str(ct.pt.prop), "f (of_nat n + 1) = f (of_nat n + 1)")

    def test_numeral_as_lemma_argument(self) -> None:
        # the third variable of has_real_integral_const is real: 1 and of_nat(1) are real
        for arg in ("1", "of_nat(1)"):
            msg = self.fails("def t(a: real, b: real):\n    show(True)\n"
                             f"    k = L.has_real_integral_const(a, b, {arg})\n"
                             "    return auto\n", "realintegral")
            self.assertIn("needs a <= b", msg)
            self.assertNotIn("InvalidDerivationException", msg)

    def test_lemma_argument_of_the_wrong_type(self) -> None:
        msg = self.fails("def t(a: real, b: real, m: Set[real]):\n    show(True)\n"
                         "    k = L.has_real_integral_const(a, b, m)\n"
                         "    return auto\n", "realintegral")
        self.assertIn("the argument `m` has type real set, but has_real_integral_const's "
                      "variable c has type real", msg)

    def test_witness_takes_the_binder_type(self) -> None:
        compiles("def t(a: real):\n    show(any(0 <= x for x in real))\n"
                 "    h: 0 <= a * a = by(nlinarith)\n    return by(witness=a * a)\n", "real")
        msg = self.fails("def t(a: real):\n    show(any(0 <= x for x in real))\n"
                         "    h: 0 <= 0 = auto\n    return by(witness=0)\n", "real")
        self.assertIn("witness (0::real): the fact (0::real) <= 0 is not in scope", msg)
        self.assertNotIn("internal error", msg)


if __name__ == "__main__":
    unittest.main()
