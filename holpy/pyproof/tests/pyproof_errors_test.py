"""Error messages: say where, what failed and, when known, why; no compiler internals."""

from __future__ import annotations

import os
import traceback
import unittest
import warnings
from unittest import mock

from holpy.logic import basic
from holpy.pyproof import PyProofError, PyProofWarning, compile_source
from holpy.pyproof.check import _full
from holpy.pyproof.tests import pyproof_fixture_errors as fx
from holpy.syntax.settings import settings

HEAD = "def f(x: real, y: real):\n    given(h=x < y)\n    show({goal})\n"


class ErrorsTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("real")

    def fails(self, goal: str, body: str, head: str = HEAD, theory: str = "real") -> str:
        with self.assertRaises(PyProofError) as cm:
            compile_source(head.format(goal=goal) + body, filename="t.py",
                           theory_name=theory, namespace={})
        return str(cm.exception)

    # --- what the user sees around the message ------------------------------------------

    def test_traceback_has_no_compiler_frames(self) -> None:
        with mock.patch.dict(os.environ, {"HOLPY_PYPROOF_TRACEBACK": ""}):
            with self.assertRaises(PyProofError) as cm:
                fx.wrong_half.check()
        files = [fr.filename for fr in traceback.extract_tb(cm.exception.__traceback__)]
        self.assertFalse([f for f in files if f.endswith(("compiler.py", "bindings.py"))], files)
        self.assertIn("pyproof_fixture_errors.py:13: cannot show `x < y`", str(cm.exception))

    def test_error_is_named_where_it_is_imported(self) -> None:
        self.assertEqual(PyProofError.__module__, "holpy.pyproof")

    def test_cli_keeps_the_whole_message(self) -> None:
        self.assertEqual(_full("t.py:5: cannot show `a`\n  needed: a\n  given:  b"),
                         "t.py:5: cannot show `a`\n    needed: a\n    given:  b")

    def test_syntax_error_says_where(self) -> None:
        msg = self.fails("x <= y", "    return by(h, implies(x < y, x <=))\n")
        self.assertTrue(msg.startswith("t.py:4: invalid Python syntax"), msg)

    # --- terms -------------------------------------------------------------------------

    def test_power_operator_names_the_spelling(self) -> None:
        msg = self.fails("x ** 2 >= 0", "    return auto\n")
        self.assertEqual(msg, "t.py:3: cannot read `x ** 2` as a term: `**` in `x ** 2` is not "
                              "an operator of terms; write a power as `power(x, n)`")

    def test_no_parser_dump(self) -> None:
        msg = self.fails("x <= y", "    return auto\n",
                         head="def f(x: real, y: real):\n    show(x <= y @ 2)\n")
        self.assertNotIn("Expected one of", msg)

    def test_missing_constant_names_the_theory(self) -> None:
        msg = self.fails("n + 0 == n", "    return auto\n", head="def f(n: nat):\n"
                         "    show({goal})\n", theory="logic_base")
        self.assertIn("`n + 0` needs the constant `plus`, which theory 'logic_base' does "
                      "not define", msg)

    def test_fact_where_a_value_is_expected(self) -> None:
        msg = self.fails("x <= y", "    return L.real_lt_imp_le(foo=h)\n")
        self.assertIn("`h` names a fact, but a value is expected here", msg)

    def test_misspelt_fact_as_argument(self) -> None:
        msg = self.fails("x <= y", "    return L.real_lt_imp_le(hh)\n")
        self.assertIn("did you mean the fact `h`?", msg)

    # --- steps -------------------------------------------------------------------------

    def test_statement_left_out_of_a_tactic_step(self) -> None:
        for reason in ("auto", "by(linarith, h)"):
            msg = self.fails("x <= y", f"    k = {reason}\n    return k\n")
            self.assertIn(f"`{reason}` proves a statement, but none is written here; write "
                          f"it: `k: <statement> = {reason}`", msg)

    def test_unpacking_something_that_is_no_conjunction(self) -> None:
        msg = self.fails("x <= y", "    a, b = h\n    return linarith\n")
        self.assertIn("this binds 2 names to the parts of a conjunction, but x < y has no parts",
                      msg)
        msg = self.fails("x <= y", "    a, b = auto\n    return linarith\n")
        self.assertIn("`a, b = h` takes a conjunction apart", msg)

    def test_unpacking_an_existential_points_at_choose(self) -> None:
        msg = self.fails("x <= y", "    ex: any(z == x for z in real) = by(witness=x)\n"
                                   "    a, b = ex\n    return linarith\n")
        self.assertIn("`a, b = choose(ex)` gives a value and the fact about it", msg)

    def test_a_name_about_a_chosen_value_ends_with_its_block(self) -> None:
        msg = self.fails("x <= y", "    ex: any(z == x for z in real) = by(witness=x)\n"
                                   "    if x < y:\n        z, hz = choose(ex)\n"
                                   "        a: z <= x = linarith(hz)\n"
                                   "        b: x <= y = linarith(h)\n    return a\n")
        self.assertIn("`a` is not in scope here: it is about `z`, which `choose` on line 6 "
                      "gives only for the rest of that block", msg)

    def test_a_name_that_means_different_things_in_the_branches(self) -> None:
        msg = self.fails("x <= y", "    if x <= 0:\n        a: x <= 0 = auto\n"
                                   "        b: x <= y = linarith(h)\n    else:\n"
                                   "        a: 0 < x = linarith\n"
                                   "        b: x <= y = linarith(h)\n    return a\n")
        self.assertIn("the branches of the `if` on line 4 bind it to different statements", msg)

    def test_unknown_names(self) -> None:
        self.assertIn("did you mean the fact `h`?", self.fails("x <= y", "    return h2\n"))
        self.assertIn("did you mean the tactic `linarith`",
                      self.fails("x <= y", "    return by(lineararith)\n"))
        msg = self.fails("x <= y", "    return L.real_lt_imp_lee(h)\n")
        self.assertIn("`L.real_lt_imp_lee`: no lemma `real_lt_imp_lee` in theory 'real'\n"
                      "  nearest lemmas: L.real_lt_imp_le", msg)

    def test_lemma_that_gives_another_statement(self) -> None:
        msg = self.fails("x <= y", "    b: x < y = L.conjD2(h)\n    return linarith\n",
                         head="def f(x: real, y: real):\n    given(h=(x < y) & (y < x))\n"
                              "    show({goal})\n")
        self.assertIn("conjD2 applied to the facts given does not state the claim\n"
                      "    claim: x < y\n    gives: y < x", msg)

    def test_unknown_keyword_of_by(self) -> None:
        msg = self.fails("x <= y", "    return by(linarith, foo=h)\n")
        self.assertIn("by() has no keyword `foo`", msg)

    def test_proof_ends_without_the_claim(self) -> None:
        msg = self.fails("x <= y", "    a: x <= x = auto\n")
        self.assertIn("the proof of f ends without showing its claim\n    claimed: x <= y\n"
                      "    shown:   x <= x", msg)
        self.assertNotIn("register_intro", msg)  # no introduction form concludes `x <= y`

    def test_fact_a_lemma_does_not_use_is_a_warning(self) -> None:
        head = "def f(x: real, y: real):\n    given(h=x < y, g=y < x)\n    show({goal})\n"
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            ct = compile_source(head.format(goal="x <= y")
                                + "    return by(L.real_lt_imp_le, h, g)\n",
                                filename="t.py", theory_name="real", namespace={})
        self.assertEqual(ct.status, "proved")  # accepted: an unused fact is not harmful
        msg = "real_lt_imp_le does not use this fact given to it, so it is ignored: y < x"
        self.assertEqual(ct.warnings, [(4, msg)])
        got = [w for w in caught if issubclass(w.category, PyProofWarning)]
        self.assertEqual([(w.filename, w.lineno, str(w.message)) for w in got], [("t.py", 4, msg)])

    def test_no_warning_when_every_fact_is_used(self) -> None:
        head = "def f(x: real, y: real):\n    given(h=(x < y) & (y < x))\n    show({goal})\n"
        with warnings.catch_warnings():
            warnings.simplefilter("error", PyProofWarning)
            ct = compile_source(head.format(goal="y < x") + "    return L.conjD2(h)\n",
                                filename="t.py", theory_name="real", namespace={})
        self.assertEqual(ct.warnings, [])

    # --- solvers -----------------------------------------------------------------------

    def test_auto_lists_each_solver_once_without_exception_names(self) -> None:
        msg = self.fails("x * x <= y * y", "    return auto\n")
        self.assertIn("    linarith: real_linarith: no linear proof of x * x <= y * y", msg)
        for noise in ("PyProofError", "LinarithException", "TacticException", "t.py:5: by("):
            self.assertNotIn(noise, msg)

    def test_linarith_lists_its_facts(self) -> None:
        msg = self.fails("y < x", "    return linarith\n")
        self.assertIn("facts given to linarith:\n    - x < y", msg)

    def test_ring_shows_both_normal_forms(self) -> None:
        msg = self.fails("(x + y) * (x + y) == x * x + y * y", "    return by(ring)\n")
        self.assertIn("the two sides are different polynomials\n    left:  ", msg)
        self.assertIn("\n    right: x * x + y * y", msg)


    # --- if/elif/else and self-calls ---------------------------------------------------

    def test_else_holding_an_if_is_not_an_elif(self) -> None:
        # Python's AST is the same for `elif` and `else:` + nested `if`; only the column
        # tells them apart, and the nested form is an ordinary if/else
        compile_source("def f(x: real, y: real):\n    show((x <= y) | (y < x))\n"
                       "    if x <= y:\n        return auto\n    else:\n"
                       "        if y < x:\n            return auto\n"
                       "        else:\n            return auto\n",
                       filename="t.py", theory_name="real", namespace={})

    def test_a_long_elif_without_else(self) -> None:
        msg = self.fails("x <= y", "    if x < 0:\n        a: x <= y = linarith\n"
                                   "    elif x == 0:\n        a: x <= y = linarith\n"
                                   "    elif 0 < x:\n        a: x <= y = linarith\n    return a\n")
        self.assertIn("an `if/elif` with 3 branches ends with `else:`", msg)

    def test_theorem_named_like_a_constant(self) -> None:
        msg = self.fails("abs(x) == abs(x)", "    k = abs(x)\n    return auto\n",
                         head="def abs(x: real):\n    show({goal})\n")
        self.assertIn("`abs` is also a constant of the theory: in a statement `abs(...)` "
                      "is the constant, but as a reason it is this theorem", msg)

if __name__ == "__main__":
    unittest.main()
