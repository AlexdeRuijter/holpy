"""Names bound by assignment (``given``, ``choose``, local values) and reasons that name
their facts (``linarith(h, near(n))``)."""

from __future__ import annotations

import shutil
import subprocess
import unittest

from holpy.pyproof import PyProofError, compile_source
from holpy.pyproof.library import has_limit
from holpy.pyproof.tests import pyproof_fixture_natural as fx
from holpy.syntax.settings import settings

HEAD = ("def t(a: real, b: real, c: real, f: Fn[nat, real]):\n"
        "    p, q, r = given(a <= b, b <= c, all(f(n) <= a for n in nat if 3 <= n))\n")


class NaturalTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def compile(self, body: str, head: str = HEAD, **kw):  # type: ignore[no-untyped-def]
        ct = compile_source(head + body, filename="t.py", theory_name="limits",
                            **{"namespace": {}, **kw})
        ct.check()
        self.assertEqual((ct.gaps, ct.oracles), ([], set()))
        return ct

    def fails(self, body: str, head: str = HEAD, **kw) -> str:  # type: ignore[no-untyped-def]
        with self.assertRaises(PyProofError) as cm:
            self.compile(body, head, **kw)
        self.assertNotIn("internal error", str(cm.exception))
        return str(cm.exception)

    def test_fixture_proofs_check(self) -> None:
        for name, prop in (
                ("limit_unique_n", "has_limit f x --> has_limit f y --> x = y"),
                ("limit_near_n", "has_limit f x --> 0 < e --> (?n. abs (f n - x) < e)"),
                ("double_n", "2 * n = n + n")):
            with self.subTest(name):
                self.assertEqual(str(getattr(fx, name).check().prop), prop)
                ct = getattr(fx, name).compile()
                self.assertEqual((ct.gaps, ct.oracles), ([], set()))

    @unittest.skipUnless(shutil.which("ruff"), "ruff is not installed")
    def test_fixture_has_no_undefined_names(self) -> None:
        got = subprocess.run(["ruff", "check", "--isolated", "--no-cache", "--select", "F",
                              fx.__file__], capture_output=True, text=True)
        self.assertEqual(got.returncode, 0, got.stdout + got.stderr)

    # --- given ---------------------------------------------------------------------------

    def test_given_by_assignment_states_what_the_keyword_form_states(self) -> None:
        new = self.compile("    show(a <= c)\n    return L.real_le_trans(p, q)\n")
        old = self.compile("    show(a <= c)\n    return L.real_le_trans(p, q)\n",
                           HEAD.replace("p, q, r = given(a", "given(p=a").replace(
                               "b <= c, all", "q=b <= c, r=all"))
        self.assertEqual(new.prop, old.prop)
        self.assertEqual(list(new.hyps), ["p", "q", "r"])

    def test_given_errors(self) -> None:
        head = "def t(a: real, b: real):\n"
        self.assertIn("this has 2 name(s) for 1 hypothesis",
                      self.fails("    h, k = given(a < b)\n    show(a <= b)\n    return auto\n", head))
        self.assertIn("two hypotheses are named `h`", self.fails(
            "    h, h = given(a < b, a < b)\n    show(a <= b)\n    return auto\n", head))
        self.assertIn("only allowed at the start", self.fails(
            "    show(a <= a)\n    h = given(a < b)\n    return auto\n", head))
        self.assertIn("only allowed at the start", self.fails(
            "    show(a <= a)\n    if a < b:\n        h = given(a < b)\n    return auto\n", head))

    # --- choose --------------------------------------------------------------------------

    def test_choose_errors(self) -> None:
        head = "def t(a: nat):\n    h = given(any(a < n for n in nat))\n    show(a <= a)\n"
        self.assertIn("choose gives two things", self.fails("    x, y, z = choose(h)\n    return auto\n", head))
        self.assertIn("`hh` is not a named fact", self.fails("    x, y = choose(hh)\n    return auto\n", head))
        self.compile("    x, y = choose(h)\n    return auto\n", head)

    # --- local values --------------------------------------------------------------------

    def test_local_value_is_an_abbreviation(self) -> None:
        ct = self.compile("    s = b + c\n    show(a + b <= s)\n    return linarith(p, q)\n")
        self.assertTrue(str(ct.prop).endswith("a + b <= b + c"), ct.prop)

    def test_local_function_with_two_parameters_and_annotation(self) -> None:
        ct = self.compile("    def gap(u: real, v): return abs(u - v) + a\n"
                          "    show(gap(b, c) == abs(b - c) + a)\n    return auto\n")
        self.assertTrue(str(ct.prop).endswith("abs (b - c) + a = abs (b - c) + a"), ct.prop)

    def test_a_named_statement_is_not_a_fact(self) -> None:
        msg = self.fails("    show(a <= c)\n    claim = a <= c\n    return by(claim)\n")
        self.assertIn("the reason `claim` is not a fact in scope; it reads as `a <= c`", msg)

    def test_a_local_name_never_captures_another_variable(self) -> None:
        # `s` is about the theorem's b; under `for b in real` it must not turn into the new b
        self.assertIn("`s` was defined with another `b`", self.fails(
            "    s = b + c\n    show(all(s <= b for b in real))\n    return auto\n"))
        self.assertIn("`s` was defined with another `b`", self.fails(
            "    show(a <= a)\n    s = b + a\n    for b in real:\n        k: s <= s = auto\n"
            "    return auto\n", "def t(a: real, b: real):\n"))

    def test_a_later_variable_hides_the_local_name(self) -> None:
        ct = self.compile("    s = b + c\n    show(all(s <= s + 1 for s in real))\n"
                          "    for s in real:\n        _: s <= s + 1 = linarith\n")
        self.assertIn("!s::real. s <= s + 1", str(ct.prop))

    def test_local_names_end_with_their_block(self) -> None:
        self.assertIn("'d' is neither a variable nor a constant", self.fails(
            "    show(a <= c)\n    if a < b:\n        d = b - a\n        k: d <= d = auto\n"
            "    m: d <= d = auto\n    return auto\n"))
        self.compile("    show(a <= c)\n    if a < b:\n        d = b - a\n        _: a <= c = "
                     "linarith(p, q)\n    else:\n        d = a - b\n        _: a <= c = "
                     "linarith(p, q)\n")

    def test_local_value_errors(self) -> None:
        self.assertIn("`a` is already a variable here", self.fails(
            "    show(a <= c)\n    a = b\n    return auto\n"))
        self.assertIn("`p` is already a fact here", self.fails(
            "    show(a <= c)\n    p = b\n    return auto\n"))
        self.assertIn("names a formula", self.fails(
            "    show(a <= c)\n    def g(x):\n        y = x\n        return y\n    return auto\n"))
        self.assertIn("`g` takes fewer arguments", self.fails(
            "    def g(x: real): return x + a\n    show(a <= c)\n    k: g(a, b) <= g(a) = auto\n"
            "    return auto\n"))
        self.assertIn("ends by naming a value", self.fails("    show(a <= c)\n    d = a\n"))

    # --- reasons -------------------------------------------------------------------------

    def test_reasons_name_their_facts(self) -> None:
        for reason in ("linarith(p, q)", "by(linarith(p, q))", "L.real_le_trans(p, q)",
                       "by(L.real_le_trans(p, q))"):
            with self.subTest(reason):
                self.compile(f"    show(a <= c)\n    return {reason}\n")
        self.compile("    show(a <= c)\n    assert a <= c, by(L.real_le_trans(p, q))\n")
        for reason in ("linarith(r(4), p)", "by(linarith, r(4), p)",
                       "linarith(L.real_le_trans(r(4), p))"):
            with self.subTest(reason):
                self.compile(f"    show(f(4) <= b)\n    return {reason}\n")

    def test_one_reason_per_link_when_reasons_take_facts(self) -> None:
        self.compile("    show(f(4) <= c)\n    k: f(4) <= a <= c = by(r(4), "
                     "L.real_le_trans(p, q))\n    return k\n")
        self.compile("    show(f(4) <= c)\n    assert f(4) <= a <= c, by(r(4), linarith(p, q))\n")

    def test_misspelt_fact_in_a_solver(self) -> None:
        msg = self.fails("    show(a <= c)\n    return linarith(p, qq)\n")
        self.assertIn("`qq` is neither a lemma", msg)
        self.assertIn("did you mean the fact `q`", msg)

    def test_linarith_contradiction(self) -> None:
        head = "def t(m: nat, n: nat, a: real, b: real):\n    h, k, l = given(m < n, n < m, a < b)\n"
        self.compile("    show(False)\n    return linarith(h, k)\n", head)
        self.assertIn("do not contradict each other", self.fails(
            "    show(False)\n    return linarith(h, l)\n", head))

    # --- chain ---------------------------------------------------------------------------

    def test_chain_pairs_each_step_with_its_reason(self) -> None:
        pairs = "(f(4) <= a, r(4)), (... == a + 0, L.real_add_rid), (... <= c, linarith(p, q))"
        for body in (f"k = chain({pairs})\n    return k", f"return chain({pairs})",
                     f"k: f(4) <= c = chain({pairs})\n    return k",
                     f"_ = chain({pairs})", f"return linarith(chain({pairs}))",
                     "return chain((f(4) <= a, r(4)), (a <= c, by(linarith, p, q)))",
                     "return chain((f(4) <= c, linarith(r(4), p, q)))"):
            with self.subTest(body):
                ct = self.compile(f"    show(f(4) <= c)\n    {body}\n")
                self.assertTrue(str(ct.prop).endswith("f 4 <= c"), ct.prop)

    def test_chain_proves_what_the_assert_chain_proves(self) -> None:
        new = self.compile("    show(f(4) <= b)\n    return chain((f(4) <= a, r(4)), (... <= b, p))\n")
        old = self.compile("    show(f(4) <= b)\n    assert f(4) <= a <= b, by(r(4), p)\n")
        self.assertEqual(new.pt.prop, old.pt.prop)

    def test_chain_errors(self) -> None:
        def msg(pairs: str) -> str:
            return self.fails(f"    show(a <= c)\n    return chain({pairs})\n")
        self.assertIn("this is the first step", msg("(... <= b, p), (... <= c, q)"))
        self.assertIn("continues from the right side of the step before, `b`",
                      msg("(a <= b, p), (a <= c, q)"))
        self.assertIn("each step of a chain is a pair", msg("(a <= b, p), (... <= c,)"))
        self.assertIn("each step of a chain is a pair", msg("a <= b, p"))
        self.assertIn("one comparison", msg("(a <= b <= c, p)"))
        self.assertIn("chain takes pairs", msg(""))

    def test_chain_error_points_at_the_failing_step(self) -> None:
        msg = self.fails("    show(a <= c)\n    return chain(\n        (a <= b, p),\n"
                         "        (... <= c, linarith(p)),\n    )\n")
        self.assertTrue(msg.startswith("t.py:6: "), msg)
        self.assertIn("failing link 2: `b <= c`", msg)

    # --- importable names ----------------------------------------------------------------

    def test_library_names(self) -> None:
        self.assertEqual(has_limit.name, "has_limit")
        head = "def t(f: Fn[nat, real], x: real):\n    h = given(has_limit(f, x))\n    show(has_limit(f, x))\n"
        self.compile("    return h\n", head, namespace={"has_limit": has_limit})
        self.assertIn("`has_limit` is imported as `lim`", self.fails(
            "    return h\n", head, namespace={"lim": has_limit}))


if __name__ == "__main__":
    unittest.main()
