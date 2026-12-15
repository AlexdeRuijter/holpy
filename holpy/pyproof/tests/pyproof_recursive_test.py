"""Recursive definitions by ``match`` with a self-call on the pattern variable."""

import json
import unittest

from holpy.kernel import theory
from holpy.pyproof import compile_module, compile_source, recheck_theory
from holpy.pyproof.tests import pyproof_fixture_recursive as good
from holpy.pyproof.tests import pyproof_fixture_recursive_bad as bad
from holpy.pyproof.tests.pyproof_definitions_test import ModuleTestCase, refresh_paths


class RecursiveDefinitionTest(ModuleTestCase):
    def test_equations_are_one_per_constructor_and_citable(self) -> None:
        mod = compile_module(good, name="pp_rec")
        self.assertEqual([i.status for i in mod.items], ["defined", "proved", "proved"])
        with mod.active():
            self.assertEqual([str(e) for e in mod["funpow"].result.equations],
                             ["funpow f 0 x = x", "funpow f (Suc m) x = f (funpow f m x)"])
        self.assertEqual(set(mod.check()), {"funpow_zero", "funpow_add_one"})

    def test_saved_as_a_fun_item_and_rechecked(self) -> None:
        path = compile_module(good, name="pp_rec").save(self.dir.name)
        data = json.loads(path.read_text(encoding="utf-8"))
        item = data["content"][0]
        self.assertEqual((item["ty"], item["name"]), ("def.ind", "funpow"))
        self.assertEqual(len(item["rules"]), 2)
        refresh_paths()
        verdicts = recheck_theory("pp_rec")
        self.assertEqual({k: v.status for k, v in verdicts.items()},
                         {"funpow_zero": "checked", "funpow_add_one": "checked"})
        ct = compile_source(
            "def one(f: Fn[nat, nat], x: nat):\n    show(funpow(f, 0, x) == x)\n"
            "    assert funpow(f, 0, x) == x, by(L.funpow_def_1)\n",
            filename="t.py", theory_name="pp_rec")
        self.assertEqual(ct.status, "proved")
        self.assertTrue(theory.thy.has_theorem("funpow_def_2"))

    def test_other_recursion_is_refused_and_leaves_nothing_behind(self) -> None:
        mod = compile_module(bad, name="pp_bad")
        errors = {i.name: i.error for i in mod.items}
        self.assertIn("not primitive", errors["not_structural"])
        self.assertIn("not primitive", errors["whole_call"])
        self.assertIn("no case for Suc", errors["missing_case"])
        self.assertIn("used as a value", errors["as_value"])
        self.assertIn("neither a variable", errors["uses_subject"])
        self.assertIn("refers to itself", errors["outside_match"])
        self.assertEqual(mod["fine_after"].status, "defined")  # later items still compile
        with mod.active():
            self.assertEqual([str(e) for e in mod["fine_after"].result.equations],
                             ["fine_after 0 = 1", "fine_after (Suc m) = 2 * fine_after m"])
        with mod.active():
            self.assertFalse(theory.thy.has_term_sig("not_structural"))


if __name__ == "__main__":
    unittest.main()
