"""Named imports (``by(hol_light(...))``): their own gap kind, listed per source."""

import json
import unittest

from holpy.pyproof import (PyProofError, check_module, compile_module, compile_source,
                                 register_import_source)
from holpy.pyproof.check import main
from holpy.pyproof.imports import IMPORT_SOURCES, import_of, library_imports
from holpy.pyproof.tests import pyproof_fixture_imports as fx


class ImportsTest(unittest.TestCase):
    def test_import_is_a_gap_of_its_own_kind(self) -> None:
        cm = compile_module(fx)
        ct = cm["complete"].result
        self.assertEqual([g.kind for g in ct.gaps], ["import"])
        info = ct.gaps[0].info
        self.assertEqual((info["source"], info["name"], info["file"]),
                         ("hol_light", "REAL_COMPLETE", "real.ml"))
        self.assertIs(info["verified"], False)
        self.assertEqual(info["certificate"], {"checked_commit": None, "script": None,
                                               "generated": None})
        self.assertEqual(ct.status, "conditional")  # never proved
        self.assertEqual(cm.report["plain_sorry"].status, "conditional")
        self.assertEqual(list(cm.report["plain_sorry"].groups), ["sorry"])

    def test_groups_are_per_source_direct_and_transitive(self) -> None:
        cm = compile_module(fx)
        g = cm.report["complete"].groups
        self.assertEqual(g["import:hol_light"][0]["name"], "REAL_COMPLETE")
        self.assertEqual(g["import:hol_light"][0]["where"], "gap")
        t = cm.report["uses_complete"].groups
        self.assertEqual(t["import:hol_light"][0]["through"], "complete")
        # a library statement recorded as imported is listed under its source, with its file
        lib = cm.report["uses_library"].groups["import:hol_light"]
        self.assertEqual((lib[0]["name"], lib[0]["file"], lib[0]["where"]),
                         ("sup_exists", "sets.ml", "library"))
        self.assertIn("sup_exists", str(cm.report))
        self.assertNotIn("unproved", cm.report["uses_library"].groups)

    def test_what_a_proved_citation_rests_on_is_not_lost(self) -> None:
        cm = compile_module(fx)
        top = cm.report["uses_uses_library"]
        self.assertEqual(top.status, "proved")  # nothing conditional in the module ...
        lib = top.groups["import:hol_light"]  # ... but the library statement below it is listed
        self.assertEqual((lib[0]["name"], lib[0]["through"]), ("sup_exists", "uses_library"))

    def test_lambda_witness_with_library_statement(self) -> None:
        cm = compile_module(fx)
        ct = cm["sup_vector"].result
        self.assertEqual((ct.status, ct.gaps), ("proved", []))
        with cm.active():
            self.assertEqual(ct.check().hyps, ())
        self.assertEqual([a["name"] for a in cm["sup_vector"].full["assumptions"]], ["has_sup_sup"])

    def test_saved_json_carries_the_groups(self) -> None:
        cm = compile_module(fx)
        data = json.loads(json.dumps(cm.export(allow_unproved=True)))
        item = next(i for i in data["content"] if i["name"] == "complete")
        self.assertNotIn("proof", item)  # written as a statement, like an axiom
        self.assertEqual(item["rests_on_sources"]["import:hol_light"][0]["verified"], False)

    def test_check_flags(self) -> None:
        self.assertTrue(any("import:hol_light" in p for p in check_module(fx, allow_unproved=True)))
        problems = check_module(fx, allow_import=("hol_light",))
        self.assertTrue(problems and all(p.startswith("plain_sorry") for p in problems))
        self.assertEqual(check_module(fx, allow_import=("hol_light",), allow_unproved=True), [])
        self.assertTrue(check_module(fx, allow_import=("hol_light",), allow_unproved=True,
                                     no_assumptions=True) == [])
        self.assertTrue(check_module(fx, allow_unproved=True, no_assumptions=True))
        self.assertEqual(main(["check", fx.__name__, "--allow-unproved",
                               "--allow-import", "hol_light"]), 0)
        self.assertEqual(main(["check", fx.__name__, "--allow-unproved"]), 1)

    def test_malformed_and_unknown_sources(self) -> None:
        bad = '''
def f(S: Set[real]):
    given(S == S)
    show(S == S)
    assert S == S, by(hol_light(S))
'''
        with self.assertRaises(PyProofError) as ctx:
            compile_source(bad, filename="t.py", theory_name="realset")
        self.assertIn("names one theorem", str(ctx.exception))
        register_import_source("lean_mathlib", "Lean 4 Mathlib")
        self.addCleanup(IMPORT_SOURCES.pop, "lean_mathlib")
        ok = bad.replace("hol_light(S)", 'lean_mathlib("Real.sSup_le")')
        ct = compile_source(ok, filename="t.py", theory_name="realset", keep_going=True)
        self.assertEqual(ct.gaps[0].info["source"], "lean_mathlib")

    def test_library_table(self) -> None:
        self.assertEqual(import_of("realset", "sup_exists")["file"], "sets.ml")
        self.assertEqual(import_of("real", "real_arch_simple")["source"], "hol_light")
        for key, rec in library_imports().items():
            self.assertIn(rec["source"], ("hol_light", "mathlib", "lean"), key)
            self.assertIn("name", rec, key)  # empty unless the library itself establishes it


if __name__ == "__main__":
    unittest.main()
