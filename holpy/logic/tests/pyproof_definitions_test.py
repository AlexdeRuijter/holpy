"""Definitions, compile_module, export to a HolPy theory file and the kernel re-check."""

from __future__ import annotations

import json
import os
import tempfile
import unittest
from unittest import mock

from holpy import _paths
from holpy.logic import basic
from holpy.logic.pyproof import PyProofError, compile_module, compile_source, recheck_theory
from holpy.logic.tests import pyproof_fixture_bad as bad
from holpy.logic.tests import pyproof_fixture_defs as defs
from holpy.logic.tests import pyproof_fixture_gaps as gaps
from holpy.syntax.settings import settings


def refresh_paths() -> None:
    for listener in list(_paths._path_listeners):
        listener()


class ModuleTestCase(unittest.TestCase):
    def setUp(self) -> None:
        settings.unicode = False
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        env = mock.patch.dict(os.environ, {"HOLPY_THEORY_PATH": self.dir.name})
        env.start()
        self.addCleanup(env.stop)
        self.addCleanup(refresh_paths)
        refresh_paths()
        basic.load_theory("nat")


class DefinitionTest(ModuleTestCase):
    def test_module_of_one_definition_and_three_theorems_round_trips(self) -> None:
        mod = compile_module(defs, name="pp_defs")
        self.assertEqual([i.status for i in mod.items],
                         ["defined", "proved", "proved", "proved"])
        self.assertEqual(sorted(mod["double_double"].result.cites), ["double_is_twice"])
        self.assertEqual(set(mod.check()), {"double_zero", "double_is_twice", "double_double"})
        path = mod.save(self.dir.name)
        data = json.loads(path.read_text(encoding="utf-8"))
        self.assertEqual(data["imports"], ["nat"])
        self.assertEqual([(i["ty"], i["name"]) for i in data["content"]],
                         [("def", "double"), ("thm", "double_zero"),
                          ("thm", "double_is_twice"), ("thm", "double_double")])
        refresh_paths()
        # load_theory trusts the file; recheck_theory has the kernel check every proof
        self.assertEqual(recheck_theory("pp_defs"),
                         {"double_zero": "checked", "double_is_twice": "checked",
                          "double_double": "checked"})

    def test_saved_names_are_citable_as_L_name_after_loading(self) -> None:
        compile_module(defs, name="pp_defs").save(self.dir.name)
        refresh_paths()
        ct = compile_source(
            "def quad(n: nat):\n    show(double(double(n)) == (n + n) + (n + n))\n"
            "    assert double(double(n)) == (n + n) + (n + n), by(L.double_double)\n",
            filename="t.py", theory_name="pp_defs")
        self.assertEqual(ct.status, "proved")
        ct.check()
        from holpy.kernel import theory  # the defining equation is there as name + _def
        self.assertTrue(theory.thy.has_theorem("double_def"))
        self.assertTrue(theory.thy.has_theorem("double_is_twice"))

    def test_exported_proofs_cite_earlier_items_by_name(self) -> None:
        data = compile_module(defs, name="pp_defs").export()
        proof = {i["name"]: i["proof"] for i in data["content"] if i["ty"] == "thm"}
        args = [step["args"] for step in proof["double_double"]]
        self.assertTrue(any(a.startswith("double_is_twice") for a in args), args)
        self.assertTrue(any(a.startswith("double_def") for a in args), args)

    def test_recursive_and_malformed_definitions_are_rejected_with_a_reason(self) -> None:
        mod = compile_module(bad, name="pp_bad")
        self.assertIn("refers to itself", mod["loop"].error)
        self.assertIn("recursive definitions are not supported", mod["loop"].error)
        self.assertIn("return annotation", mod["no_result"].error)
        self.assertIn("single `return", mod["two_statements"].error)

    def test_library_name_clash_is_an_error_not_a_shadow(self) -> None:
        mod = compile_module(bad, name="pp_bad")
        self.assertIn("already has a theorem of this name", mod["mult_comm"].error)
        self.assertEqual(mod["fine"].status, "unproved")  # the rest of the module still compiles
        with self.assertRaises(PyProofError) as cm:
            mod.export(allow_unproved=True)
        self.assertIn("mult_comm", str(cm.exception))

    def test_definition_outside_a_module_says_what_to_do(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            defs.double.compile()
        self.assertIn("compile_module", str(cm.exception))

    def test_session_does_not_leak_into_the_library(self) -> None:
        compile_module(defs, name="pp_defs")
        basic.load_theory("nat")
        from holpy.kernel import theory
        self.assertFalse(theory.thy.has_term_sig("double"))
        self.assertFalse(theory.thy.has_theorem("double_is_twice"))


class GapRulesTest(ModuleTestCase):
    def test_statuses_and_rests_on(self) -> None:
        mod = compile_module(gaps, name="pp_gaps")
        rep = {i.name: i.status for i in mod.report.items}
        self.assertEqual(rep, {"triple": "defined", "early_cites_late": "proved",
                               "late_proved": "proved", "target_only": "unproved",
                               "with_sorry": "conditional", "rests_only": "conditional"})
        self.assertEqual(mod.report["rests_only"].rests_on, ["target_only"])
        self.assertEqual(mod["rests_only"].result.gaps, [])  # conditional only through rests_on

    def test_export_refuses_unproved_items_and_names_them(self) -> None:
        mod = compile_module(gaps, name="pp_gaps")
        with self.assertRaises(PyProofError) as cm:
            mod.export()
        msg = str(cm.exception)
        for name in ("target_only", "with_sorry", "rests_only"):  # failed/sorry/unproved/rests
            self.assertIn(name, msg)
        self.assertNotIn("late_proved:", msg)
        self.assertIn("rests on target_only", msg)

    def test_with_the_flag_they_are_written_as_statements_without_proof(self) -> None:
        mod = compile_module(gaps, name="pp_gaps")
        mod.save(self.dir.name, allow_unproved=True)
        data = json.loads((self.dir_path() / "pp_gaps.json").read_text(encoding="utf-8"))
        by_name = {i["name"]: i for i in data["content"]}
        for name in ("target_only", "with_sorry", "rests_only"):
            self.assertNotIn("proof", by_name[name], name)
            self.assertNotIn("num_gaps", by_name[name], name)
        for name in ("early_cites_late", "late_proved"):
            self.assertEqual(by_name[name]["num_gaps"], 0)
            self.assertTrue(by_name[name]["proof"])
        refresh_paths()
        self.assertEqual(recheck_theory("pp_gaps"),
                         {"early_cites_late": "checked", "late_proved": "checked",
                          "target_only": "assumed", "with_sorry": "assumed",
                          "rests_only": "assumed"})

    def test_forward_citation_compiles_the_cited_item_first(self) -> None:
        mod = compile_module(gaps, name="pp_gaps")
        self.assertEqual(mod["early_cites_late"].result.cites, ["late_proved"])
        self.assertEqual(mod["early_cites_late"].status, "proved")

    def test_the_whole_module_checks_in_its_theory(self) -> None:
        mod = compile_module(gaps, name="pp_gaps")
        self.assertEqual(set(mod.check()),
                         {"early_cites_late", "late_proved", "target_only", "with_sorry",
                          "rests_only"})

    def dir_path(self):  # noqa: ANN201
        from pathlib import Path
        return Path(self.dir.name)


if __name__ == "__main__":
    unittest.main()
