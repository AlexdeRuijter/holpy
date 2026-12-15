"""Import certificates: canonical hash, HOL Light reading, recheck, manifest.

Only the last class needs HOL Light (``HOLLIGHT_DIR``); the others use the output of a real
run stored in ``data/hol_light_run.txt``.
"""

from __future__ import annotations

import copy
import json
import unittest
from pathlib import Path

from holpy.certificates import build, canon, hol_light, record, runner
from holpy.kernel import term as T
from holpy.kernel.type import NatType, RealType
from holpy.logic import basic
from holpy.syntax import settings

RUN = (Path(__file__).parent / "data" / "hol_light_run.txt").read_text(encoding="utf-8")


def setUpModule() -> None:
    basic.load_theory("realset")


def prop(key: str) -> T.Term:
    p = build.library_lookup(key)
    assert p is not None, key
    return p


class CanonTest(unittest.TestCase):
    def test_same_print_different_type_gives_different_hash(self):
        xr, xn = T.Var("x", RealType), T.Var("x", NatType)
        self.assertEqual((xr <= xr).print_basic(), (xn <= xn).print_basic())
        self.assertNotEqual(canon.statement_hash(xr <= xr), canon.statement_hash(xn <= xn))

    def test_bound_variable_names_do_not_matter(self):
        x, y = T.Var("x", RealType), T.Var("y", RealType)
        self.assertEqual(canon.statement_hash(T.Forall(x, x <= x)),
                         canon.statement_hash(T.Forall(y, y <= y)))

    def test_printer_settings_do_not_matter(self):
        p = prop("realset.has_sup_approach")
        plain = canon.term_text(p)
        with settings.global_setting(unicode=True):
            self.assertEqual(canon.term_text(p), plain)

    def test_schematic_and_ordinary_variables_hash_alike(self):
        from holpy.kernel import theory
        a = theory.thy.get_theorem("real_le_refl", svar=True).prop
        self.assertEqual(canon.statement_hash(a), canon.statement_hash(prop("real.real_le_refl")))

    def test_text_of_a_small_statement(self):
        self.assertEqual(
            canon.term_text(prop("real.real_le_refl")),
            "(A (A (C less_eq (T fun (T real) (T fun (T real) (T bool)))) (F x (T real))) (F x (T real)))")


class TranslationTest(unittest.TestCase):
    def setUp(self):
        self.cmap = hol_light.ConstMap()

    def test_readable_script_text(self):
        t = hol_light.translate(prop("realset.has_sup_approach"), self.cmap)
        self.assertEqual(
            hol_light.syntax(t),
            "(!c:real. (!l:real. (!s:(real->bool). ((s has_sup l) ==> ((c < l) ==> "
            "(?x:real. ((x IN s) /\\ (c < x))))))))")

    def test_every_translation_is_what_hol_light_printed_back(self):
        results = runner.parse_output(RUN)
        for key in build.entries():
            with self.subTest(key=key):
                self.assertTrue(results[key]["ok"])
                self.assertEqual(results[key]["raw"],
                                 hol_light.raw(hol_light.translate(prop(key), self.cmap)))

    def test_a_statement_read_at_another_type_is_not_the_expected_one(self):
        # what HOL Light prints for `!x:num. x <= x`: readable text alone would not tell
        at_num = ("(A (C ! (T fun (T fun (T num) (T bool)) (T bool))) (L (T num) (A (A (C <= "
                  "(T fun (T num) (T fun (T num) (T bool)))) (B 0)) (B 0))))")
        expected = hol_light.raw(hol_light.translate(prop("real.real_le_refl"), self.cmap))
        self.assertNotEqual(at_num, expected)
        self.assertIn("real_le", expected)

    def test_unmapped_constant_is_refused(self):
        with self.assertRaises(hol_light.TranslationError):
            hol_light.translate(T.Var("n", NatType) <= T.Var("n", NatType), self.cmap)

    def test_obligations_of_a_statement(self):
        self.assertIn("realset.sup_def", self.cmap.obligations(prop("realset.sup")))
        self.assertEqual(self.cmap.obligations(prop("real.real_add_comm")), [])


class TacticTest(unittest.TestCase):
    def test_fixed_bridges(self):
        self.assertEqual(hol_light.tactic("REAL_LE_REFL", "exact"),
                         "REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC REAL_LE_REFL")
        self.assertIn("IMP_IMP", hol_light.tactic("REAL_LE_TRANS", "curried"))

    def test_derived_must_cite_its_theorem(self):
        self.assertEqual(hol_light.tactic("SUP", "derived", "MESON_TAC[SUP]"), "MESON_TAC[SUP]")
        with self.assertRaises(ValueError):
            hol_light.tactic("SUP", "derived", "MESON_TAC[INF]")

    def test_tactics_that_could_do_more_than_prove_are_refused(self):
        for bad in ("ACCEPT_TAC(new_axiom X)", "ACCEPT_TAC(mk_thm([],X))", "CHEAT_TAC",
                    '(Printf.printf "CERT a OK"; ALL_TAC)', "MESON_TAC[`x = y`]",
                    "ALL_TAC);; let x = 1;;"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                hol_light.check_tactic(bad)

    def test_a_name_is_one_identifier(self):
        with self.assertRaises(ValueError):
            hol_light.tactic("SUP THEN CHEAT_TAC", "exact")
        with self.assertRaises(ValueError):
            hol_light.script_line('a" `T` x;; cert_run "b', prop("real.real_le_refl"),
                                  hol_light.ConstMap(), "REAL_LE_REFL", "exact")


class OutputTest(unittest.TestCase):
    def test_unfinished_run_is_refused(self):
        with self.assertRaises(runner.RunError):
            runner.parse_output(RUN.replace("CERT-END", ""))

    def test_extra_axiom_at_start_is_refused(self):
        with self.assertRaises(runner.RunError):
            runner.parse_output("CERT-AXIOM (C F (T bool))\n" + RUN)

    def test_failed_and_repeated_lines(self):
        extra = "CERT a.b FAIL Failure(x)\nCERT real.real_le_refl OK 0.0 (C T (T bool))\n"
        res = runner.parse_output(RUN.replace("CERT-END", extra + "CERT-END"))
        self.assertEqual(res["a.b"], {"ok": False, "error": "Failure(x)"})
        self.assertFalse(res["real.real_le_refl"]["ok"])


class RecheckTest(unittest.TestCase):
    def setUp(self):
        self.cmap = hol_light.ConstMap()
        self.records = record.load_records()

    def status(self, key, lookup=build.library_lookup, records=None, cmap=None):
        return record.recheck(key, lookup, self.records if records is None else records,
                              cmap or self.cmap)

    def test_every_library_import_is_verified(self):
        imports = json.loads(build.IMPORTS_PATH.read_text(encoding="utf-8"))
        keys = [k for k in imports if not k.startswith("_")]
        self.assertEqual(len(keys), 24)
        for key in keys:
            with self.subTest(key=key):
                self.assertTrue(imports[key]["name"] and imports[key]["bridge"] in record.BRIDGES)
                self.assertEqual(self.status(key), ("verified", ""))

    def test_no_record(self):
        self.assertEqual(self.status("real.real_le_refl", records={})[0], "unverified")

    def test_changed_statement_is_stale(self):
        other = prop("real.real_le_total")
        status, why = self.status("real.real_le_refl", lookup=lambda key: other)
        self.assertEqual(status, "stale")
        self.assertIn("statement changed", why)

    def test_changed_map_is_stale(self):
        data = json.loads(hol_light.MAP_PATH.read_text(encoding="utf-8"))
        for e in data["constants"]:
            if e.get("const") == "real_le":
                e["const"] = "real_lt"
        status, why = self.status("real.real_le_refl", cmap=hol_light.ConstMap(data))
        self.assertEqual(status, "stale")
        self.assertIn("map", why)

    def test_changed_definition_of_a_constant_makes_its_users_incomplete(self):
        # as if the definition of sup had been edited after the run
        other = prop("realset.inf_def")
        lookup = lambda key: other if key == "realset.sup_def" else build.library_lookup(key)
        status, why = self.status("realset.sup", lookup=lookup)
        self.assertEqual(status, "incomplete")
        self.assertIn("realset.sup_def", why)
        self.assertEqual(self.status("realset.inf", lookup=lookup), ("verified", ""))

    def test_missing_obligation_record_is_incomplete(self):
        records = copy.deepcopy(self.records)
        del records["logic_base.the_equality"]
        self.assertEqual(self.status("realset.sup_def", records=records)[0], "incomplete")


class ManifestTest(unittest.TestCase):
    def test_stored_files_agree(self):
        stored = json.loads(record.MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(record.check_manifest(stored), [])

    def test_script_is_what_the_generator_writes(self):
        lines = build.script_lines(hol_light.ConstMap())
        stored = [ln for ln in record.SCRIPT_PATH.read_text(encoding="utf-8").splitlines()
                  if ln.startswith("cert_run")]
        self.assertEqual(list(lines.values()), stored)
        records = record.load_records()
        for key, line in lines.items():
            self.assertEqual(records[key]["script_sha256"], canon.sha256_text(line))

    def test_edited_record_is_reported(self):
        stored = json.loads(record.MANIFEST_PATH.read_text(encoding="utf-8"))
        records = record.load_records()
        records["real.real_le_refl"]["name"] = "REAL_LE_TOTAL"
        self.assertEqual(record.check_manifest(stored, records=records),
                         ["real.real_le_refl: record changed"])


class ReportTest(unittest.TestCase):
    """A pyproof report says per library import whether its certificate still holds."""

    def test_library_import_is_reported_as_verified(self):
        from holpy.logic.pyproof import compile_module
        from holpy.logic.tests import pyproof_fixture_imports as fx
        cm = compile_module(fx)
        from holpy.logic.pyproof import trust
        groups = cm.report["sup_vector"].groups
        entry = next(e for e in groups["import:hol_light"] if e["name"] == "has_sup_sup")
        self.assertEqual((entry["verified"], entry["certificate"], entry["ref"]),
                         (True, "verified", "HAS_SUP_SUP"))
        self.assertEqual(trust.describe(groups),
                         ["import:hol_light: has_sup_sup = HAS_SUP_SUP [verified] (realset)"])
        # a step imported inside a proof has no certificate yet and says so
        step = cm.report["complete"].groups["import:hol_light"][0]
        self.assertIs(step["verified"], False)


@unittest.skipUnless(runner.hol_light_dir(), "needs HOLLIGHT_DIR (a built HOL Light checkout)")
class HolLightTest(unittest.TestCase):
    def test_run(self):
        lines = build.script_lines(hol_light.ConstMap())
        false = 'cert_run "t.false" `!x:real. x = &0` (fun () -> MESON_TAC[]);;'
        axiom = 'cert_run "t.axiom" `!x:real. x = &0` (fun () -> ACCEPT_TAC(new_axiom `!x:real. x = &0`));;'
        unparsed = 'cert_run "t.unparsed" `inv &0 = &0` (fun () -> ALL_TAC);;'
        good = [lines["real.real_le_trans"], lines["logic_base.the_equality"]]
        res = runner.run([good[0], false, unparsed, good[1], axiom, lines["real.real_le_refl"]],
                         runner.hol_light_dir())
        self.assertTrue(res["real.real_le_trans"]["ok"] and res["logic_base.the_equality"]["ok"])
        self.assertFalse(res["t.false"]["ok"])
        self.assertNotIn("t.unparsed", res)
        self.assertEqual(res["t.axiom"]["error"], "axioms-changed")
        # once an axiom was added nothing later in the session counts
        self.assertEqual(res["real.real_le_refl"]["error"], "axioms-changed")


if __name__ == "__main__":
    unittest.main()
