"""Import certificates: canonical hash, HOL Light reading, recheck, manifest.

Only the last class needs HOL Light (``HOLLIGHT_DIR``); the others use the output of a real
run stored in ``certificates/hol_light/run_output.txt`` of the repository.
"""

from __future__ import annotations

import json
import unittest

from holpy.certificates import build, canon, hol_light, native, record, runner
from holpy.kernel import term as T
from holpy.kernel.type import NatType, RealType
from holpy.logic import basic
from holpy.syntax import settings

RUN = build.RUN_OUTPUT_PATH.read_text(encoding="utf-8")
#: the stored output of every session, by context
RUNS = {ctx: build.run_output_path(ctx).read_text(encoding="utf-8") for ctx in runner.CONTEXTS}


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
        t = hol_light.translate(prop("realset.has_sup_approach_conj"), self.cmap)
        self.assertEqual(
            hol_light.syntax(t),
            "(!c:real. (!l:real. (!s:(real->bool). (((s has_sup l) /\\ (c < l)) ==> "
            "(?x:real. ((x IN s) /\\ (c < x)))))))")

    def test_every_translation_is_what_hol_light_printed_back(self):
        results: dict = {}
        for out in RUNS.values():
            results.update(runner.parse_output(out))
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
            hol_light.translate(T.Const("no_such_constant", NatType), self.cmap)

    def test_numerals_are_read_as_hol_light_writes_them(self):
        from holpy.syntax import parser
        basic.load_theory("real")
        two = hol_light.raw(hol_light.translate(parser.parse_term("(2::real) = 2"), self.cmap))
        bits = "(A (C NUMERAL (T fun (T num) (T num))) (A (C BIT0 (T fun (T num) (T num))) " \
               "(A (C BIT1 (T fun (T num) (T num))) (C _0 (T num)))))"
        self.assertIn("(A (C real_of_num (T fun (T num) (T real))) " + bits + ")", two)
        self.assertEqual(hol_light.syntax(hol_light.translate(parser.parse_term("(5::nat) = 5"),
                                                              self.cmap)), "(5 = 5)")

    def test_set_builder_is_read_as_hol_light_parses_it(self):
        t = hol_light.translate(prop("misc.from_def"), self.cmap)
        self.assertIn("(C GSPEC ", hol_light.raw(t))
        self.assertIn("{m:num | (n <= m)}", hol_light.syntax(t))

    def test_statements_about_analysis_are_proved_in_the_analysis_session(self):
        self.assertEqual(self.cmap.context(prop("real.real_le_lt")), "core")
        self.assertEqual(self.cmap.context(prop("realanalysis.reallim_def")), "analysis")

    def test_a_statement_goes_to_the_largest_session_its_constants_ask_for(self):
        # gamma_def mentions reallim and sequentially (analysis) next to gamma itself
        self.assertEqual(self.cmap.context(prop("realgamma.gamma_def")), "gamma")
        self.assertEqual(self.cmap.context(prop("transcendentals.real_exp_0")), "analysis")
        self.assertEqual(list(runner.CONTEXTS), list(hol_light.CONTEXT_ORDER))
        for small, large in zip(hol_light.CONTEXT_ORDER, hol_light.CONTEXT_ORDER[1:]):
            self.assertLessEqual(set(runner.CONTEXTS[small]), set(runner.CONTEXTS[large]))

    def test_exp_sin_cos_and_pi_are_tied_by_facts_holpy_proves(self):
        # HOL Light defines them through complex functions, so the definitions cannot be
        # compared; each obligation is a proved HolPy theorem, and the uniqueness theorems
        # say that those facts leave no other function
        for name, facts in (("exp", {"has_real_derivative_exp", "real_exp_0"}),
                            ("sin", {"has_real_derivative_sin", "has_real_derivative_cos",
                                     "real_sin_0", "real_cos_0"}),
                            ("pi", {"pi_works"})):
            entry = self.cmap.generic[name]
            self.assertEqual({o.split(".")[1] for o in entry["obligations"]}, facts)
        self.assertEqual(self.cmap.generic["cos"]["obligations"],
                         self.cmap.generic["sin"]["obligations"])
        path = hol_light.MAP_PATH.parents[1] / "transcendentals.json"
        content = json.loads(path.read_text(encoding="utf-8"))["content"]
        items = {i["name"]: i for i in content if i["ty"] == "thm"}
        for name in ("has_real_derivative_exp", "real_exp_0", "has_real_derivative_sin",
                     "has_real_derivative_cos", "real_sin_0", "real_cos_0", "pi_works",
                     "exp_unique_derivative", "sin_cos_unique_derivative", "pi_unique"):
            self.assertTrue(items[name].get("proof"), name)
            self.assertEqual(items[name].get("num_gaps"), 0, name)
        # no import of the theory that proves them mentions one of the four constants, so
        # none of these proofs can rest on a statement that the tie supports
        imports = json.loads(build.IMPORTS_PATH.read_text(encoding="utf-8"))
        using = [k for k in imports if not k.startswith("_")
                 and any(c.name in ("exp", "sin", "cos", "pi") for c in prop(k).get_consts())]
        self.assertTrue(using)
        for key in using:
            self.assertEqual(key.split(".", 1)[0], "realgamma", key)

    def test_obligations_of_a_statement(self):
        self.assertIn("realset.sup_def", self.cmap.obligations(prop("realset.sup_conj")))
        self.assertEqual(self.cmap.obligations(prop("real.real_add_comm")), [])


class TacticTest(unittest.TestCase):
    """A table entry can only name HOL Light theorems; there is no free tactic text."""

    def test_the_two_kinds(self):
        self.assertEqual(hol_light.tactic("REAL_LE_REFL"),
                         "REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC REAL_LE_REFL")
        self.assertEqual(hol_light.tactic(follows=["FINITE_CASES"]), "MESON_TAC[FINITE_CASES]")
        self.assertEqual(hol_light.tactic(follows=[]), "MESON_TAC[]")

    def test_one_kind_at_a_time(self):
        for args in ({}, {"name": "SUP", "follows": ["INF"]}):
            with self.subTest(args=args), self.assertRaises(ValueError):
                hol_light.tactic(**args)

    def test_anything_but_a_theorem_name_is_refused(self):
        for bad in ("SUP THEN CHEAT_TAC", "new_axiom X", "mk_thm([],X)", 'X"; print "CERT a OK',
                    "`x = y`", "X];; let y = [Y"):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    hol_light.tactic(bad)
                with self.assertRaises(ValueError):
                    hol_light.tactic(follows=["SUP", bad])

    def test_key_is_checked(self):
        with self.assertRaises(ValueError):
            hol_light.script_line('a" `T` x;; cert_run "b', prop("real.real_le_refl"),
                                  hol_light.ConstMap(), "REAL_LE_REFL")

    def test_no_import_needs_more_than_its_theorem(self):
        imports = json.loads(build.IMPORTS_PATH.read_text(encoding="utf-8"))
        for key, e in imports.items():
            if not key.startswith("_"):
                self.assertTrue(e["name"], key)
                self.assertNotIn("from", e)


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
        self.certified = record.load_certified()

    def status(self, key, lookup=build.library_lookup, certified=None, cmap=None):
        return record.recheck(key, lookup, self.certified if certified is None else certified,
                              cmap or self.cmap)

    def test_every_library_import_is_verified(self):
        imports = json.loads(build.IMPORTS_PATH.read_text(encoding="utf-8"))
        keys = [k for k, e in imports.items()
                if not k.startswith("_") and e["source"] == "hol_light"]
        self.assertEqual(len(keys), 157)
        memo: dict = {}
        for key in keys:
            with self.subTest(key=key):
                self.assertEqual(record.recheck(key, build.library_lookup, self.certified,
                                                self.cmap, memo), ("verified", ""))

    def test_proved_obligations_do_not_rest_on_what_they_support(self):
        """``real_negligible`` and ``Union`` are tied to HOL Light by a theorem instead of their
        definition. That is evidence only if HolPy proves the theorem without an import that
        mentions the constant: it has a complete proof and is stored before all of them (a
        proof can cite only what is stored earlier or in an imported theory)."""
        imports = json.loads(build.IMPORTS_PATH.read_text(encoding="utf-8"))
        for const, theory, obligation in (
                ("real_negligible", "realintegral", "real_negligible_measure_0"),
                ("Union", "set", "member_Union")):
            with self.subTest(constant=const):
                self.assertEqual(self.cmap.generic[const]["obligations"],
                                 [f"{theory}.{obligation}"])
                path = hol_light.MAP_PATH.parents[1] / f"{theory}.json"
                items = json.loads(path.read_text(encoding="utf-8"))["content"]
                names = [it.get("name") for it in items]
                at = names.index(obligation)
                self.assertTrue(items[at].get("proof"))
                self.assertEqual(items[at].get("num_gaps"), 0)
                using = [k for k in imports if not k.startswith("_")
                         and any(c.name == const for c in prop(k).get_consts())]
                self.assertTrue(using)
                for key in using:
                    thy, name = key.split(".", 1)
                    if thy == theory:
                        self.assertGreater(names.index(name), at, key)
                    else:
                        self.assertEqual(theory, "set")  # imported by every analysis theory

    def test_no_certificate(self):
        self.assertEqual(self.status("real.real_le_refl", certified={})[0], "unverified")

    def test_changed_statement_is_stale(self):
        other = prop("real.real_le_total")
        self.assertEqual(self.status("real.real_le_refl", lookup=lambda key: other)[0], "stale")

    def test_changed_map_is_stale(self):
        data = json.loads(hol_light.MAP_PATH.read_text(encoding="utf-8"))
        for e in data["constants"]:
            if e.get("const") == "real_le":
                e["const"] = "real_lt"
        self.assertEqual(self.status("real.real_le_refl", cmap=hol_light.ConstMap(data))[0],
                         "stale")

    def test_changed_definition_of_a_constant_makes_its_users_incomplete(self):
        # as if the definition of sup had been edited after the run
        other = prop("realset.inf_def")
        lookup = lambda key: other if key == "realset.sup_def" else build.library_lookup(key)  # noqa: E731
        status, why = self.status("realset.sup_conj", lookup=lookup)
        self.assertEqual(status, "incomplete")
        self.assertIn("realset.sup_def", why)
        self.assertEqual(self.status("realset.inf_conj", lookup=lookup), ("verified", ""))

    def test_missing_obligation_is_incomplete_also_through_another_obligation(self):
        certified = dict(self.certified)
        del certified["logic_base.The_def"]
        self.assertEqual(self.status("realset.sup_def", certified=certified)[0], "incomplete")
        status, why = self.status("realset.sup_conj", certified=certified)
        self.assertEqual((status, why), ("incomplete", "obligation logic_base.The_def: no certificate"))

    def test_what_an_install_carries_is_small(self):
        # one hash per certified statement (about 100 bytes each) and the map
        per_statement = record.CERTIFIED_PATH.stat().st_size / len(record.load_certified())
        self.assertLess(per_statement, 110)
        self.assertLess(hol_light.MAP_PATH.stat().st_size, 22_000)


class LibraryTest(unittest.TestCase):
    """The seven statements HolPy writes with chained premises are proved, in the library,
    from imports that are HOL Light's statements as they stand."""

    SEVEN = ("realset.sup", "realset.inf", "realset.inf_finite_lemma", "realset.inf_finite",
             "realset.has_inf_approach", "realset.has_sup_approach", "real.real_le_trans")

    def test_chained_forms_have_a_stored_proof_from_the_import(self):
        for key in self.SEVEN:
            thy_name, name = key.split(".")
            with open(hol_light.MAP_PATH.parents[1] / f"{thy_name}.json", encoding="utf-8") as f:
                items = {i.get("name"): i for i in json.load(f)["content"] if i["ty"] == "thm"}
            with self.subTest(key=key):
                self.assertEqual(items[name]["num_gaps"], 0)
                self.assertIn(name + "_conj", [ln["args"] for ln in items[name]["proof"]])
                self.assertNotIn("proof", items[name + "_conj"])
                self.assertNotIn(key, record.load_certified())
                self.assertIn(key + "_conj", record.load_certified())


class ManifestTest(unittest.TestCase):
    def test_stored_files_agree(self):
        self.assertEqual(build.check_manifest(), [])

    def test_script_is_what_the_generator_writes(self):
        lines = build.script_lines(hol_light.ConstMap())
        stored = [ln for ln in build.SCRIPT_PATH.read_text(encoding="utf-8").splitlines()
                  if ln.startswith("cert_run")]
        self.assertEqual(list(lines.values()), stored)
        records = json.loads(build.RECORDS_PATH.read_text(encoding="utf-8"))
        for key, line in lines.items():
            self.assertEqual(records[key]["script_sha256"], canon.sha256_text(line))

    def test_shipped_hashes_are_those_of_the_records(self):
        records = json.loads(build.RECORDS_PATH.read_text(encoding="utf-8"))
        certified = record.load_certified()
        self.assertEqual(sorted(records), sorted(certified))
        for key, rec in records.items():
            self.assertEqual(certified[key], canon.sha256_text(
                rec["statement_sha256"] + "\n" + rec["target_sha256"]))

    def test_pinned_commit(self):
        data = json.loads(record.CERTIFIED_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["tool"]["commit"], runner.PINNED_COMMIT)


class ReportTest(unittest.TestCase):
    """A pyproof report says per library import whether its certificate still holds."""

    def test_library_import_is_reported_as_verified(self):
        from holpy.pyproof import compile_module
        from holpy.pyproof.tests import pyproof_fixture_imports as fx
        cm = compile_module(fx)
        from holpy.pyproof import trust
        groups = cm.report["sup_vector"].groups
        entry = next(e for e in groups["import:hol_light"] if e["name"] == "has_sup_sup")
        self.assertEqual((entry["verified"], entry["certificate"], entry["ref"]),
                         (True, "verified", "HAS_SUP_SUP"))
        self.assertEqual(trust.describe(groups),
                         ["import:hol_light: has_sup_sup = HAS_SUP_SUP [verified] (realset)"])
        # a step imported inside a proof has no certificate yet and says so
        step = cm.report["complete"].groups["import:hol_light"][0]
        self.assertIs(step["verified"], False)


class NativeTest(unittest.TestCase):
    def test_units_are_cut_between_phrases(self):
        phrase = "let a =\n  1;;\n\n(* ------ *)\n(* text *)\n(* ------ *)\n\n"
        open_phrase = "let b =\n(* ------ *)\n  2;;\n\n"
        text = '#1 "f.ml"\n' + phrase * 3 + open_phrase * 3 + phrase
        units = native.split_units(text, limit=5)
        self.assertGreater(len(units), 2)
        for unit in units[:-1]:
            self.assertTrue(unit.rstrip().endswith(";;"))
        # nothing is lost, and every later unit starts with the line it was cut at
        lines = text.split("\n")
        joined: list[str] = units[0].rstrip("\n").split("\n")
        for unit in units[1:]:
            directive, _, rest = unit.partition("\n")
            number = int(directive.split()[0][1:])
            self.assertEqual(rest.split("\n")[0], lines[number])
            joined += rest.rstrip("\n").split("\n")
        self.assertEqual([x for x in joined if x], [x for x in lines if x])


@unittest.skipUnless(runner.hol_light_dir(), "needs HOLLIGHT_DIR (a built HOL Light checkout)")
class HolLightTest(unittest.TestCase):
    def test_run(self):
        lines = build.script_lines(hol_light.ConstMap())
        false = 'cert_run "t.false" `!x:real. x = &0` (fun () -> MESON_TAC[]);;'
        axiom = 'cert_run "t.axiom" `!x:real. x = &0` (fun () -> ACCEPT_TAC(new_axiom `!x:real. x = &0`));;'
        unparsed = 'cert_run "t.unparsed" `inv &0 = &0` (fun () -> ALL_TAC);;'
        good = [lines["real.real_le_trans_conj"], lines["logic_base.The_def"]]
        res = runner.run([good[0], false, unparsed, good[1], axiom, lines["real.real_le_refl"]],
                         runner.hol_light_dir())
        self.assertTrue(res["real.real_le_trans_conj"]["ok"] and res["logic_base.The_def"]["ok"])
        self.assertFalse(res["t.false"]["ok"])
        self.assertNotIn("t.unparsed", res)
        self.assertEqual(res["t.axiom"]["error"], "axioms-changed")
        # once an axiom was added nothing later in the session counts
        self.assertEqual(res["real.real_le_refl"]["error"], "axioms-changed")


if __name__ == "__main__":
    unittest.main()
