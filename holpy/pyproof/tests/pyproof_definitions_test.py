"""Definitions, compile_module, export to a HolPy theory file and the kernel re-check."""

from __future__ import annotations

import json
import os
import tempfile
import unittest
from unittest import mock

from holpy import _paths
from holpy.logic import basic
from holpy.pyproof import (PyProofError, compile_module, compile_source, item_of,
                                 recheck_theory, source_of)
from holpy.pyproof.tests import pyproof_fixture_bad as bad
from holpy.pyproof.tests import pyproof_fixture_defs as defs
from holpy.pyproof.tests import pyproof_fixture_gaps as gaps
from holpy.pyproof.tests import pyproof_fixture_small as small
from holpy.pyproof.tests import pyproof_fixture_sorts as sorts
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
        verdicts = recheck_theory("pp_defs")
        self.assertEqual({k: v.status for k, v in verdicts.items()},
                         {"double_zero": "checked", "double_is_twice": "checked",
                          "double_double": "checked"})
        # the verdict comes from the reloaded proof: no oracle, no trusted macro anywhere
        self.assertFalse(any(v.trusted for v in verdicts.values()), verdicts)

    def test_recheck_rejects_a_proof_that_still_has_a_hypothesis(self) -> None:
        path = compile_module(defs, name="pp_defs").save(self.dir.name)
        data = json.loads(path.read_text(encoding="utf-8"))
        # "n = 0 ⊢ n = 0" has the stated proposition, but it does not prove it
        data["content"].append({
            "ty": "thm", "name": "all_zero", "vars": {"n": "nat"}, "prop": "n = 0",
            "num_gaps": 0, "steps": [],
            "proof": [{"id": "0", "rule": "assume", "args": "n = 0", "prevs": [], "th": ""}]})
        path.write_text(json.dumps(data), encoding="utf-8")
        refresh_paths()
        with self.assertRaisesRegex(PyProofError, "all_zero"):
            recheck_theory("pp_defs")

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
        self.assertIn("a recursive definition is a `match`", mod["loop"].error)
        self.assertIn("return annotation", mod["no_result"].error)
        self.assertIn("single `return", mod["two_statements"].error)

    def test_library_name_clash_is_an_error_not_a_shadow(self) -> None:
        mod = compile_module(bad, name="pp_bad")
        self.assertIn("already has a theorem of this name", mod["mult_comm"].error)
        self.assertEqual(mod["fine"].status, "unproved")  # the rest of the module still compiles
        with self.assertRaises(PyProofError) as cm:
            mod.export(allow_unproved=True)
        self.assertIn("mult_comm", str(cm.exception))

    def test_definition_with_sort_typed_parameter_and_result(self) -> None:
        mod = compile_module(sorts, name="pp_sorts")
        self.assertEqual([i.status for i in mod.items], ["defined", "proved"])
        with mod.active():
            self.assertEqual(str(mod["dup"].result.prop), "dup n xs = xs @ xs")
        self.assertEqual(mod.check()["dup_is_append"].status, "checked")
        mod.save(self.dir.name)
        refresh_paths()
        self.assertEqual(recheck_theory("pp_sorts")["dup_is_append"].status, "checked")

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
        self.assertEqual({k: v.status for k, v in recheck_theory("pp_gaps").items()},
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


class ProvenanceTest(ModuleTestCase):
    def test_source_survives_load_and_answers_both_ways(self) -> None:
        import inspect
        compile_module(defs, name="pp_defs").save(self.dir.name)
        refresh_paths()
        basic.load_theory("pp_defs")
        src = source_of("double_is_twice", theory="pp_defs")
        self.assertEqual(src["module"], defs.__name__)
        self.assertEqual(src["function"], "double_is_twice")
        lines = inspect.getsource(defs).splitlines()
        self.assertTrue(lines[src["line"] - 1].startswith("def double_is_twice"))
        self.assertEqual(source_of("double_def", theory="pp_defs")["function"], "double")
        self.assertEqual(item_of(defs.double_double, theory="pp_defs"), "double_double")
        self.assertEqual(item_of(defs.double, theory="pp_defs"), "double")
        with self.assertRaises(KeyError):
            source_of("no_such_item", theory="pp_defs")
        self.assertIsNone(source_of("mult_comm", theory="nat"))  # library: no provenance

    def test_statement_only_items_keep_their_source_too(self) -> None:
        compile_module(gaps, name="pp_gaps").save(self.dir.name, allow_unproved=True)
        refresh_paths()
        self.assertEqual(source_of("target_only", theory="pp_gaps")["function"], "target_only")

    def test_kernel_does_not_care_about_the_field(self) -> None:
        compile_module(defs, name="pp_defs").save(self.dir.name)
        refresh_paths()
        self.assertEqual({k: v.status for k, v in recheck_theory("pp_defs").items()},
                         {"double_zero": "checked", "double_is_twice": "checked",
                          "double_double": "checked"})
        items = basic.theory_cache["master"]["pp_defs"]["content"]
        self.assertTrue(all("source" in i.export_json() for i in items))


class VerdictTest(ModuleTestCase):
    """The trust verdict is computed from the exported, reloaded proof."""

    def test_oracle_and_trusted_macro_in_a_reloaded_proof_are_found(self) -> None:
        from holpy.pyproof.module import _verdict_of_proof
        mod = compile_module(small, name="pp_small")
        it = mod["plus_zero"]
        self.assertEqual(mod.check()["plus_zero"].trusted, False)
        z3_proof = [{"id": "0", "th": "⊢ n + 0 = n", "rule": "z3", "args": "n + 0 = n",
                     "prevs": []}]
        with mod.active():
            v = _verdict_of_proof("plus_zero", {"n": it.result.params[0].T}, z3_proof,
                                  it.result.prop)
        self.assertEqual((v.oracles, v.macros), (("z3",), ("z3",)))

    def test_check_fails_when_the_export_uses_an_undeclared_oracle(self) -> None:
        mod = compile_module(small, name="pp_small")
        mod["plus_zero"].full["proof"] = [
            {"id": "0", "th": "⊢ n + 0 = n", "rule": "z3", "args": "n + 0 = n", "prevs": []}]
        with self.assertRaises(PyProofError) as cm:
            mod.check()
        self.assertIn("declares none", str(cm.exception))


class InheritedTest(unittest.TestCase):
    """A checked proof still rests on what the library theorems it cites rest on."""

    def test_unproved_and_oracle_backed_library_theorems_are_listed(self) -> None:
        from holpy.pyproof import inherited
        from holpy.pyproof.inherited import inherited_of
        from holpy.pyproof.module import Verdict
        basic.load_theory("real")
        # no library proof has an oracle step, so one is given to sqrt_unique here
        self.assertNotIn("sqrt_unique", {d.name for d in inherited_of({"sqrt_unique"})})
        item, = (i for i in basic.theory_cache["master"]["real"]["content"]
                 if i.name == "sqrt_unique")
        step = {"id": "0", "rule": "real_norm", "args": "x + 0 = x", "prevs": [], "th": ""}
        with mock.patch.object(item, "proof", [step]), \
                mock.patch.dict(inherited._index_cache, clear=True):
            deps = {d.name: d for d in inherited_of({"real_le_max", "sqrt_unique", "conjI"})}
        # real_le_max is proved, from an ordered-field axiom stored without a proof
        self.assertNotIn("real_le_max", deps)
        self.assertEqual((deps["real_le_total"].status, deps["real_le_total"].via),
                         ("no proof", "real_le_max"))
        self.assertFalse(deps["real_le_total"].oracle)
        # cited directly and proved with real_norm
        self.assertEqual((deps["sqrt_unique"].status, deps["sqrt_unique"].via),
                         ("oracle: real_norm", "direct"))
        self.assertTrue(deps["sqrt_unique"].oracle)
        self.assertNotIn("conjI", deps)  # an axiom of the logic is not a gap
        v = Verdict("checked", inherited=tuple(deps.values()))
        self.assertFalse(v.trusted)
        self.assertFalse(v.self_contained)
        self.assertIn("sqrt_unique", [d.name for d in v.inherited_oracles])
        self.assertIn("[oracle] sqrt_unique (real): oracle: real_norm", v.describe())

    def test_a_proof_from_proved_theorems_only_is_self_contained(self) -> None:
        from holpy.pyproof.inherited import inherited_of
        from holpy.pyproof.module import Verdict
        basic.load_theory("logic")
        self.assertEqual(inherited_of({"de_morgan_thm1", "conj_true_left", "imp_disj_eq"}), ())
        self.assertTrue(Verdict("checked").self_contained)
        self.assertIn("every library theorem it rests on is proved", Verdict("checked").describe())

    def test_a_type_definition_rests_on_its_witness(self) -> None:
        from holpy.kernel import theory
        from holpy.pyproof.inherited import inherited_of
        from holpy.server import items
        basic.load_theory("nat")
        content = []
        for data in ({"ty": "thm", "name": "small_ex", "vars": {}, "prop": "?n::nat. n <= 2"},
                     {"ty": "type.def", "name": "small", "args": [], "rep_type": "nat",
                      "pred": "%n::nat. n <= 2", "witness": "small_ex",
                      "abs": "Abs_small", "rep": "Rep_small"}):
            item = items.parse_item(data)
            self.assertIsNone(item.error)
            theory.thy.unchecked_extend(item.get_extension())
            content.append(item)
        with mock.patch.dict(basic.theory_cache, {"typedef": {"small": {"content": content}}}):
            for axiom in ("small_abs_rep", "small_rep_abs"):
                with self.subTest(axiom):
                    found, = inherited_of({axiom}, username="typedef")
                    self.assertEqual((found.name, found.status, found.via),
                                     ("small_ex", "no proof", axiom))


class MisstatementTest(ModuleTestCase):
    """A proved theorem must say what the source says (statement round trip) and a changed
    source must not stay proved (mutations)."""

    def test_every_fixture_statement_survives_print_and_parse(self) -> None:
        from holpy.kernel.proofterm import ProofTerm  # noqa: F401
        from holpy.logic import context
        from holpy.syntax import parser
        from holpy.pyproof.tests import pyproof_module_test as module_test
        checked = 0
        for fixture in (defs, gaps, small, module_test):
            mod = compile_module(fixture, name="pp_rt")
            with mod.active():
                for it in mod.items:
                    if it.kind != "thm":
                        continue
                    stmt = it.statement
                    with context.fresh_context(vars=stmt["vars"]):
                        parsed = parser.parse_term(stmt["prop"])
                    self.assertEqual(parsed, it.result.prop, it.name)
                    checked += 1
        self.assertGreaterEqual(checked, 15)

    HEAD = "def f(n: nat):\n"

    def status(self, body: str, theory: str = "nat", head: str = "def f(n: nat):\n") -> str:
        try:
            ct = compile_source(head + body, filename="m.py", theory_name=theory,
                                keep_going=True)
        except PyProofError:
            return "error"
        return ct.status

    def test_chain_error_names_the_failing_link_and_what_was_tried(self) -> None:
        ct = compile_source(self.HEAD + "    show(n + 0 + 0 == n)\n"
                            "    assert n + 0 + 0 == n + 0 == n, by(L.add_0_right, L.mult_1_right)\n",
                            filename="m.py", theory_name="nat", keep_going=True)
        msg = ct.gaps[0].message
        self.assertIn("failing link 2", msg)
        self.assertIn("by(L.mult_1_right)", msg)

    def test_control_is_proved(self) -> None:
        self.assertEqual(self.status(
            "    show(n * 1 + 0 == n)\n"
            "    assert n * 1 + 0 == n * 1 == n, by(L.add_0_right, L.mult_1_right)\n"), "proved")

    def test_mutating_a_lemma_name_is_not_proved(self) -> None:
        for lemma in ("L.mult_1_left", "L.add_comm", "L.add_0_right_typo"):
            body = ("    show(n * 1 + 0 == n)\n"
                    f"    assert n * 1 + 0 == n * 1 == n, by({lemma}, L.mult_1_right)\n")
            self.assertNotEqual(self.status(body), "proved", lemma)

    def test_mutating_a_term_is_not_proved(self) -> None:
        for claim in ("n * 1 + 1 == n", "n * 1 + 0 == n + 1", "n * 2 + 0 == n"):
            body = (f"    show({claim})\n"
                    f"    assert {claim.split('==')[0]}== n * 1 == n, "
                    "by(L.add_0_right, L.mult_1_right)\n")
            self.assertNotEqual(self.status(body), "proved", claim)

    def test_mutating_a_hypothesis_is_not_proved(self) -> None:
        head = "def f(A: bool, B: bool):\n"
        ok = ("    given(A | B, ~A)\n    show(B)\n    if A:\n        assert B, by(L.negE_gen)\n"
              "    if B:\n        assert B\n    assert B, by(L.disjE)\n")
        self.assertEqual(self.status(ok, "logic_base", head), "proved")
        for body in (ok.replace("given(A | B, ~A)", "given(A | B)"),      # dropped
                     ok.replace("given(A | B, ~A)", "given(A | B, A)"),    # changed
                     ok.replace("show(B)", "show(A)")):                     # wrong conclusion
            self.assertNotEqual(self.status(body, "logic_base", head), "proved", body)


if __name__ == "__main__":
    unittest.main()
