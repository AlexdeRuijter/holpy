"""The HolPy side of the Lean route. Lean itself is not needed, except for the last class."""

import copy
import json
import os
import tempfile
import unittest
from pathlib import Path
from dataclasses import replace
from types import SimpleNamespace
from unittest import mock

from holpy.certificates import lean
from holpy.certificates import lean_build as build
from holpy.kernel import theory
from holpy.kernel.term import And, Const, Eq, Var
from holpy.kernel.type import BoolType, RealType, TConst, TFun, TVar
from holpy.logic import basic
from holpy.pyproof import imports, inherited, trust
from holpy.pyproof.inherited import inherited_of
from holpy.server import items as server_items
from holpy.syntax.settings import global_setting


KEY = "probability.submartingale_convergence"
RECORD = {"source": "lean", "name": "MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd",
          "file": "certificates/lean/HolPy/Probability.lean"}


class LibraryTest(unittest.TestCase):
    """What the library itself records. It may import nothing from Lean."""

    def test_library_certificates_are_current(self):
        certified = json.loads(lean.CERTIFIED_PATH.read_text("utf-8"))
        self.assertEqual(build.mathlib_commit(), certified["mathlib"])
        self.assertEqual(set(build.imported()), set(certified["certified"]))
        for key, record in build.imported().items():
            self.assertEqual(("verified", ""), lean.recheck(key, record))


class LeanTest(unittest.TestCase):
    """The route on one example: ``submartingale_convergence`` as if it were still imported from
    Lean. The library proves it, so its proof, its record and its certificate are set here."""

    @classmethod
    def import_from_lean(cls):
        item, = (i for i in cls.items if i.ty == "thm" and i.name == "submartingale_convergence")
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        certificates = Path(folder.name, "lean_certificates.json")
        commit = build.mathlib_commit()
        certificates.write_text(json.dumps({"mathlib": commit, "certified": {
            KEY: lean.certificate_hash(*lean.statement(KEY), RECORD, commit)}}), "utf-8")
        for patch in (mock.patch.object(item, "proof", None),
                      mock.patch.object(lean, "CERTIFIED_PATH", certificates),
                      mock.patch.object(imports, "_cache", imports.library_imports() | {KEY: RECORD}),
                      # both remember what they read from the library
                      mock.patch.object(inherited, "_index_cache", {}),
                      mock.patch.object(trust, "_LEAN", {})):
            patch.start()
            cls.addClassCleanup(patch.stop)

    @classmethod
    def setUpClass(cls):
        cls.items = lean.library_items("probability")
        cls.import_from_lean()
        cls.props = {i.name: i.prop for i in cls.items if i.name == "submartingale_convergence"}
        cls.accepted = lean.load_accepted()
        cls.data = json.loads(lean.CONSTANTS_PATH.read_text("utf-8"))

    def setUp(self):
        # Every test starts in `probability`, whatever theory the test before it left in force.
        basic.load_theory("probability")

    @classmethod
    def tearDownClass(cls):
        basic.load_theory("logic_base")

    def obligations(self, prop, items=None, accepted=None):
        return lean.obligations(prop, items or self.items, accepted or self.accepted)

    def test_every_obligation_has_a_named_proof(self):
        proofs = json.loads((build.LEAN_DIR / "proofs.json").read_text("utf-8"))
        for key in build.imported():
            self.assertIn(key, proofs)
            self.assertLessEqual(set(lean.statement(key)[1]), set(proofs))

    def test_a_certificate_is_of_one_statement_and_source(self):
        self.assertIn(KEY, build.imported())
        before = theory.thy
        self.assertEqual(("verified", ""), lean.recheck(KEY, RECORD))
        self.assertIs(before, theory.thy)
        for other in ({"source": "mathlib"}, {"name": "add_comm"}):
            self.assertEqual("stale", lean.recheck(KEY, RECORD | other)[0])
        self.assertEqual("unverified", lean.recheck("real.real_add_comm", RECORD)[0])

    def test_a_certificate_goes_stale(self):
        prop, needs, accepted = lean.statement("probability.submartingale_convergence")
        record = {"source": "lean", "name": "T"}
        now = lean.certificate_hash(prop, needs, accepted, record, "commit")
        fewer = dict(list(needs.items())[1:])
        entry = accepted.entry(next(c for c in prop.get_consts() if c.name == "submartingale"))
        entries = tuple(replace(e, definition="other") if e == entry else e
                        for e in accepted.entries)
        for changed in ((Eq(prop, prop), needs, accepted, record, "commit"),
                        (prop, fewer, accepted, record, "commit"),
                        (prop, needs, replace(accepted, entries=entries), record, "commit"),
                        (prop, needs, accepted, record | {"source": "mathlib"}, "commit"),
                        (prop, needs, accepted, record, "another")):
            self.assertNotEqual(now, lean.certificate_hash(*changed))

    def test_the_label_says_whose_proof_it_is(self):
        for source, ours, theorem, cites, good in (
                ("mathlib", False, "T", [], True), ("mathlib", True, "T", ["T"], False),
                ("mathlib", False, "", [], False), ("lean", True, "L", ["T"], True),
                ("lean", False, "T", [], False), ("lean", True, "L", ["U"], False)):
            self.assertEqual(good, build.from_source(
                {"source": source, "name": "T"}, {"ours": ours, "is": theorem, "cites": cites}))

    def test_reports_name_the_source(self):
        basic.load_theory("probability")
        groups = trust.groups_of([], inherited_of(["submartingale_convergence"]))
        self.assertEqual(["import:lean"], list(groups))
        self.assertTrue(groups["import:lean"][0]["verified"])
        self.assertIn("our Lean proof, which mentions MeasureTheory.Submartingale.exists_ae_tendsto_of_bdd",
                      trust.describe(groups)[0])

    def test_a_type_is_what_was_read(self):
        x = Var("f", TFun(TConst("nat"), RealType))
        found = self.obligations(Eq(x, x))  # real occurs only as a type
        self.assertLessEqual({"real_add_comm", "sup_conj", "nat_induct"}, set(found))
        for ty, constrs in (("type.ax", {}), ("type.ind", {"constrs": [
                {"name": "ra", "args": [], "type": "real"},
                {"name": "rb", "args": [], "type": "real"}]})):
            with theory.fresh_theory():
                theory.thy = basic.load_theory("set") or theory.thy
                fake = server_items.parse_item({"ty": ty, "name": "real", "args": []} | constrs)
                items = lean.library_items("set") + [fake]
                with self.assertRaises(lean.LeanError):
                    self.obligations(Eq(x, x), items)
        basic.load_theory("probability")
        with self.assertRaisesRegex(lean.LeanError, "declared 2 times"):
            lean.type_meaning("nat", self.items + [i for i in self.items if i.name == "nat"])
        z = Var("z", TConst("int"))
        with self.assertRaisesRegex(lean.LeanError, "type int is not on the list"):
            self.obligations(Eq(z, z))

    def test_another_theorem_of_the_same_name_changes_no_report(self):
        cache = basic.theory_cache["master"]
        for prop, proof in (("true", [{"rule": "theorem"}]), ("false", [])):
            basic.load_theory("logic")
            other = self.parse(ty="thm", name="submartingale_convergence", vars={}, prop=prop)
            other.proof = proof
            for order in (lambda c: {"other": other_theory, **c},
                          lambda c: {**c, "other": other_theory}):
                other_theory = {"content": [other], "imports": [], "timestamp": 0}
                basic.load_theory("probability")
                basic.theory_cache["master"] = order(cache)
                try:
                    found, = inherited_of(["submartingale_convergence"])
                    self.assertEqual(("probability", "lean"), (found.theory, found.source))
                    basic.load_theory("realset")
                    theory.thy.unchecked_extend(other.get_extension())
                    self.assertEqual("", "".join(i.source for i in inherited_of(["submartingale_convergence"])))
                finally:
                    basic.theory_cache["master"] = cache

    def test_equal_text_about_other_constants_is_not_the_import(self):
        """Another theory defines ``submartingale`` differently and states ``submartingale_convergence`` word for word."""
        cache = basic.theory_cache["master"]
        with theory.fresh_theory():
            basic.load_theory("realset")
            content = []
            for data in (
                    {"ty": "def", "name": "seq_lim", "type": "(nat => real) => real => bool",
                     "prop": "seq_lim u l <--> false"},
                    {"ty": "def", "name": "has_expect",
                     "type": "'a set set => ('a set => real) => ('a => real) => real => bool",
                     "prop": "has_expect M P X m <--> true"},
                    {"ty": "def", "name": "submartingale",
                     "type": "'a set set => ('a set => real) => (nat => 'a set set) => "
                             "(nat => 'a => real) => bool",
                     "prop": "submartingale M P F X <--> true"},
                    {"ty": "thm", "name": "submartingale_convergence",
                     "vars": {"M": "'a set set", "P": "'a set => real", "F": "nat => 'a set set",
                              "X": "nat => 'a => real", "b": "real"},
                     "prop": "submartingale M P F X --> "
                             "(!n. !p. has_expect M P (%w. abs (X n w)) p --> p <= b) --> "
                             "P {w. ?l. seq_lim (%n. X n w) l} = 1"},
                    {"ty": "thm", "name": "expect", "vars": {}, "prop": "nonsense"}):
                item = server_items.parse_item(data)
                content.append(item)
                if item.error is None:
                    theory.thy.unchecked_extend(item.get_extension())
            fake = theory.thy
            other = {"content": content, "imports": ["realset"], "timestamp": 0}
            for order in ({"other": other, **cache}, {**cache, "other": other}):
                basic.theory_cache["master"] = order
                try:
                    theory.thy = fake
                    found, = inherited_of(["submartingale_convergence"])
                    self.assertEqual(("other", ""), (found.theory, found.source))
                    basic.load_theory("probability")
                    found, = inherited_of(["submartingale_convergence"])
                    self.assertEqual(("probability", "lean"), (found.theory, found.source))
                    self.assertEqual((), inherited_of(["expect"]))
                finally:
                    basic.theory_cache["master"] = cache

    def test_a_changed_library_file_is_checked_again(self):
        with tempfile.TemporaryDirectory() as d:
            data = json.loads(Path(basic.user_file("probability")).read_text("utf-8"))
            for item in data["content"]:
                if item["name"] == "submartingale_convergence":
                    item["prop"] = "b = 0"
            Path(d, "probability.json").write_text(json.dumps(data), "utf-8")
            self.assertEqual("verified", trust.certificate_status("probability", "submartingale_convergence", "lean")[0])
            with mock.patch.dict(basic.theory_cache, clear=True), mock.patch.object(
                    basic, "user_file", lambda n, *a, f=basic.user_file:
                    str(Path(d, "probability.json")) if n == "probability" else f(n, *a)):
                self.assertEqual("stale", trust.certificate_status("probability", "submartingale_convergence", "lean")[0])
        basic.load_theory("probability")

    def test_obligations_follow_definitions(self):
        found = self.obligations(self.props["submartingale_convergence"])
        for name in ("prob_space_def", "seq_lim_def", "real_inv_0", "nat_one_def",
                     "abs_def.real", "classical", "extension", "sup_conj"):
            self.assertIn(name, found)

    def test_a_theorem_named_like_a_definition_changes_nothing(self):
        decoy = server_items.parse_item({
            "ty": "thm", "name": "conj_def", "vars": {"A": "bool", "B": "bool"},
            "prop": "(A & B) <--> (A & B)"})
        prop = And(Var("A", BoolType), Var("B", BoolType))
        found = self.obligations(prop, self.items + [decoy])
        self.assertEqual(self.obligations(prop), found)
        self.assertLessEqual({"conjI", "conjD1", "conjD2"}, set(found))

    def test_constants_without_meaning_are_refused(self):
        T = TConst("set", RealType)
        for t in (Const("real_compact", TFun(T, BoolType))(Var("s", T)),
                  Const("mystery", RealType)):
            with self.assertRaisesRegex(lean.LeanError, "nothing in HolPy says"):
                lean.meaning(t.head, self.items)
            with self.assertRaisesRegex(lean.LeanError, "not on the list"):
                self.obligations(t)

    def test_the_list_shows_what_is_compared(self):
        items = {n: p for e in self.accepted.entries
                 for n, p in lean.meaning(e.const, self.items).items()}
        items.update(lean.logic_axioms(self.items))
        with global_setting(unicode=True):  # the list must not depend on it
            shown = {n: build.shown(lean.closed(p)) for n, p in items.items()}
            types = [build.shown(e.const.T) for e in self.accepted.entries]
        self.assertEqual(
            shown, {n: s["says"] for n, s in self.data["statements"].items()})
        self.assertEqual(types, [entry["type"] for entry in self.data["constants"]])

    def test_only_listed_constants_are_accepted(self):
        x = Var("x", RealType)
        for prop in (Eq(Const("max", TFun(RealType, RealType, RealType))(x, x), x),
                     Eq(Const("minus", TFun(*[TConst("nat")] * 3)), Const("m", TConst("nat")))):
            with self.assertRaisesRegex(lean.LeanError, "not on the list"):
                self.obligations(prop)

    def test_an_entry_goes_stale_with_the_library(self):
        axiom = self.parse(ty="thm.ax", name="more", vars={"A": "bool"}, prop="~A <--> A")
        with self.assertRaisesRegex(lean.LeanError, "HolPy.neg was read with other obligations"):
            self.obligations(Const("neg", TFun(BoolType, BoolType)), self.items + [axiom])
        silent = [i for i in self.items if i.name != "negI"]
        with self.assertRaisesRegex(lean.LeanError, "negI"):
            self.obligations(Const("neg", TFun(BoolType, BoolType)), silent)
        data = copy.deepcopy(self.data)
        data["statements"]["negI"]["sha256"] = data["statements"]["negE"]["sha256"]
        with self.assertRaisesRegex(lean.LeanError, "negI.* not the statement read"):
            self.obligations(Const("neg", TFun(BoolType, BoolType)),
                             accepted=lean.parse_accepted(data))

    def test_two_entries_for_one_constant_are_refused(self):
        for change in ({"type": "bool => bool"}, {"constant": "other"}):
            data = copy.deepcopy(self.data)
            double = next(d for d in data["constants"] if d["constant"] == "Some") | change
            if "type" in change:
                double |= {"type": "(nat => bool) => nat", "lean": "HolPy.Some.nat"}
            data["constants"].append(double)
            with self.assertRaisesRegex(lean.LeanError, "two entries"):
                lean.parse_accepted(data)

    def test_general_definitions_are_taken_at_the_type_used(self):
        T = TConst("nat")
        for name in ("max", "min", "greater"):
            c = Const(name, TFun(T, T, T if name != "greater" else BoolType))
            for prop in lean.meaning(c, self.items).values():
                self.assertNotIn("(V ", lean.expected_text(prop))

    def test_every_part_of_the_type_used_reaches_the_obligation(self):
        a, b, n = TVar("a"), TVar("b"), TConst("nat")
        T = TFun(a, b, TVar("c"), BoolType)
        item = server_items.parse_item({
            "ty": "def", "name": "trip", "type": "'a => 'b => 'c => bool",
            "prop": "trip x y n <--> n <= n"})
        self.assertIsNone(item.error)
        used = Const("trip", TFun(b, TConst("set", a), n, BoolType))
        self.assertNotEqual(T, used.T)
        prop, = lean.meaning(used, self.items + [item]).values()
        self.assertEqual({used}, {c for c in prop.get_consts() if c.name == "trip"})

    def test_axioms_at_another_type_are_obligations(self):
        pick = Const("pick", TFun(TVar("a"), BoolType))
        at_nat = SimpleNamespace(
            ty="thm.ax", name="pick_nat", error=None,
            prop=Const("pick", TFun(TConst("nat"), BoolType))(Var("x", TConst("nat"))))
        self.assertIn("pick_nat", lean.meaning(pick, self.items + [at_nat]))

    def parse(self, **data):
        item = server_items.parse_item(data)
        self.assertIsNone(item.error)
        return item

    def test_overloaded_constants_at_an_open_type_are_refused(self):
        # at 'a nothing would ask for the axioms of the reals, though 'a can become real
        for name, prop in (("x", "x + y + z = z --> x + z = z"), ("x", "x * y = x * z"),
                           ("x", "x <= y"), ("x", "max x y = x"), ("x", "-x = x"),
                           ("n", "(of_nat n :: 'a) = x")):
            variables = {"x": "'a", "y": "'a", "z": "'a", "n": "nat"}
            item = self.parse(ty="thm", name="open", vars=variables, prop=prop)
            with self.subTest(prop), self.assertRaisesRegex(lean.LeanError, "not on the list"):
                self.obligations(item.prop)
            overloaded = [c for c in item.prop.get_consts()
                          if c.name in ("plus", "times", "less_eq", "uminus", "of_nat")]
            for c in overloaded:  # and it cannot be put on the list
                with self.subTest(prop), self.assertRaisesRegex(lean.LeanError, "open type"):
                    lean.meaning(c, self.items)

    def test_overloading_behind_another_definition_is_refused(self):
        T = TVar("a")
        binary = TFun(T, T, T)
        double, x, y = Const("dbl", binary), Var("x", T), Var("y", T)
        prop = Eq(double(x, y), Const("plus", binary)(x, y))
        item = SimpleNamespace(
            ty="def", name="dbl", type=binary, error=None, get_extension=lambda: [
                SimpleNamespace(name="dbl_def", is_theorem=lambda: True,
                                th=SimpleNamespace(prop=prop))])
        entry = lean.Entry(double, "HolPy.dbl", "", frozenset({"dbl_def"}))
        statements = {"dbl_def": lean.canon.statement_hash(lean.closed(prop))}
        accepted = lean.Accepted(self.accepted.entries + (entry,), self.accepted.types, self.accepted.logic,
                                 self.accepted.statements | statements)
        used = Const("dbl", TFun(RealType, RealType, RealType))
        with self.assertRaisesRegex(lean.LeanError, "plus .* not on the list"):
            self.obligations(used, self.items + [item], accepted)

    def test_an_axiom_cannot_take_the_place_of_a_definition(self):
        axiom = self.parse(ty="thm.ax", name="max_def.nat", vars={"x": "nat"},
                           prop="max x x = x")
        T = TConst("nat")
        for items in (self.items + [axiom], [axiom] + self.items):
            with self.assertRaisesRegex(lean.LeanError, "two different"):
                lean.meaning(Const("max", TFun(T, T, T)), items)

    def test_constant_outside_vocabulary_is_refused(self):
        sqrt = Const("sqrt", TFun(RealType, RealType))(Var("x", RealType))
        with self.assertRaises(lean.LeanError):
            build.lean_statement(Eq(sqrt, sqrt))

    def test_only_names_reach_the_script(self):
        with self.assertRaises(ValueError):
            build.script({"submartingale_convergence": (self.props["submartingale_convergence"], "by simp")})

    def report(self, name="submartingale_convergence"):
        """An honest report about one statement, with what it needs."""
        props = {name: self.props[name]}
        needs = {name: self.obligations(props[name])}
        proved = {name: props[name], **{build.obligation_key(o): p for o, p in needs[name].items()}}
        return ({"proved": {k: {"text": lean.expected_text(p)} for k, p in proved.items()},
                 "failed": {}, "read": [[e.lean, e.definition] for e in self.accepted.entries]},
                props, needs, self.accepted)

    def test_judge(self):
        name = "submartingale_convergence"
        report, *rest = self.report()
        self.assertEqual({name: "ok"}, build.judge(report, *rest))
        for key in (name, "obligation.real_inv_0"):
            report, *rest = self.report()
            report["proved"][key]["text"] += " "
            self.assertNotEqual("ok", build.judge(report, *rest)[name])
            del report["proved"][key]
            self.assertNotEqual("ok", build.judge(report, *rest)[name])
        report, *rest = self.report()
        report["failed"]["other"] = "rests on sorryAx"
        self.assertNotEqual("ok", build.judge(report, *rest)[name])
        for reading in (["HolPy.plus.real", "another"], ["HolPy.extra", "Nat := 0"]):
            report, *rest = self.report()
            report["read"].append(reading)
            self.assertIn("not the accepted definitions", build.judge(report, *rest)[name])

    def test_only_compiled_proofs_reach_the_audit(self):
        with tempfile.TemporaryDirectory() as d:
            made = Path(d, "HolPy")
            made.mkdir()
            for name in ("Bridge.olean", "librt.so.1", "lean"):
                (made / name).touch()
            build.copy_proofs(made, Path(d, "copy"))
            self.assertEqual(["Bridge.olean"], [f.name for f in Path(d, "copy").iterdir()])
            (made / "Link.olean").symlink_to(made / "lean")
            with self.assertRaises(lean.LeanError):
                build.copy_proofs(made, Path(d, "again"))

    def test_only_a_finished_audit_counts(self):
        good = 'noise\n{"proved":{},"failed":{},"read":[]}\n'
        build.read_audit(good, 0)
        for out, code in ((good, 1), (good, 2), (good + "crash\n", 0), ("", 0), ("{}", 0),
                          ('{"proved":{},"failed":{"a":"b"},"read":[]}', 0),
                          ('{"proved":{},"failed":{}}', 0)):
            with self.assertRaises(lean.LeanError):
                build.read_audit(out, code)


@unittest.skipUnless(os.environ.get("HOLPY_LEAN"), "set HOLPY_LEAN=1 after `lake build`")
class AttackTest(unittest.TestCase):
    """False certificates written in Lean. One audit at a time: each needs 12 GB."""

    def refused(self, module):
        run = build.run_audit(module)
        report = build.read_audit(run.stdout, run.returncode)
        self.assertEqual({}, report["proved"])
        source = (build.LEAN_DIR / (module.replace(".", "/") + ".lean")).read_text("utf-8")
        self.assertEqual(source.count("theorem Cert.") + source.count("axiom Cert."),
                         len(report["failed"]))
        return report["failed"]

    def test_false_certificates_are_refused(self):
        failed = self.refused("HolPy.Attacks")
        # refused for the reason each was written for, not by accident
        for key, reason in (("specialised", "both as one constant"), ("instances", "Inhabited"),
                            ("two_readings", "two readings"), ("universe_level", "universe"),
                            ("type_by_type_general", "read type by type"),
                            ("name_with_brackets", "unusual"), ("hidden_type", "hidden"),
                            ("through_ours", "not Mathlib's"), ("opaque_constant", "not a definition")):
            self.assertIn(reason, failed[key])

    def test_programs_left_by_the_build_are_not_run(self):
        out = build.LEAN_DIR / ".lake" / "build"
        planted = [out / "bin" / "lean", out / "lib" / "librt.so.1",
                   out / "lib" / "lean" / "Lean.olean"]
        made = [f.parent for f in planted if not f.parent.exists()]
        for d in made:
            d.mkdir()
        try:
            for f in planted:
                with f.open("x") as file:  # never over a file that is there
                    file.write("#!/bin/sh\necho planted\n")
                f.chmod(0o755)
            run = build.run_audit("HolPy.AttackKernel")
        finally:
            for f in planted:
                f.unlink(missing_ok=True)
            for d in made:
                d.rmdir()
        self.assertNotIn("planted", run.stdout)
        self.assertIn("declaration type mismatch", run.stderr + run.stdout)

    def test_false_logic_is_refused(self):
        for reason in self.refused("HolPy.AttackLogic").values():
            self.assertIn("not Lean's own", reason)

    def test_proofs_the_kernel_did_not_check_are_refused(self):
        run = build.run_audit("HolPy.AttackKernel")
        self.assertIn("declaration type mismatch", run.stderr + run.stdout)
        with self.assertRaises(lean.LeanError):
            build.read_audit(run.stdout, run.returncode)


if __name__ == "__main__":
    unittest.main()
