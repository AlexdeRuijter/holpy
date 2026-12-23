"""The HolPy side of the Lean route. Lean itself is not needed, except for the last class."""

import copy
import json
import os
import tempfile
import unittest
from pathlib import Path
from dataclasses import replace
from types import SimpleNamespace

from holpy.certificates import lean
from holpy.certificates import lean_build as build
from holpy.kernel import theory
from holpy.kernel.term import And, Const, Eq, Var
from holpy.kernel.type import BoolType, RealType, TConst, TFun, TVar
from holpy.logic import basic
from holpy.pyproof import trust
from holpy.pyproof.inherited import inherited_of
from holpy.server import items as server_items
from holpy.syntax.settings import global_setting


class LeanTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items = lean.library_items("probability")
        cls.props = {i.name: i.prop for i in cls.items if i.name in ("fekete", "borel_cantelli")}
        cls.accepted = lean.load_accepted()
        cls.data = json.loads(lean.CONSTANTS_PATH.read_text("utf-8"))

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

    def test_library_certificates_are_current(self):
        certified = json.loads(lean.CERTIFIED_PATH.read_text("utf-8"))
        self.assertEqual(build.mathlib_commit(), certified["mathlib"])
        self.assertEqual(set(build.imported()), set(certified["certified"]))
        for key, record in build.imported().items():
            before = theory.thy
            self.assertEqual(("verified", ""), lean.recheck(key, record["source"]))
            self.assertIs(before, theory.thy)
            other = "mathlib" if record["source"] == "lean" else "lean"
            self.assertEqual("stale", lean.recheck(key, other)[0])
        self.assertEqual("unverified", lean.recheck("real.real_add_comm", "lean")[0])

    def test_a_certificate_goes_stale(self):
        prop, needs, accepted = lean.statement("probability.fekete")
        now = lean.certificate_hash(prop, needs, accepted, "lean", "commit")
        fewer = dict(list(needs.items())[1:])
        entry = accepted.entry(next(c for c in prop.get_consts() if c.name == "seq_lim"))
        entries = tuple(replace(e, definition="other") if e == entry else e
                        for e in accepted.entries)
        for changed in ((Eq(prop, prop), needs, accepted, "lean", "commit"),
                        (prop, fewer, accepted, "lean", "commit"),
                        (prop, needs, replace(accepted, entries=entries), "lean", "commit"),
                        (prop, needs, accepted, "mathlib", "commit"),
                        (prop, needs, accepted, "lean", "another")):
            self.assertNotEqual(now, lean.certificate_hash(*changed))

    def test_the_label_says_whose_proof_it_is(self):
        for source, ours, cites, good in (
                ("mathlib", False, ["T"], True), ("mathlib", True, ["T"], False),
                ("mathlib", False, [], False), ("lean", True, ["T"], True),
                ("lean", False, ["T"], False), ("lean", True, ["U"], False)):
            self.assertEqual(good, build.from_source(
                {"source": source, "name": "T"}, {"ours": ours, "cites": cites}))

    def test_reports_name_the_source(self):
        basic.load_theory("probability")
        groups = trust.groups_of([], inherited_of(["fekete"]))
        self.assertEqual(["import:lean"], list(groups))
        self.assertTrue(groups["import:lean"][0]["verified"])

    def test_obligations_follow_definitions(self):
        found = self.obligations(self.props["fekete"])
        for name in ("seq_lim_def", "real_divide_def", "real_inv_0", "nat_one_def",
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
        for t in (Const("countable", TFun(T, BoolType))(Var("s", T)),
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
        accepted = lean.Accepted(self.accepted.entries + (entry,), self.accepted.logic,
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
            build.script({"fekete": (self.props["fekete"], "by simp")})

    def report(self, name="fekete"):
        """An honest report about one statement, with what it needs."""
        props = {name: self.props[name]}
        needs = {name: self.obligations(props[name])}
        proved = {name: props[name], **{build.obligation_key(o): p for o, p in needs[name].items()}}
        return ({"proved": {k: {"text": lean.expected_text(p)} for k, p in proved.items()},
                 "failed": {}, "read": [[e.lean, e.definition] for e in self.accepted.entries]},
                props, needs, self.accepted)

    def test_judge(self):
        name = "fekete"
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
