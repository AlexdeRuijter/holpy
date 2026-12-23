"""The HolPy side of the Lean route. Lean itself is not needed, except for the last class."""

import os
import subprocess
import unittest
from types import SimpleNamespace

from holpy.certificates import lean
from holpy.kernel.term import And, Const, Eq, Var
from holpy.kernel.type import BoolType, RealType, TConst, TFun, TVar
from holpy.logic import basic
from holpy.server import items as server_items


class LeanTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items, cls.props = lean.load_prototype()

    @classmethod
    def tearDownClass(cls):
        basic.load_theory("logic_base")

    def test_every_obligation_has_a_named_proof(self):
        lean.prototype_entries()  # raises otherwise

    def test_obligations_follow_definitions(self):
        found = lean.obligations(self.props["fekete"], self.items)
        for name in ("seq_lim_def", "real_divide_def", "real_inv_0", "nat_one_def",
                     "abs_def.real", "classical", "extension", "sup_conj"):
            self.assertIn(name, found)

    def test_a_theorem_named_like_a_definition_changes_nothing(self):
        decoy = server_items.parse_item({
            "ty": "thm", "name": "conj_def", "vars": {"A": "bool", "B": "bool"},
            "prop": "(A & B) <--> (A & B)"})
        prop = And(Var("A", BoolType), Var("B", BoolType))
        found = lean.obligations(prop, self.items + [decoy])
        self.assertEqual(lean.obligations(prop, self.items), found)
        self.assertLessEqual({"conjI", "conjD1", "conjD2"}, set(found))

    def test_constants_without_meaning_are_refused(self):
        T = TConst("set", RealType)
        for t in (Const("countable", TFun(T, BoolType))(Var("s", T)),
                  Const("mystery", RealType)):
            with self.assertRaises(lean.LeanError):
                lean.obligations(t, self.items)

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
            with self.subTest(prop), self.assertRaisesRegex(lean.LeanError, "open type"):
                lean.obligations(item.prop, self.items)

    def test_overloading_behind_another_definition_is_refused(self):
        T = TVar("a")
        double = Const("dbl", TFun(T, T, T))
        x, y = Var("x", T), Var("y", T)
        plus = Const("plus", TFun(T, T, T))
        items = [SimpleNamespace(
            ty="def", name=name, type=TFun(T, T, T), error=None,
            get_extension=lambda name=name, prop=prop: [
                SimpleNamespace(name=name + "_def", is_theorem=lambda: True,
                                th=SimpleNamespace(prop=prop))])
            for name, prop in (
                ("dbl", Eq(double(x, y), plus(x, y))),
                ("quad", Eq(Const("quad", TFun(T, T, T))(x, y), double(double(x, y), y))))]
        r = Var("r", RealType)
        used = Const("quad", TFun(RealType, RealType, RealType))(r, r)
        with self.assertRaisesRegex(lean.LeanError, "open type"):
            lean.obligations(Eq(used, r), self.items + items)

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
            lean.lean_statement(Eq(sqrt, sqrt))

    def test_only_names_reach_the_script(self):
        with self.assertRaises(ValueError):
            lean.script({"fekete": (self.props["fekete"], "by simp")})

    def report(self, name="pow_eventually_lt"):
        """An honest report about one statement, with what it needs."""
        props = {name: self.props[name]}
        needs = {name: lean.obligations(props[name], self.items)}
        proved = {name: props[name], **{lean.obligation_key(o): p for o, p in needs[name].items()}}
        return ({"proved": {k: {"text": lean.expected_text(p)} for k, p in proved.items()},
                 "failed": {}}, props, needs)

    def test_judge(self):
        name = "pow_eventually_lt"
        report, props, needs = self.report()
        self.assertEqual({name: "ok"}, lean.judge(report, props, needs))
        for key in (name, "obligation.real_inv_0"):
            report, props, needs = self.report()
            report["proved"][key]["text"] += " "
            self.assertNotEqual("ok", lean.judge(report, props, needs)[name])
            del report["proved"][key]
            self.assertNotEqual("ok", lean.judge(report, props, needs)[name])
        report, props, needs = self.report()
        report["failed"]["other"] = "rests on sorryAx"
        self.assertNotEqual("ok", lean.judge(report, props, needs)[name])

    def test_only_a_finished_audit_counts(self):
        good = 'noise\n{"proved":{},"failed":{}}\n'
        lean.read_audit(good, 0)
        for out, code in ((good, 1), (good, 2), (good + "crash\n", 0), ("", 0), ("{}", 0),
                          ('{"proved":{},"failed":{"a":"b"}}', 0)):
            with self.assertRaises(lean.LeanError):
                lean.read_audit(out, code)


@unittest.skipUnless(os.environ.get("HOLPY_LEAN"), "set HOLPY_LEAN=1 after `lake build`")
class AttackTest(unittest.TestCase):
    """False certificates written in Lean. One audit at a time: each needs 12 GB."""

    def audit(self, module):
        return subprocess.run(["lake", "env", "lean", "--run", "Audit.lean", module],
                              cwd=lean.LEAN_DIR, capture_output=True, text=True)

    def refused(self, module):
        run = self.audit(module)
        report = lean.read_audit(run.stdout, run.returncode)
        self.assertEqual({}, report["proved"])
        source = (lean.LEAN_DIR / (module.replace(".", "/") + ".lean")).read_text("utf-8")
        self.assertEqual(source.count("theorem Cert.") + source.count("axiom Cert."),
                         len(report["failed"]))
        return report["failed"]

    def test_false_certificates_are_refused(self):
        failed = self.refused("HolPy.Attacks")
        # refused for the reason each was written for, not by accident
        for key, reason in (("specialised", "both as one constant"), ("instances", "Inhabited"),
                            ("two_readings", "two readings"), ("universe_level", "universe"),
                            ("type_by_type_general", "read type by type"),
                            ("name_with_brackets", "unusual"), ("hidden_type", "hidden")):
            self.assertIn(reason, failed[key])

    def test_false_logic_is_refused(self):
        for reason in self.refused("HolPy.AttackLogic").values():
            self.assertIn("not Lean's own", reason)

    def test_proofs_the_kernel_did_not_check_are_refused(self):
        run = self.audit("HolPy.AttackKernel")
        self.assertIn("declaration type mismatch", run.stderr + run.stdout)
        with self.assertRaises(lean.LeanError):
            lean.read_audit(run.stdout, run.returncode)


if __name__ == "__main__":
    unittest.main()
