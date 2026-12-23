"""The HolPy side of the Lean route. Lean itself is not needed, except for the last class."""

import os
import subprocess
import unittest

from holpy.certificates import lean
from holpy.kernel.term import And, Const, Eq, Var
from holpy.kernel.type import BoolType, RealType, TConst, TFun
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

    def test_constant_outside_vocabulary_is_refused(self):
        sqrt = Const("sqrt", TFun(RealType, RealType))(Var("x", RealType))
        with self.assertRaises(lean.LeanError):
            lean.lean_statement(Eq(sqrt, sqrt))

    def test_only_names_reach_the_script(self):
        with self.assertRaises(ValueError):
            lean.script({"fekete": (self.props["fekete"], "by simp")})

    def test_judge(self):
        p = {"fekete": self.props["fekete"]}
        text = lean.expected_text(p["fekete"])
        good = f"CERT fekete {text}\nEND 0\n"
        self.assertEqual("ok", lean.judge(good, 0, p)["fekete"])
        for out, code in ((good, 1), (good[:-6], 0), (good.replace("less", "more"), 0),
                          (f"CERT fekete {text}\n" + good, 0), ("END 0\n", 0),
                          (good.replace("END 0", "END 1"), 0)):
            self.assertNotEqual("ok", lean.judge(out, code, p)["fekete"])


@unittest.skipUnless(os.environ.get("HOLPY_LEAN"), "set HOLPY_LEAN=1 after `lake build`")
class AttackTest(unittest.TestCase):
    def audit(self, module):
        return subprocess.run(["lake", "env", "lean", "--run", "Audit.lean", module],
                              cwd=lean.LEAN_DIR, capture_output=True, text=True)

    def test_false_certificates_are_refused(self):
        run = self.audit("HolPy.Attacks")
        self.assertNotIn("CERT ", run.stdout)
        self.assertIn("END 8", run.stdout)
        self.assertNotEqual(0, run.returncode)

    def test_proofs_the_kernel_did_not_check_are_refused(self):
        run = self.audit("HolPy.AttackKernel")
        self.assertIn("declaration type mismatch", run.stderr + run.stdout)
        self.assertNotIn("CERT ", run.stdout)
        self.assertNotIn("END", run.stdout)
        self.assertNotEqual(0, run.returncode)


if __name__ == "__main__":
    unittest.main()
