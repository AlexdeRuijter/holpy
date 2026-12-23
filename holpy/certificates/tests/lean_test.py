"""The HolPy side of the Lean route. Lean itself is not needed."""

import json
import unittest

from holpy.certificates import lean
from holpy.kernel import theory
from holpy.kernel.term import Const, Var
from holpy.kernel.type import BoolType, RealType, TConst, TFun
from holpy.logic import basic


class LeanTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = lean.load_prototype()
        cls.names = [d["name"] for d in cls.data["content"] if d["ty"] == "thm"]

    @classmethod
    def tearDownClass(cls):
        basic.load_theory("logic_base")

    def prop(self, name):
        return theory.thy.get_theorem(name, svar=False).prop

    def test_obligations_have_named_proofs(self):
        proofs = json.loads((lean.LEAN_DIR / "proofs.json").read_text(encoding="utf-8"))
        for name in self.names:
            self.assertEqual([], [o for o in lean.obligations(self.prop(name)) if o not in proofs])

    def test_obligations_follow_definitions(self):
        found = lean.obligations(self.prop("fekete"))
        for name in ("seq_lim_def", "real_divide_def", "real_inv_0", "nat_one_def", "classical"):
            self.assertIn(name, found)

    def test_constant_without_meaning_is_refused(self):
        T = TConst("set", RealType)
        countable = Const("countable", TFun(T, BoolType))(Var("s", T))
        with self.assertRaises(lean.LeanError):
            lean.obligations(countable)

    def test_constant_outside_vocabulary_is_refused(self):
        sqrt = Const("sqrt", TFun(RealType, RealType))(Var("x", RealType))
        with self.assertRaises(lean.LeanError):
            lean.lean_statement(Const("equals", TFun(RealType, RealType, BoolType))(sqrt, sqrt))

    def test_only_names_reach_the_script(self):
        with self.assertRaises(ValueError):
            lean.script({"fekete": (self.prop("fekete"), "by simp")})

    def test_generated_file_is_current(self):
        proofs = json.loads((lean.LEAN_DIR / "proofs.json").read_text(encoding="utf-8"))
        text = (lean.LEAN_DIR / "Statements.lean").read_text(encoding="utf-8")
        for name in self.names:
            self.assertIn(lean.lean_theorem(name, self.prop(name),
                                            f"by holpy_exact {proofs[name]}"), text)


if __name__ == "__main__":
    unittest.main()
