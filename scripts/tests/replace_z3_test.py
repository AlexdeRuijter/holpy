"""Tests for scripts/replace_z3.py."""

from __future__ import annotations

import json
import unittest

import scripts.replace_z3 as replace_z3
from holpy._paths import library_dir
from holpy.kernel import theory
from holpy.kernel.type import NatType, RealType, TFun
from holpy.logic import basic, context
from holpy.prover import z3wrapper
from holpy.syntax import parser
from scripts.shorten_proofs import check


def z3_line(ident: str, prop: str, prevs: list[str], th: str) -> dict:
    return {"id": ident, "rule": "z3", "args": prop, "prevs": prevs, "th": th}


def assume(ident: str, prop: str) -> dict:
    return {"id": ident, "rule": "assume", "args": prop, "prevs": [], "th": f"{prop} ⊢ {prop}"}


class ReplaceZ3Test(unittest.TestCase):
    def setUp(self) -> None:
        basic.load_theory("real")

    def test_a_z3_line_becomes_kernel_steps(self) -> None:
        variables = {"a": RealType, "b": RealType, "f": TFun(RealType, RealType)}
        lines = [assume("0", "a = b"), z3_line("1", "f a ≤ f b", ["0"], "a = b ⊢ f a ≤ f b")]
        out = replace_z3.replace("real", "t", lines, variables)
        self.assertEqual((out.replaced, out.left), (1, []))
        self.assertNotIn("z3", [line["rule"] for line in out.lines])
        with context.fresh_context(vars=dict(variables)):
            th, rpt, _prf = check(out.lines)
            self.assertEqual(th.prop, parser.parse_term("f a ≤ f b"))
            self.assertEqual(th.hyps, (parser.parse_term("a = b"),))
        self.assertNotIn("z3", rpt.macros_eval)

    def test_a_line_without_proof_stays_and_is_listed(self) -> None:
        false = [z3_line("0", "∃n::nat. n < a", [], "⊢ ∃n::nat. n < a")]
        out = replace_z3.replace("real", "t", false, {"a": NatType})
        self.assertEqual((out.replaced, out.lines), (0, None))
        self.assertTrue(out.left[0].startswith("line 0: BlastFail"), out.left)
        self.assertTrue(z3wrapper.check_z3)

    def test_a_name_at_two_types_is_renamed(self) -> None:
        """A stored proof is read with one type for each variable name."""
        x, y = replace_z3.Var("x", NatType), replace_z3.Var("x", RealType)
        pt = replace_z3.ProofTerm.reflexive(x)
        pt = replace_z3.apply_theorem("conjI", pt, replace_z3.ProofTerm.reflexive(y))
        out = replace_z3.one_type_per_name(pt, {"x": NatType})
        self.assertEqual([v.name for v in out.prop.get_vars() if v.T == NatType], ["x"])
        self.assertEqual([v.name for v in out.prop.get_vars() if v.T == RealType], ["x1"])

    def test_the_library_has_no_oracle_step(self) -> None:
        """Stored proofs are kernel proofs: no step is a macro whose answer is taken on trust
        (level 0), such as ``z3`` or ``real_norm``. See docs/z3.md."""
        oracles = {name for name, macro in theory.global_macros.items() if macro.level == 0}
        self.assertLessEqual({"z3", "real_norm"}, oracles)
        for path in sorted(library_dir().glob("*.json")):
            for item in json.loads(path.read_text(encoding="utf-8")).get("content", []):
                used = any(line["rule"] in oracles for line in item.get("proof") or [])
                self.assertFalse(used, f"{path.stem}.{item.get('name')}")

    def test_hints(self) -> None:
        """A statement on the way, proved by way of a theorem of the library."""
        lines = [assume("0", "a * c = b * c"),
                 z3_line("1", "¬(c = 0) ⟶ a = b", ["0"], "a * c = b * c ⊢ ¬(c = 0) ⟶ a = b")]
        out = replace_z3.replace("real", "t", lines, dict.fromkeys("abc", NatType), {
            ("real", "t", "1"): [("a = b ∨ c = 0", ["eq_mult_rcancel"]), "claims"]})
        self.assertEqual((out.replaced, out.left), (1, []))


if __name__ == "__main__":
    unittest.main()
