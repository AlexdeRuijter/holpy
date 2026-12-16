"""The propositional solver ``taut`` of ``by(auto)`` and ``by(auto, L.a, L.b)``."""

import unittest

from holpy.logic import basic, context
from holpy.kernel.proofterm import ProofTerm
from holpy.pyproof import PyProofError, compile_source
from holpy.pyproof import taut
from holpy.syntax import parser


def _compile(src: str, theory: str = "real"):
    ct = compile_source(src, filename="t.py", theory_name=theory)
    assert ct.check().hyps == ()
    assert not ct.gaps and not ct.oracles
    return ct


class TautTest(unittest.TestCase):
    def test_iff_tautology_in_one_line(self) -> None:
        ct = _compile("def not_imp2(A: bool, B: bool):\n"
                      "    show((~implies(A, B)) == (A & ~B))\n"
                      "    assert (~implies(A, B)) == (A & ~B), by(auto)\n", "logic")
        self.assertIn("taut", [s for _, s in ct.auto_steps])

    def test_unit_resolution_on_comparisons(self) -> None:
        _compile("def f(u: real, v: real):\n"
                 "    given(h1=(u <= v) | (v <= u), h2=~(u <= v))\n"
                 "    show(v <= u)\n"
                 "    assert v <= u, by(auto)\n")

    def test_auto_with_lemmas(self) -> None:
        ct = _compile("def le_lt(x: real, y: real):\n"
                      "    show((x <= y) == ((x < y) | (x == y)))\n"
                      "    assert (x <= y) == ((x < y) | (x == y)), "
                      "by(auto, L.real_lt_le, L.real_le_refl)\n")
        self.assertTrue(any("real_lt_le as" in u for u in ct.uses))

    def test_lemma_without_fitting_instance_is_an_error(self) -> None:
        with self.assertRaises(PyProofError):
            compile_source("def f(A: bool):\n    show(A | ~A)\n"
                           "    assert A | ~A, by(auto, L.real_le_refl)\n",
                           filename="t.py", theory_name="real")

    def test_not_a_tautology_fails(self) -> None:
        basic.load_theory("logic")
        with context.fresh_context(vars={"A": "bool", "B": "bool", "C": "bool"}):
            h = ProofTerm.assume(parser.parse_term("A ⟶ B"))
            with self.assertRaises(taut.TautFail):
                taut.prove(parser.parse_term("A ⟶ C"), [h])
            pt = taut.prove(parser.parse_term("¬B ⟶ ¬A"), [h])
            self.assertEqual(pt.hyps, (h.prop,))


if __name__ == "__main__":
    unittest.main()
