"""The pass that derives lines by macros: same sequent, fewer lines, checked again."""

import unittest

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Inst, Not
from holpy.logic import context
from holpy.logic.conv import rewr_conv
from holpy.logic.logic import apply_theorem
from holpy.pyproof import compile_source, optimise
from holpy.pyproof.compress import compress
from holpy.syntax import parser

T = parser.parse_term
VARS = {"x": "real", "y": "real", "z": "real", "f": "real => real", "P": "real => bool",
        "A": "bool", "B": "bool", "C": "bool"}


class CompressTest(unittest.TestCase):
    def setUp(self) -> None:
        context.set_context("real", vars=VARS)

    def smaller(self, pt: ProofTerm, rule: str) -> ProofTerm:
        out = compress(pt)
        self.assertEqual(out.th, pt.th)
        self.assertLess(len(out.export().items), len(pt.export().items))
        self.assertEqual(out.rule, rule)
        out.check(rpt=ProofReport())
        return out

    def test_equations_become_one_line(self) -> None:
        h1, h2 = ProofTerm.assume(T("x = y")), ProofTerm.assume(T("z = y"))
        inner = ProofTerm.reflexive(T("f")).combination(h1.transitive(h2.symmetric()))
        out = self.smaller(inner, "congruence")
        self.assertEqual(len(out.export().items), 3)
        fact = ProofTerm.assume(T("P (f x)"))
        out = self.smaller(ProofTerm.reflexive(T("P")).combination(inner).equal_elim(fact),
                           "congruence")
        self.assertEqual(len(out.export().items), 4)

    def test_equations_under_binders(self) -> None:
        eq = apply_theorem("real_add_comm", inst=Inst(x=T("y"), y=T("z")))
        under = ProofTerm.reflexive(T("P")).combination(ProofTerm.reflexive(T("f")).combination(eq))
        fact = ProofTerm.assume(T("!y. P (f (y + z))"))
        pt = ProofTerm.reflexive(fact.prop.fun).combination(under.abstraction(T("y")))
        out = self.smaller(pt.equal_elim(fact), "congruence")
        self.assertEqual(out.prop, T("!y. P (f (z + y))"))
        self.assertEqual(len(out.export().items), 3)

    def test_instance_of_a_theorem(self) -> None:
        pt = ProofTerm.theorem("real_le_trans").substitution(Inst(x=T("x"), y=T("y"), z=T("z")))
        pt = pt.implies_elim(ProofTerm.assume(T("x <= y"))).implies_elim(
            ProofTerm.assume(T("y <= z")))
        out = self.smaller(pt, "apply_theorem_for")
        self.assertEqual(len(out.export().items), 3)

    def test_library_rewrite(self) -> None:
        pt = ProofTerm.assume(T("~(x <= y)")).on_prop(rewr_conv("real_not_leq"))
        self.smaller(pt, "rewrite_fact")

    def test_introductions(self) -> None:
        pt = apply_theorem("conjI", ProofTerm.assume(T("A")), ProofTerm.assume(T("B")))
        pt = pt.implies_intr(T("C")).implies_intr(T("B")).implies_intr(T("A"))
        self.smaller(pt.implies_intr(T("x = y")), "intros")

    def test_using_a_statement(self) -> None:
        h = ProofTerm.assume(T("!u. P u --> P (f u) --> P z"))
        pt = h.forall_elim(T("x")).implies_elim(ProofTerm.assume(T("P x")),
                                                ProofTerm.assume(T("P (f x)")))
        self.smaller(pt, "apply_fact")

    def test_arithmetic_by_contradiction(self) -> None:
        goal = T("x <= z")
        facts = [ProofTerm.assume(T(h)) for h in ("x <= y", "y <= z")]
        for args in (T("false"), ("1:0 1:1 1:2", T("false"))):
            rule = "real_poly_cert" if isinstance(args, tuple) else "real_linarith"
            bot = ProofTerm(rule, args, facts + [ProofTerm.assume(Not(goal))])
            pt = apply_theorem("contradiction", apply_theorem("falseE", bot, concl=goal)
                               .implies_intr(Not(goal)))
            self.assertEqual(len(self.smaller(pt, rule).export().items), 3)

    def test_shared_lines_stay(self) -> None:
        """A rewrite that would only repeat lines used elsewhere is not taken."""
        eq = ProofTerm.assume(T("x = y")).symmetric()
        pt = apply_theorem("conjI", eq, eq)
        self.assertIs(compress(pt), pt)

    def test_two_proofs_of_one_sequent_inside_each_other(self) -> None:
        """Hypotheses in another order make equal sequents with different hashes."""
        a, b = ProofTerm.assume(T("x = y")), ProofTerm.assume(T("y = z"))
        inner = a.transitive(b)
        again = inner.symmetric().transitive(ProofTerm.reflexive(T("x"))).symmetric()
        self.assertEqual(compress(again).th, inner.th)
        self.assertLessEqual(len(compress(again).export().items), 3)

    def test_nonlinear_step_is_one_line_and_cites_what_it_uses(self) -> None:
        src = ("def f(a: real, b: real, c: real):\n"
               "    given(ha=0 <= a, hb=0 <= b, hc=c <= 7)\n"
               "    show(0 <= a * b)\n"
               "    return nlinarith(ha, hb, hc)\n")
        ct = compile_source(src, filename="t.py", theory_name="real")
        self.assertEqual(ct.check().hyps, ())
        [line] = [i for i in ct.export().items if i.rule == "real_poly_cert"]
        self.assertEqual(len(line.prevs), 2)
        with optimise.objective("off"):
            raw = compile_source(src, filename="t.py", theory_name="real")
        self.assertEqual(raw.prop, ct.prop)


if __name__ == "__main__":
    unittest.main()
