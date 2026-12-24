# Author: Bohua Zhan

import unittest

from holpy.kernel.type import TVar, Type, NatType, TyInst
from holpy.kernel.term import Var, Const, Abs, Term, Inst
from holpy.kernel import theory
from holpy.logic import basic
from holpy.logic import matcher
from holpy.logic.matcher import first_order_match, MatchException
from holpy.syntax import parser
from holpy.logic import context


class MatcherTest(unittest.TestCase):
    def testIsPattern(self):
        test_data = [
            ("?a", True),
            ("?f ?a", False),
            ("?m + ?n", True),
            ("%x. ?P x", True),
            ("?P (THE x. ?P x)", False),
            ("(!x. ?P x) & ?P x", True),
            ("?P x & (!x. ?P x)", True),
            ("?P ?x & ?x > 0", True),
            ("?P (?x + 1)", False),
            ("∀x. ∀s. ?Q s ⟶ ¬x ∈ s ⟶ finite s ⟶ ?Q (insert x s)", True),
        ]

        context.set_context('set', svars={
            "f": "'a => 'b", "a": "'a", "m": "nat", "n": "nat",
            "P": "nat => bool", "Q": "nat set => bool", "x": "nat", "s": "nat set"})
        for t, res in test_data:
            t = parser.parse_term(t)
            self.assertEqual(matcher.is_pattern(t, []), res)

    def run_test(self, thy_name, pat, t, *, vars=None, svars=None, tyinst=None, inst=None, failed=None):
        context.set_context(thy_name, vars=vars, svars=svars)

        pat, t = Term(pat), Term(t)
        inst = Inst((nm, Term(s)) for nm, s in inst.items()) if inst is not None else Inst()
        if tyinst is not None:
            inst.tyinst = TyInst((nm, Type(s)) for nm, s in tyinst.items())

        if failed is not None:
            self.assertRaises(failed, first_order_match, pat, t)
            return

        self.assertEqual(first_order_match(pat, t), inst)

    def testFirstOrderMatchBasic(self):
        """Basic tests."""
        test_data = [
            ("?x", "a", {"x": "a"}),
            ("?x", "(0::nat)", {"x": "(0::nat)"}),
            ("(0::nat)", "(0::nat)", {}),
            ("?x + ?y", "a + b", {"x": "a", "y": "b"}),
            ("?x + ?x", "a + a", {"x": "a"}),
            ("?x + ?x", "a + b", None),
        ]

        svars = {'x': "nat", 'y': "nat"}
        vars = {"a": "nat", "b": "nat"}
        for pat, t, inst in test_data:
            if inst is not None:
                self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)
            else:
                self.run_test('nat', pat, t, vars=vars, svars=svars, failed=MatchException)

    def testFirstOrderMatchAbs(self):
        """Tests involving abstraction."""
        test_data = [
            ("%x::nat. ?y", "%x::nat. a", {"y": "a"}),
            ("%x::nat. (0::nat)", "%x::nat. (0::nat)", {}),
            ("%x::nat. ?y", "%x::nat. x", None),
            ("%x::nat. x", "%x::nat. x", {}),
            ("%x::nat. x", "%x::nat. a", None),
            ("%x::nat. ?y", "%x::nat. a + b", {"y": "a + b"}),
            ("%x::nat. ?y", "%x::nat. even x", None),
            ("%x::nat. %y::nat. x", "%x::nat. %y::nat. x", {}),
            ("%x::nat. %y::nat. x", "%x::nat. %y::nat. y", None),
        ]

        svars = {'y': 'nat'}
        vars = {"a": "nat", "b": "nat"}
        for pat, t, inst in test_data:
            if inst is not None:
                self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)
            else:
                self.run_test('nat', pat, t, vars=vars, svars=svars, failed=MatchException)

    def testFirstOrderMatchFun(self):
        """Tests involving variables in function position."""
        test_data = [
            ("%x. ?P x", "%x. P x & Q x", {"P": "%x. P x & Q x"}),
            ("%x. ?P x & ?Q x", "%x. Q x & P x", {"P": "Q", "Q": "P"}),
            ("%x. ?P x & ?Q x", "%x. (P x & Q x) & R x", {"P": "%x. P x & Q x", "Q": "R"}),
            ("?x. ?P x", "?x. P x & Q x", {"P": "%x. P x & Q x"}),
            ("%x. ?P x", "P", {"P": "P"}),
            ("%x. ?P x", "if b then P else Q", {"P": "if b then P else Q"}),
        ]

        svars = {"P": "nat => bool", "Q": "nat => bool"}
        vars = {"P": "nat => bool", "Q": "nat => bool", "R": "nat => bool"}
        for pat, t, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchFun2(self):
        """More complex matching with variables in function position."""
        test_data = [
            ("?f ?x + ?g ?y + ?x + ?y", "p a + q b + a + b", {"f": "p", "g": "q", "x": "a", "y": "b"}),
            ("?f ?x + ?x", "p (a + b) + (a + b)", {"f": "p", "x": "a + b"}),
            ("?f ?x + ?x", "(p a + q a) + a", {"f": "%x. p x + q x", "x": "a"}),
            ("?f ?x + ?x", "p (q a) + a", {"f": "%x. p (q x)", "x": "a"}),
        ]

        svars = {"f": "nat => nat", "g": "nat => nat", "x": "nat", "y": "nat"}
        vars = {"p": "nat => nat", "q": "nat => nat", "a": "nat", "b": "nat"}
        for pat, t, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchFun3(self):
        """Heuristic matching for variables in function position."""
        test_data = [
            ("%x. ?f (?m x + ?c)", "%x. g (r x + 0)", {"f": "g", "m": "r", "c": "(0::nat)"}),
            ("%x. ?f (?m x)", "%x. g (r x)", {"f": "g", "m": "r"}),
        ]

        svars = {"f": "nat => nat", "m": "nat => nat", "c": "nat"}
        vars = {"g": "nat => nat", "r": "nat => nat"}
        for pat, t, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchFun4(self):
        """Heuristic matching with type instantiations."""
        test_data = [
            ("%x. ?f (?g x)", "%y. g (f y)", {'a': 'nat', 'b': 'nat', 'c': 'nat'}, {"f": "g", "g": "f"}),
        ]

        svars = {'f': "?'b => ?'c", 'g': "?'a => ?'b"}
        vars = {'g': 'nat => nat', 'f': 'nat => nat'}
        for pat, t, tyinst, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, tyinst=tyinst, inst=inst)

    def testFirstOrderMatchFun5(self):
        """No reduction when function is an operator."""
        test_data = [
            ("%x. ?f x - ?g x", "%x. f x - (f b - f a) / (b - a) * x", {"f": "f", "g": "%x. (f b - f a) / (b - a) * x"}),
            ("%x. ?f x", "%x. comp_fun g f x", {"f": "comp_fun g f"}),
            ("%x. ?f x", "%x. if a >= b then a else x", {"f": "%x. if a >= b then a else x"})
        ]

        svars = {'f': 'real => real', 'g': 'real => real'}
        vars = {'f': 'real => real', 'g': 'real => real', 'a': 'real', 'b': 'real'}
        for pat, t, inst in test_data:
            self.run_test('real', pat, t, vars=vars, svars=svars, inst=inst)

    def testFirstOrderMatchType(self):
        """Tests involving type variables."""
        test_data = [
            ("?x", "m", {"a": "nat"}, {"x": "m"}),
        ]

        svars = {"x": "?'a"}
        vars = {"m": "nat"}
        for pat, t, tyinst, inst in test_data:
            self.run_test('nat', pat, t, vars=vars, svars=svars, tyinst=tyinst, inst=inst)

    def testFirstOrderMatchTypeMismatch(self):
        """A bare schematic variable only matches a term of its own type."""
        self.run_test(
            'nat', '?x', 'P', vars={'P': 'bool'},
            svars={'x': 'nat'}, failed=MatchException)

class MayMatchTest(unittest.TestCase):
    def test_never_rejects_a_match(self):
        """may_match is False only where first_order_match fails, over real's equations."""
        basic.load_theory('real')
        pats, terms = [], []
        for name, _ in list(theory.thy.get_data("theorems").items())[::12]:
            prop = theory.get_theorem(name).prop.strip_implies()[1]
            if prop.is_equals():
                pats += [prop.lhs, prop.rhs]
            t = theory.get_theorem(name, svar=False).prop
            terms += [t] + list(t.args)
        rejected = 0
        for pat in pats:
            for t in terms[::3]:
                if not matcher.may_match(pat, t):
                    rejected += 1
                    self.assertFalse(matcher.can_first_order_match(pat, t), f"{pat} / {t}")
        self.assertGreater(rejected, 1000)


if __name__ == "__main__":
    unittest.main()
