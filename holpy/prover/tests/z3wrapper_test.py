# Author: Bohua Zhan

import unittest

from holpy.kernel.type import TFun
from holpy.kernel.thm import Thm
from holpy.data import nat
from holpy.logic import basic
from holpy.logic.tests.logic_test import run_macro
from holpy.syntax import parser
from holpy.logic import context
from holpy.prover import z3wrapper
from holpy.server.tests.method_test import run_method


class Z3WrapperTest(unittest.TestCase):
    def testNormTerm(self):
        context.set_context('real', vars={'S': 'real set', 'T': 'real set', 'x': 'real', 'a': 'real', 'b': 'real'})
        test_data = [
            ('S ⊆ T', '∀x. x ∈ S ⟶ x ∈ T'),
            ('x ∈ {a, b}', 'x = a ∨ x = b'),
            ('x ∈ {x. a < x ∧ x < b}', 'a < x ∧ x < b'),
            ('{x. (a ≤ x ∧ x ≤ b) ∧ ¬(a < x ∧ x < b)} ⊆ {a, b}',
             '∀x. (a ≤ x ∧ x ≤ b) ∧ ¬(a < x ∧ x < b) ⟶ x = a ∨ x = b')
        ]

        for t, res_t in test_data:
            t = parser.parse_term(t)
            res_t = parser.parse_term(res_t)
            self.assertEqual(z3wrapper.norm_term(t), res_t)

    def testSolve(self):
        if not z3wrapper.z3_loaded:
            return

        context.set_context('nat', vars={"s": 'nat => nat', "A": 'nat', "B": 'nat'})
        test_data = [
            ("s 0 = 0 & s 1 = 0 --> s 1 = s 0 * B", True),
            ("s 1 = s 0 * B & ~~s 0 = A --> s 1 = A * B", True),
            ("s 1 = s 0 * B & ~s 0 = A --> s 1 + B = (s 0 + 1) * B", True),
            ("A * B + 1 = 1 + B * A", True),
            ("s 0 = s 1", False),
            ("s 0 + s 1 = A --> A + s 2 = B --> s 0 + s 2 + s 1 = B", True),
            ("s 0 + s 1 = A --> A + s 2 = B --> s 0 + s 2 = B", False),
            ("(!n. s n = 0) --> s 2 = 0", True),
            ("(!n. s n = 0) --> s 0 = 1", False),
        ]

        for s, res in test_data:
            t = parser.parse_term(s)
            self.assertEqual(z3wrapper.solve(t), res)

    def testSolveNat(self):
        if not z3wrapper.z3_loaded:
            return

        context.set_context('set', vars={'x': 'nat', 'y': 'nat', 'z': 'nat'})
        test_data = [
            ('x - y + z = x + z - y', False),
            ('x >= y --> x - y + z = x + z - y', True)
        ]
        for s, res in test_data:
            t = parser.parse_term(s)
            self.assertEqual(z3wrapper.solve(t), res)

    def testSolveSuc(self):
        if not z3wrapper.z3_loaded:
            return

        context.set_context('nat', vars={'x': 'nat', 'y': 'nat'})
        test_data = [
            ('Suc x = x + 1', True),
            ('Suc (Suc x) = x + 2', True),
            ('x <= y --> Suc x <= Suc y', True),
            ('Suc x = x', False),
        ]
        for s, res in test_data:
            t = parser.parse_term(s)
            self.assertEqual(z3wrapper.solve(t), res)

    def testProofModeIsNotGlobal(self):
        if not z3wrapper.z3_loaded:
            return

        import z3
        from holpy.prover import proofrec  # noqa: F401  (import must not enable proofs)

        self.assertEqual(str(z3.get_param('proof')).lower(), 'false')

    def testSolveSequence(self):
        if not z3wrapper.z3_loaded:
            return

        import z3

        context.set_context('nat', vars={
            'p': 'nat', 'q': 'nat', 'm': 'nat', 'n': 'nat',
            'x': 'nat', 'x1': 'nat'})
        q1 = parser.parse_term(
            'min n q < max m p <--> (n < p | q < m | n < m | q < p)')
        q2 = parser.parse_term(
            '!x. m + p <= x & x <= n + p <--> (?x1. x = x1 + p & m <= x1 & x1 <= n)')

        # A Z3 regression must fail the test, not hang it.
        old_seed = z3.get_param('smt.random_seed')
        old_timeout = z3.get_param('timeout')
        try:
            z3.set_param('timeout', 10000)
            for seed in range(8):
                z3.set_param('smt.random_seed', seed)
                self.assertTrue(z3wrapper.solve(q1))
                self.assertTrue(z3wrapper.solve(q2))
        finally:
            z3.set_param('smt.random_seed', old_seed)
            z3.set_param('timeout', int(old_timeout))

    def testSolveAndProof(self):
        if not z3wrapper.z3_loaded:
            return

        from holpy.prover import proofrec

        context.set_context('smt', vars={"s": 'nat => nat', "A": 'nat', "B": 'nat'})
        t = parser.parse_term('s 1 = s 0 * B & ~~s 0 = A --> s 1 = A * B')
        proof, assertions = z3wrapper.solve_and_proof(t)
        r = proofrec.proofrec(proof, assertions=assertions, trace=True)
        self.assertNotEqual(r.rule, 'sorry')

    def testSolveSet(self):
        if not z3wrapper.z3_loaded:
            return

        context.set_context('set', vars={
            'm': 'nat', 'S': 'nat set', 'T': 'nat set', 'x': 'nat',
            'a': "'a", 'A': "'a set"})
        test_data = [
            ('x Mem S --> S Sub T --> x Mem T', True),
            ('m Mem univ', True),
            ('(?x1. x = x1 & x1 Mem S) --> x Mem S', True),
            ('(?a1. a = a1 & a1 Mem A) --> a Mem A', True),
            ('x Mem (diff S T) --> x Mem S', True),
            ('x Mem S --> x Mem (diff S T)', False)
        ]

        for s, res in test_data:
            t = parser.parse_term(s)
            self.assertEqual(z3wrapper.solve(t), res)

    def testSolveReal(self):
        if not z3wrapper.z3_loaded:
            return

        context.set_context('real', vars={
            'a': 'real', 'b': 'real', 'x': 'real', 'f': 'real => real', 'S': 'real set', 'T': 'real set',
            'n': 'nat'})
        test_data = [
            ('max a b = (1/2) * (a + b + abs(a - b))', True),
            ('(x Mem T --> 0 <= f x) --> S Sub T --> (if x Mem S then f x else 0) <= (if x Mem T then f x else 0)', True),
            ('{x. (a <= x & x <= b) & ~(a < x & x < b)} Sub {a, b}', True),
            ('max (if x Mem S then (1::real) else 0) (if x Mem T then 1 else 0) = (if x Mem (S Un T) then 1 else 0)', True),
            ('min (if x Mem S then (1::real) else 0) (if x Mem T then 1 else 0) = (if x Mem (S Int T) then 1 else 0)', True),
            ('S Int T = empty_set --> (if x Mem S then (1::real) else 0) + (if x Mem T then 1 else 0) = (if x Mem (S Un T) then 1 else 0)', True),
            ('S ∪ T = S ∩ T ∪ {x. x ∈ S ∧ ¬x ∈ T} ∪ {x. x ∈ T ∧ ¬x ∈ S}', True),
            ('(0::real) <= (if x Mem s & 1 / (of_nat n + 1) <= abs (f x) then 1 else 0)', True),
            ('(0::real) <= of_nat n + 1', True),
            ('1 / (of_nat n + 1) < b --> 1 < (of_nat n + 1) * b', True),
            ('1 / (a + 1) < b --> 1 < (a + 1) * b', False),
            ('a <= of_nat n --> a < of_nat (n + 1)', True),
            ('~(n = 0) --> of_nat (n - 1) + (1::real) = of_nat n', True),
            ('(1::real) = 0 --> real_inverse a = b', True),
        ]

        for s, res in test_data:
            t = parser.parse_term(s)
            self.assertEqual(z3wrapper.solve(t), res)

    def testZ3Macro(self):
        if not z3wrapper.z3_loaded:
            return

        run_macro(
            self, 'real', 'z3',
            vars={'S': 'real set', 'T': 'real set', 'x': 'real'},
            assms=['S Int T = empty_set'],
            args='(if x Mem S then (1::real) else 0) + (if x Mem T then 1 else 0) = (if x Mem (S Un T) then 1 else 0)',
            res='(if x Mem S then (1::real) else 0) + (if x Mem T then 1 else 0) = (if x Mem (S Un T) then 1 else 0)',
            eval_only=True
        )

    def testZ3MacroFail(self):
        if not z3wrapper.z3_loaded:
            return

        run_macro(
            self, 'logic_base', 'z3',
            vars={'P': 'bool', 'Q': 'bool'},
            args='P --> Q',
            eval_only=True,
            failed=AssertionError
        )

    def testZ3Method(self):
        if not z3wrapper.z3_loaded:
            return

        run_method(
            self, 'real',
            vars={'S': 'real set', 'T': 'real set', 'x': 'real'},
            assms=['S Int T = empty_set'],
            concl='(if x Mem S then (1::real) else 0) + (if x Mem T then 1 else 0) = (if x Mem (S Un T) then 1 else 0)',
            method_name='z3',
            prevs=[0],
            gaps=False
        )

    def testZ3MethodFail(self):
        if not z3wrapper.z3_loaded:
            return

        run_method(
            self, 'logic_base',
            vars={'P': 'bool', 'Q': 'bool'},
            concl='P --> Q',
            method_name='z3',
            failed=AssertionError
        )


    def testUntranslatableConclusionRaises(self):
        if not z3wrapper.z3_loaded:
            return
        context.set_context('set', vars={'S': 'nat set', 'x': 'nat'})
        # `finite` has no Z3 translation: the conclusion is left out, so the answer
        # would be a silent False; it raises and names the term instead (issue #32).
        t = parser.parse_term('x > 0 --> finite S')
        with self.assertRaises(z3wrapper.Z3Exception) as cm:
            z3wrapper.solve(t)
        self.assertIn('conclusion', str(cm.exception))
        self.assertIn('finite', str(cm.exception))
        # contradictory hypotheses still prove anything, readable conclusion or not
        self.assertTrue(z3wrapper.solve(parser.parse_term('x > 0 --> x < 0 --> finite S')))

    def testUntranslatableHypothesisIsReported(self):
        if not z3wrapper.z3_loaded:
            return
        context.set_context('set', vars={'S': 'nat set', 'x': 'nat'})
        dropped = []
        self.assertFalse(z3wrapper.solve(parser.parse_term('finite S --> x > 0'),
                                         dropped=dropped))
        self.assertEqual([(role, str(u)) for role, u, _ in dropped],
                         [('hypothesis', str(parser.parse_term('finite S')))])
        dropped = []
        self.assertTrue(z3wrapper.solve(parser.parse_term('finite S --> x >= 0'),
                                        dropped=dropped))
        self.assertEqual(len(dropped), 1)

    def check(self, text):
        """What Z3 answers on the negation of a statement, within 3 seconds."""
        s = z3wrapper.z3.Solver()
        s.set("timeout", 3000)
        return str(z3wrapper.solve_core(s, parser.parse_term(text)).check())

    def testBoundNaturalNumbers(self):
        if not z3wrapper.z3_loaded:
            return
        context.set_context('real')
        for text in ("∃n::nat. n < 0",
                     "¬(∀n::nat. 0 ≤ n)",
                     "∀x::real. ∃n::nat. n < 0",
                     "∃x::real. ∀n::nat. of_nat n ≤ x"):  # there is no largest number
            with self.subTest(text):
                self.assertNotEqual(self.check(text), 'unsat')
        for text in ("∃n::nat. n = 0",
                     "¬(∃m::nat. ∀n::nat. n ≤ m)",
                     "¬(∃n::nat. n < 0)",
                     "∀m::nat. ∀n. m < n ⟶ (∃k. n = m + k)",
                     "∀f::nat=>nat. ∃n::nat. n = f 0",
                     "¬(∃n::nat. of_nat n = (1/2::real))"):
            with self.subTest(text):
                self.assertEqual(self.check(text), 'unsat')

    def testQuotientOfNumbersIsExact(self):
        if not z3wrapper.z3_loaded:
            return
        context.set_context('real')
        self.assertEqual(self.check("∀x::real. x = 1 / (3 * 1) ⟶ x * 3 = 1"), 'unsat')
        self.assertEqual(self.check("∀x::real. x = 1 / (3 * 1) ⟶ "
                                    "x * 10000000000000000 = 3333333333333333"), 'sat')
        self.assertEqual(self.check("∀x::real. x = 1 / (1 - 1) ⟶ x = 7"), 'sat')


if __name__ == "__main__":
    unittest.main()
