# Author: Bohua Zhan

import unittest

from holpy.syntax import parser
from holpy.syntax import pprint
from holpy.logic import context
from holpy.syntax.settings import settings, global_setting


class PPrintTest(unittest.TestCase):
    def run_test(self, thy_name, s, expected_res, **kwargs):
        context.set_context(thy_name)
        t = parser.parse_term(s)
        with global_setting(**kwargs):
            ast = pprint.get_ast_term(t)
            res = pprint.print_ast(ast)
            self.assertEqual(res, expected_res)

    def testPPrint1(self):
        self.run_test(
            'realintegral',
            "a ≤ b ∧ real_continuous_on (λx. f x * g x) (real_closed_interval a b) ∧ (∀x. x ∈ real_closed_interval a b ⟶ has_real_derivative f (f2 x) (atreal x) ∧ has_real_derivative g (g2 x) (atreal x)) ∧ has_real_integral (λx. f x * g2 x) (f b * g b - f a * g a - y) (real_closed_interval a b) ⟶ has_real_integral (λx. f2 x * g x) y (real_closed_interval a b)",
            [
                'a ≤ b ∧ ',
                'real_continuous_on (λx. f x * g x) (real_closed_interval a b) ∧ ',
                '(∀x. x ∈ real_closed_interval a b ',
                '   ⟶ has_real_derivative f (f2 x) (atreal x) ∧ ',
                '      has_real_derivative g (g2 x) (atreal x)) ∧ ',
                'has_real_integral (λx. f x * g2 x) (f b * g b - f a * g a - y) ',
                '  (real_closed_interval a b) ',
                '⟶ has_real_integral (λx. f2 x * g x) y (real_closed_interval a b)'
            ],
            unicode=True, line_length=80
        )

    def testPPrint2(self):
        self.run_test(
            'logic_base',
            'long_constant_1 --> long_constant_2 --> long_constant1 & long_constant_2',
            [
                'long_constant_1 ',
                '⟶ long_constant_2 ',
                '   ⟶ long_constant1 ∧ long_constant_2'
            ],
            unicode=True, line_length=40
        )

    def testPPrint3(self):
        self.run_test(
            'realanalysis',
            "real_bounded t ∧ t ⊆ s ⟶ real_bounded s",
            [[
                {'text': 'real_bounded', 'color': 0, 'link_name': '', 'link_ty': 1},
                {'text': ' ', 'color': 0},
                {'text': 't', 'color': 2},
                {'text': ' ', 'color': 0},
                {'text': '∧', 'color': 0, 'link_name': 'conj', 'link_ty': 1},
                {'text': ' ', 'color': 0},
                {'text': 't', 'color': 2},
                {'text': ' ', 'color': 0},
                {'text': '⊆', 'color': 0, 'link_name': 'subset', 'link_ty': 1},
                {'text': ' ', 'color': 0},
                {'text': 's', 'color': 2},
                {'text': ' ', 'color': 0},
                {'text': '⟶', 'color': 0, 'link_name': 'implies', 'link_ty': 1},
                {'text': ' ', 'color': 0},
                {'text': 'real_bounded', 'color': 0, 'link_name': '', 'link_ty': 1},
                {'text': ' ', 'color': 0},
                {'text': 's', 'color': 2}
            ]],
            unicode=True, highlight=True, line_length=80
        )


if __name__ == "__main__":
    unittest.main()
