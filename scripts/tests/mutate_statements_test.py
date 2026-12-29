"""Tests for scripts/mutate_statements.py."""

from __future__ import annotations

import ast
import unittest

from scripts import mutate_statements as m

SOURCE = '''
def le_two(n: nat):
    h = given(n < 1)
    show(all(implies(k <= n, k + 0 <= 2) for k in nat))
    for k in nat:
        a: k <= n = given
        return linarith(a, h)
'''


class MutateTest(unittest.TestCase):
    def setUp(self) -> None:
        self.function = ast.parse(SOURCE).body[0]

    def test_every_change_is_one_change_in_the_statement(self) -> None:
        found = list(m.changes(self.function))
        texts = {ast.unparse(f) for _, f in found}
        self.assertEqual(len(texts), len(found))
        self.assertNotIn(ast.unparse(self.function), texts)
        self.assertEqual({kind for kind, _ in found}, {
            "premises left out", "boundary, premise", "direction, premise", "constant, premise",
            "quantifier, goal", "converse, goal", "boundary, goal", "direction, goal",
            "operation, goal", "constant, goal"})
        self.assertTrue(all("return linarith(a, h)" in t for t in texts))

    def test_outcomes(self) -> None:
        def outcome(goal: str, proof: str) -> str:
            source = f"def t(a: nat, b: nat):\n    h = given(a < b)\n    show({goal})\n    {proof}\n"
            return m.outcome(source, "t", "nat", m)

        self.assertEqual(outcome("a < b", "return h"), "proved")
        self.assertEqual(outcome("b < a", "c: a < b = h"), "refused: end")
        self.assertEqual(outcome("a + 1 <= b", "return linarith(g)"), "refused: name")
        self.assertEqual(outcome("b <= a", "return linarith(h)"), "refused: step")


if __name__ == "__main__":
    unittest.main()
