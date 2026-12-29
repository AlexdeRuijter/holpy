"""A copy of a term is equal to its original and to nothing else, also when the original is gone."""

from __future__ import annotations

import copy
import pickle
import unittest
from typing import Callable

from holpy.kernel import theory
from holpy.kernel.proof import Proof
from holpy.kernel.term import Const, Term, Var
from holpy.kernel.type import BoolType
from holpy.logic import basic

#: every way to get a term with the attributes of another one
COPIES: dict[str, Callable[[Term], Term]] = {
    "copy": copy.copy, "deepcopy": copy.deepcopy, "Term": Term,
    "pickle": lambda t: pickle.loads(pickle.dumps(t))}


def copy_and_next(copied: Callable[[Term], Term], make: Callable[[str], Term], old: str, new: str
                  ) -> tuple[Term, Term]:
    """A copy of ``make(old)``, and ``make(new)`` where that was in memory, if Python puts it there."""
    for _ in range(100):
        original = make(old)
        place = id(original)
        result = copied(original)
        del original
        other = make(new)
        if id(other) == place:
            break
    return result, other


class TermIdentityTest(unittest.TestCase):
    def test_a_copy_is_not_the_next_term(self) -> None:
        for name, copied in COPIES.items():
            with self.subTest(name):
                a, b = copy_and_next(copied, lambda n: Var(n, BoolType), "A", "B")
                self.assertNotEqual(a, b)
                self.assertEqual(a, Var("A", BoolType))

    def test_no_proof_of_false(self) -> None:
        basic.load_theory("logic_base")
        for name, copied in COPIES.items():
            with self.subTest(name):
                true, false = copy_and_next(copied, lambda n: Const(n, BoolType), "true", "false")
                proof = Proof()
                proof.add_item(0, "assume", args=false)
                proof.add_item(1, "implies_intr", args=true, prevs=[0])  # false |- true --> false
                proof.add_item(2, "theorem", args="trueI")
                proof.add_item(3, "implies_elim", prevs=[1, 2])
                th = theory.check_proof(proof)
                self.assertEqual(th.hyps, (Const("false", BoolType),))


if __name__ == "__main__":
    unittest.main()
