"""The work limit of ``by(auto)`` and the searches that used to run without end."""

from __future__ import annotations

import unittest
from unittest import mock

from holpy.logic import basic
from holpy.pyproof import CompiledTheorem, PyProofError, compile_source, work
from holpy.syntax.settings import settings

DIVISION = "dm=(n == nat_divide(n, m) * m + nat_modulus(n, m)) and nat_modulus(n, m) < m"
CYCLE = """
def t(x: real, y: real, f: Fn[real, real], g: Fn[real, real], P: Pred[real], Q: Pred[real]):
    given(e=x == f(y) + y, d=y == g(x) + x, h1=P(x) or P(y), h2=Q(x) or Q(y), h3=P(x + 1) or Q(y))
    show(P(0))
    return auto
"""


class WorkTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("real")

    def compile(self, src: str) -> CompiledTheorem:
        return compile_source(src, filename="t.py", theory_name="real", namespace={})

    def test_an_equation_that_contains_its_own_side(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            self.compile(f"def t(m: nat, n: nat, Q: Pred[nat]):\n    given({DIVISION})\n"
                         "    show(Q(nat_modulus(n, m)))\n"
                         "    return by(auto, L.real_of_nat_lt)\n")
        self.assertNotIn("work limit", str(cm.exception))
        self.compile(f"def t(m: nat, n: nat):\n    given({DIVISION})\n"
                     "    show(real(nat_modulus(n, m)) < real(m))\n"
                     "    return by(auto, L.real_of_nat_lt)\n").check()

    def test_the_limit_names_the_solver_and_the_facts(self) -> None:
        with mock.patch.object(work, "SOLVER_STEPS", 20_000), \
                self.assertRaises(PyProofError) as cm:
            self.compile(CYCLE)
        msg = str(cm.exception)
        self.assertIn("taut: stopped at the work limit of 20,000 steps", msg)
        self.assertIn("cite the facts this step needs", msg)
        self.assertIn("- x = f y + y", msg)

    def test_the_limit_of_the_whole_step(self) -> None:
        with mock.patch.object(work, "SOLVER_STEPS", 20_000), \
                mock.patch.object(work, "AUTO_STEPS", 25_000), \
                self.assertRaises(PyProofError) as cm:
            self.compile(CYCLE)
        self.assertIn("by(auto) as a whole: stopped at the work limit of 25,000 steps",
                      str(cm.exception))

    def test_the_count_is_the_same_every_time(self) -> None:
        used = []
        limited = work.limited

        def record(steps: int):
            cm = limited(steps)
            budget = cm.__enter__()

            class Exit:
                def __enter__(self):
                    return budget

                def __exit__(self, *exc):
                    used.append(budget.used)
                    return cm.__exit__(*exc)
            return Exit()
        src = ("def t(x: real, y: real, P: Pred[real]):\n"
               "    given(e=x == y, h=P(x) or P(y), k=0 < x)\n    show(P(y) and 0 < y)\n"
               "    return auto\n")
        with mock.patch.object(work, "limited", record):
            self.compile(src)
            first, used[:] = list(used), []
            self.compile(src)
        self.assertGreater(max(first), 0)
        self.assertEqual(first, used)

    def test_no_limit_outside_auto(self) -> None:
        work.spend(10 ** 12)
        with self.assertRaises(work.WorkLimit), work.limited(10):
            work.spend(11)


if __name__ == "__main__":
    unittest.main()
