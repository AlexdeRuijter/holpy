"""Names after a block, ``a, b = h``, and the search inside conjunctions."""

from __future__ import annotations

import unittest

from holpy.logic import basic
from holpy.pyproof import CompiledTheorem, compile_source
from holpy.syntax.settings import settings


class ScopingTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)
        basic.load_theory("real")

    def proves(self, params: str, given: str, goal: str, *lines: str) -> CompiledTheorem:
        src = [f"def f({params}):", *([f"    given({given})"] if given else []),
               f"    show({goal})", *("    " + line for line in lines)]
        ct = compile_source("\n".join(src) + "\n", filename="t.py", theory_name="real",
                            namespace={})
        self.assertEqual(ct.gaps, [])
        return ct

    PQR = "P: Pred[nat], Q: Pred[nat], R: Pred[nat]"
    STEPS = "h=all(implies(P(x), Q(x)) for x in nat), k=all(implies(Q(x), R(x)) for x in nat)"

    def test_every_name_of_an_if_block(self) -> None:
        self.proves("A: bool, B: bool, C: bool", "h=implies(A, B), k=implies(A, C)",
                    "implies(A, B) and implies(A, C)",
                    "if A:", "    b: B = h", "    c: C = k", "return L.conjI(b, c)")

    def test_a_name_bound_several_blocks_deep(self) -> None:
        self.proves(self.PQR, self.STEPS,
                    "all(implies(P(x), implies(Q(x), R(x))) for x in nat)",
                    "for x in nat:", "    if P(x):", "        if Q(x):",
                    "            r: R(x) = k", "return r")

    def test_a_kept_name_bound_again_to_the_last_fact(self) -> None:
        # `b` is kept from the first block, and in the second it and `_` name the same fact
        self.proves("f: Fn[nat, nat], g: Fn[nat, nat], A: bool",
                    "h=implies(A, f(0) == g(0)), k=all(f(x) == g(x) for x in nat)",
                    "all(f(x) == g(x) for x in nat)", "if A:", "    b: f(0) == g(0) = h",
                    "for x in nat:", "    if A:", "        _ = chain((f(x) == g(x), k))",
                    "    else:", "        _ = chain((f(x) == g(x), k))", "    b: f(x) == g(x)",
                    "r: all(f(x) == g(x) for x in nat) = by(b)", "return r")

    def test_names_of_both_branches(self) -> None:
        self.proves("A: bool, B: bool, C: bool",
                    "h=implies(A, B), k=implies(~A, B), h2=implies(A, C), k2=implies(~A, C)",
                    "B and C", "if A:", "    b: B = h", "    c: C = h2", "else:",
                    "    b: B = k", "    c: C = k2", "return L.conjI(b, c)")

    def test_a_name_of_one_branch_has_its_condition(self) -> None:
        self.proves("A: bool, B: bool, C: bool", "h=implies(~A, C), b=B",
                    "implies(~A, C)", "if A:", "    d: B = b", "else:", "    c: C = h",
                    "    d: B = b", "return c")

    def test_a_name_bound_after_choose(self) -> None:
        self.proves("P: Fn[nat, Pred[nat]], Q: Pred[nat], S: Pred[nat]",
                    "h=all(any(P(x, y) for y in nat) for x in nat), "
                    "k=all(all(implies(P(x, y), Q(x)) for y in nat) for x in nat), "
                    "s=all(S(x) for x in nat)",
                    "all(Q(x) for x in nat)",
                    "for x in nat:", "    ex: any(P(x, y) for y in nat) = h",
                    "    y, hy = choose(ex)", "    r: Q(x) = k(x, y)", "    t: S(x) = s",
                    "return r")

    def test_a_later_meaning_of_a_kept_name_wins(self) -> None:
        # `n` is a fact of the first loop and the variable of the second; `m` is bound twice
        self.proves("P: Pred[nat], Q: Pred[nat]",
                    "h=all(P(x) for x in nat), k=all(Q(x) for x in nat)", "P(3)",
                    "for x in nat:", "    if P(x):", "        n: P(x) = h",
                    "        m: Q(x) = k", "        z: P(x) = h",
                    "for n in nat:", "    if P(n):", "        m: P(n) = h(n)",
                    "        z: P(n) = h(n)", "p: P(3) = h", "return m(3)")

    def test_a_kept_name_does_not_replace_an_outer_fact(self) -> None:
        self.proves("A: bool, B: bool", "a=A, b=B", "A",
                    "if B:", "    a: B = b", "    c: B = b", "return a")

    def test_unpacking(self) -> None:
        self.proves("A: bool, B: bool, C: bool", "h=A and B and C", "C and A",
                    "a, _, c = h", "return L.conjI(c, a)")
        self.proves("A: bool, B: bool, C: bool", "h=A and B and C", "C and B",
                    "a, bc = h", "b, c = bc", "return L.conjI(c, b)")

    def test_unpacking_an_instance(self) -> None:
        self.proves(self.PQR, "h=all(implies(P(x), Q(x) and R(x)) for x in nat)",
                    "all(implies(P(x), R(x)) for x in nat)",
                    "for x in nat:", "    if P(x):", "        q, r = h(x)", "return r")

    def test_the_search_looks_inside_conjunctions(self) -> None:
        self.proves("A: bool, B: bool", "h=A and B", "B", "return h")
        self.proves("A: bool, B: bool", "h=A and B", "A", "a: A", "return a")
        self.proves("A: bool, B: bool, C: bool", "h=A and B, k=implies(B, C)", "C", "return k")
        self.proves("x: real, y: real", "h=x < y and 0 < x", "x <= y",
                    "return L.real_lt_imp_le")
        self.proves(self.PQR, "h=all(implies(P(x), Q(x) and R(x)) for x in nat)",
                    "all(implies(P(x), R(x)) for x in nat)", "return h")

    def test_if_elif_else(self) -> None:
        self.proves("x: real", "", "0 <= abs(x)",
                    "if x < 0:", "    r: 0 <= abs(x) = linarith", "elif x == 0:",
                    "    r: 0 <= abs(x) = linarith", "elif x < 1:",
                    "    r: 0 <= abs(x) = linarith", "else:", "    r: 0 <= abs(x) = linarith",
                    "return r")


if __name__ == "__main__":
    unittest.main()
