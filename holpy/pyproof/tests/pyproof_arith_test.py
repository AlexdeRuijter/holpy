"""by(arith) and hint terms: case splits, quotients, square roots, defining equations."""

import unittest

from holpy.pyproof import PyProofError, compile_source


def _prove(stmt: str, how: str, args: str = "x: real, y: real", given: str = ""):
    src = (f"def f({args}):\n" + (f"    given({given})\n" if given else "")
           + f"    show({stmt})\n    assert {stmt}, by({how})\n")
    return compile_source(src, filename="t.py", theory_name="real")


AB = "a: real, b: real"


class ArithTest(unittest.TestCase):
    CLOSED = (  # (claim, args, given); each closed by by(arith) and by(auto)
        # logical structure and disequalities
        ("(a == b) or (a > b) or (a < b)", AB, ""),
        ("x != 1", "x: real", "h=x > 2"),
        ("(abs(x) <= y) == ((-y <= x) & (x <= y))", "x: real, y: real", ""),
        ("(abs(x) == 0) == (x == 0)", "x: real", ""),
        ("(a / b > 1) == (a > b)", AB, "h=b > 0"),
        # abs, max, min
        ("power(abs(x), 2) == power(x, 2)", "x: real", ""),
        ("abs(a * b) == abs(a) * abs(b)", AB, ""),
        ("min(a, b) + max(a, b) == a + b", AB, ""),
        ("x * y <= max(x, y) * max(x, y)", "x: real, y: real", "hx=0 <= x, hy=0 <= y"),
        # quotients and square roots with known signs
        ("1 / x > 0", "x: real", "h=0 < x"),
        ("a / b > 0", AB, "ha=0 < a, hb=0 < b"),
        ("x / (x + y) < 1", "x: real, y: real", "hx=0 < x, hy=0 < y"),
        ("x / y * y == x", "x: real, y: real", "h=0 < y"),
        ("sqrt(x) * sqrt(x) == x", "x: real", "h=0 <= x"),
        # defining equations
        ("s * s == a * a + 2 * a * b + b * b", "a: real, b: real, s: real", "h=s == a + b"),
    )

    def test_closed_by_arith_and_auto_without_oracles(self) -> None:
        for stmt, args, given in self.CLOSED:
            for how in ("arith", "auto"):
                ct = _prove(stmt, how, args, given)
                self.assertEqual(ct.check().hyps, (), (how, stmt))
                self.assertEqual(set(ct.oracles), set(), (how, stmt))

    def test_auto_records_arith(self) -> None:
        ct = _prove("1 / x > 0", "auto", "x: real", "h=0 < x")
        self.assertEqual([s for _, s in ct.auto_steps], ["arith"])

    def test_false_claims_fail(self) -> None:
        for stmt, args, given in (("abs(a + b) == abs(a) + abs(b)", AB, ""),
                                  ("1 / x > 0", "x: real", "h=0 <= x"),
                                  ("max(a, b) <= a", AB, ""),
                                  ("sqrt(x) <= x", "x: real", "h=0 <= x")):
            with self.assertRaises(PyProofError, msg=stmt) as cm:
                _prove(stmt, "arith", args, given)
            self.assertIn("by(arith) failed", str(cm.exception))


class HintTest(unittest.TestCase):
    def test_square_hint_closes_am_gm(self) -> None:
        for how in ("nlinarith, x - y", "arith, x - y", "auto, x - y"):
            ct = _prove("2 * x * y <= x * x + y * y", how)
            self.assertEqual(ct.check().hyps, (), how)

    def test_hint_with_a_quotient(self) -> None:
        ct = _prove("x + 1 / x >= 2", "auto, x - 1", "x: real", "h=0 < x")
        self.assertEqual(ct.check().hyps, ())

    def test_hint_with_a_square_root(self) -> None:
        ct = _prove("1 + x >= 2 * sqrt(x)", "auto, sqrt(x) - 1", "x: real", "h=0 <= x")
        self.assertEqual(ct.check().hyps, ())

    def test_unneeded_hints_do_not_hurt(self) -> None:
        hs = ", ".join(f"{u} - {v}" for u, v in (("a", "b"), ("a", "c"), ("a", "d"),
                                                ("b", "c"), ("b", "d"), ("c", "d")))
        for stmt, given in (("a * b > 0", "ha=a < 0, hb=b < 0"), ("1 / a > 0", "h=a > 0")):
            for how in ("auto", "arith", "nlinarith"):
                ct = _prove(stmt, f"{how}, {hs}", "a: real, b: real, c: real, d: real", given)
                self.assertEqual(ct.check().hyps, (), (how, stmt))

    def test_a_wrong_hint_is_named_in_the_error(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            _prove("2 * x * y <= x * x + y * y", "nlinarith, x + y")
        msg = str(cm.exception)
        self.assertIn("with the hints 0 <= (x + y) * (x + y)", msg)

    def test_hints_only_for_hinted_tactics(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            _prove("x <= x + 1", "linarith, x - y")
        self.assertIn("hint term", str(cm.exception))

    def test_without_the_hint_the_error_suggests_one(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            _prove("2 * x * y <= x * x + y * y", "arith")
        self.assertIn("by(arith, x - y)", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
