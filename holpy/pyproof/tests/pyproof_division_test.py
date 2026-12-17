"""`/` in pyproof terms: operands are read by pyproof, so calls like power(x, 2) may appear."""

import unittest

from holpy.pyproof import PyProofError, compile_source


def _compile(stmt: str, how: str = "sorry", args: str = "x: real, y: real", hyps: str = ""):
    given = f"    given({hyps})\n" if hyps else ""
    src = f"def f({args}):\n{given}    show({stmt})\n    assert {stmt}, by({how})\n"
    return compile_source(src, filename="t.py", theory_name="real")


class DivisionTest(unittest.TestCase):
    def test_power_under_division(self) -> None:
        for stmt in ("power(x, 2) / y >= 0", "1 / power(x, 2) >= 0", "power(x + y, 2) / (x * y) >= 0",
                     "sqrt(power(x, 2) / y) >= 0", "(power(x, 3) + 1) / 3 >= 0"):
            ct = _compile(stmt, hyps="h=0 < y")
            self.assertIn("real_divide", repr(ct.prop), stmt)

    def test_same_term_as_the_parser(self) -> None:
        a = _compile("x / y == x / (y + 1)").prop
        from holpy.syntax import parser
        self.assertEqual(a.arg1, parser.parse_term("(x::real) / (y::real)"))

    def test_numerals_unchanged(self) -> None:
        self.assertEqual(_compile("1 / 2 + 1 / 2 == 1", how="auto").check().hyps, ())
        self.assertEqual(_compile("x / 2 + x / 2 == x", how="auto").check().hyps, ())

    def test_nat_has_no_division(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            _compile("x / 2 == x", args="x: nat")
        self.assertIn("no division `/` on nat", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
