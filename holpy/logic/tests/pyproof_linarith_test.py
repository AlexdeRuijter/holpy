"""by(linarith) with abs, max, min (case splits) and the constant-sequence limit."""

import unittest

from holpy.logic.pyproof import PyProofError, compile_source


def build(src: str, theory: str = "real"):
    return compile_source(src, filename="t.py", theory_name=theory)


def body(*lines: str, args: str = "x: real, y: real") -> str:
    return f"def f({args}):\n" + "".join(f"    {ln}\n" for ln in lines)


class AbsMaxMinTest(unittest.TestCase):
    def check(self, src: str) -> None:
        ct = build(src)
        self.assertEqual(ct.check().hyps, ())

    def test_abs_of_difference_with_itself(self) -> None:
        self.check(body("given(0 < e)", "show(abs(x - x) < e)",
                        "assert abs(x - x) < e, by(linarith)", args="x: real, e: real"))

    def test_abs_nonneg_and_triangle(self) -> None:
        self.check(body("show(0 <= abs(x))", "assert 0 <= abs(x), by(linarith)"))
        self.check(body("show(abs(x + y) <= abs(x) + abs(y))",
                        "assert abs(x + y) <= abs(x) + abs(y), by(linarith)"))

    def test_max_and_min(self) -> None:
        self.check(body("show(x <= max(x, y))", "assert x <= max(x, y), by(linarith)"))
        self.check(body("show(min(x, y) <= max(x, y))",
                        "assert min(x, y) <= max(x, y), by(linarith)"))
        self.check(body("show(max(x, y) + min(x, y) == x + y)",
                        "assert max(x, y) + min(x, y) == x + y, by(linarith)"))

    def test_max_and_min_on_nat(self) -> None:
        self.check(body("show(x <= max(x, y))", "assert x <= max(x, y), by(linarith)",
                        args="x: nat, y: nat"))
        self.check(body("show(min(x, y) <= x)", "assert min(x, y) <= x, by(linarith)",
                        args="x: nat, y: nat"))

    def test_false_claims_are_refused(self) -> None:
        for claim in ("max(x, y) <= x", "abs(x) <= x", "min(x, y) == x"):
            with self.assertRaises(PyProofError, msg=claim):
                build(body(f"show({claim})", f"assert {claim}, by(linarith)"))

    def test_split_is_kernel_checked_and_uses_classical_cases(self) -> None:
        ct = build(body("show(0 <= abs(x))", "assert 0 <= abs(x), by(linarith)"))
        rules = {i.rule for i in ct.export().items}
        self.assertTrue(rules & {"apply_theorem", "apply_theorem_for"})


class ConstantSequenceLimitTest(unittest.TestCase):
    def test_constant_sequence_has_a_limit_from_the_definition(self) -> None:
        ct = build('''
def const_limit(c: real):
    show(has_limit(lambda n: c, c))
    for e in real:
        if 0 < e:
            for n in nat:
                if 0 <= n:
                    assert abs(c - c) < e, by(linarith)
            assert any(all(abs(c - c) < e for n in nat if N <= n) for N in nat), by(witness=0)
    assert has_limit(lambda n: c, c), by(L.has_limit_def)
''', "limits")
        self.assertEqual(ct.check().hyps, ())
        self.assertEqual(ct.gaps, [])


if __name__ == "__main__":
    unittest.main()
