"""``match`` as case analysis (and, with a self-call, induction)."""

import unittest

from holpy.logic.pyproof import PyProofError, compile_source

PLUS0 = '''
def f(n: nat):
    show(n + 0 == n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            assert m + 1 + 0 == m + 1, by(auto)
'''


def build(src: str, theory: str = "nat"):
    return compile_source(src, filename="t.py", theory_name=theory)


class MatchCasesTest(unittest.TestCase):
    def test_case_analysis_on_nat(self) -> None:
        ct = build(PLUS0)
        self.assertEqual(ct.check().hyps, ())

    def test_claims_in_the_suc_case_may_use_either_spelling(self) -> None:
        ct = build(PLUS0.replace("m + 1 + 0 == m + 1", "Suc(m) + 0 == Suc(m)"))
        self.assertEqual(ct.check().hyps, ())

    def test_assumptions_about_the_variable_are_carried_into_the_cases(self) -> None:
        ct = build('''
def f(n: nat, k: nat):
    given(h=n <= k)
    show(n <= k + 1)
    match n:
        case 0:
            assert 0 <= k + 1, by(auto)
        case Suc(m):
            assert m + 1 <= k + 1, by(linarith, h)
''', "real")
        self.assertEqual(ct.check().hyps, ())

    def test_nested_match_in_a_case(self) -> None:
        ct = build('''
def f(n: nat, k: nat):
    show(n + k == k + n)
    match n:
        case 0:
            match k:
                case 0:
                    assert 0 + 0 == 0 + 0, by(auto)
                case Suc(j):
                    assert 0 + (j + 1) == (j + 1) + 0, by(auto)
        case Suc(m):
            assert (m + 1) + k == k + (m + 1), by(auto)
''')
        self.assertEqual(ct.check().hyps, ())

    def test_missing_case_is_named(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.split("        case Suc")[0])
        self.assertIn("no case for Suc(", str(cm.exception))

    def test_bare_name_is_a_capture_error(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.replace("case Suc(m)", "case m"))
        self.assertIn("capture", str(cm.exception))
        self.assertIn("constructors are: 0, Suc(", str(cm.exception))

    def test_unknown_constructor_and_arity(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.replace("case Suc(m)", "case Succ(m)"))
        self.assertIn("not a constructor of nat", str(cm.exception))
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.replace("case Suc(m)", "case Suc(m, k)"))
        self.assertIn("takes 1 argument", str(cm.exception))

    def test_duplicate_case(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0 + "        case 0:\n            assert 0 + 0 == 0, by(auto)\n")
        self.assertIn("two cases", str(cm.exception))

    def test_match_must_end_the_proof(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0 + "    assert n + 0 == n, by(auto)\n")
        self.assertIn("last statement", str(cm.exception))

    def test_a_case_that_proves_another_claim(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.replace("assert 0 + 0 == 0, by(auto)", "assert 0 + 1 == 1, by(auto)"))
        self.assertIn("the case 0 ends with", str(cm.exception))

    def test_match_on_a_list_splits_nil_and_cons(self) -> None:
        with self.assertRaises(PyProofError) as cm:  # the cons case needs the induction hypothesis
            build('''
def f(xs: "nat list"):
    show(append(xs, nil) == xs)
    match xs:
        case []:
            assert append(nil, nil) == nil, by(L.append_def_1)
        case [h, *t]:
            assert append(cons(h, t), nil) == cons(h, t), by(L.append_def_2)
''', "list")
        self.assertIn("append_def_2", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
