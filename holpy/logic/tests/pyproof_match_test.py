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

    def test_auto_closes_a_disjunction_by_one_disjunct(self) -> None:
        ct = build('''
def f(n: nat):
    show(n == 0 or 0 < n)
    match n:
        case 0:
            assert 0 == 0 or 0 < 0, by(auto)
        case Suc(m):
            assert m + 1 == 0 or 0 < m + 1, by(auto)
''', "real")
        self.assertEqual(ct.check().hyps, ())
        self.assertIn("disjunct", [sv for _, sv in ct.auto_steps])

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


class SelfCallTest(unittest.TestCase):
    """A self-call on a variable bound by the pattern is the induction hypothesis."""

    def test_structural_induction_on_nat(self) -> None:
        ct = build(PLUS0.replace("assert m + 1 + 0 == m + 1, by(auto)",
                                 "ih = f(m)\n            assert m + 1 + 0 == m + 1, by(auto, ih)"))
        self.assertEqual(ct.check().hyps, ())

    def test_induction_on_a_list(self) -> None:
        ct = build('''
def f(xs: "nat list"):
    show(append(xs, nil) == xs)
    match xs:
        case []:
            assert append(nil, nil) == nil, by(L.append_def_1)
        case [h, *t]:
            ih = f(t)
            assert append(cons(h, t), nil) == cons(h, append(t, nil)) == cons(h, t), by(L.append_def_2, ih)
''', "list")
        self.assertEqual(ct.check().hyps, ())

    def test_generalised_argument(self) -> None:
        ct = build('''
def f(n: nat, k: nat):
    show(n + k == k + n)
    match n:
        case 0:
            assert 0 + k == k + 0, by(auto)
        case Suc(m):
            ih = f(m, k + 1)
            assert m + 1 + k == k + (m + 1), by(linarith, ih)
''', "real")
        self.assertEqual(ct.check().hyps, ())

    def test_the_hypothesis_premise_is_reported_when_missing(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build('''
def f(n: nat, k: nat):
    given(h=k <= n)
    show(k <= n + 1)
    match n:
        case 0:
            assert k <= 0 + 1, by(linarith, h)
        case Suc(m):
            ih = f(m, k)
            assert k <= m + 1 + 1, by(linarith, h)
''', "real")
        self.assertIn("the induction hypothesis", str(cm.exception))
        self.assertIn("needs k <= m", str(cm.exception))

    def test_a_self_call_must_be_on_a_pattern_variable(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.replace("assert m + 1 + 0 == m + 1, by(auto)",
                                "ih = f(n)\n            assert m + 1 + 0 == m + 1, by(auto, ih)"))
        self.assertIn("two forms", str(cm.exception))

    def test_a_self_call_outside_a_match_is_refused_with_the_forms(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("def f(n: nat):\n    show(n + 0 == n)\n    ih = f(n)\n    assert n + 0 == n, by(ih)\n")
        self.assertIn("two forms", str(cm.exception))

    def test_citing_the_theorem_by_name_is_refused(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build("def f(n: nat):\n    show(n + 0 == n)\n    assert n + 0 == n, by(f)\n")
        self.assertIn("cannot cite itself", str(cm.exception))

    def test_the_inductive_match_is_the_first_statement(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(PLUS0.replace("    match n:", "    assert 0 == 0, by(auto)\n    match n:")
                  .replace("assert m + 1 + 0 == m + 1, by(auto)",
                           "ih = f(m)\n            assert m + 1 + 0 == m + 1, by(auto, ih)"))
        self.assertIn("first statement", str(cm.exception))

    def test_unsound_looking_proofs_are_still_rechecked_by_the_kernel(self) -> None:
        ct = build(PLUS0.replace("assert m + 1 + 0 == m + 1, by(auto)",
                                 "ih = f(m)\n            assert m + 1 + 0 == m + 1, by(auto, ih)"))
        from holpy.kernel.report import ProofReport
        rpt = ProofReport()
        ct.check(rpt)
        self.assertEqual(rpt.macros_eval, set())
        self.assertIn("induct", rpt.macros_expand)


STRONG = '''
def f(n: nat):
    show(n + 0 == n)
    decreasing(n)
    match n:
        case 0:
            assert 0 + 0 == 0, by(auto)
        case Suc(m):
            ih = f(m)
            assert m + 1 + 0 == m + 1, by(auto, ih)
'''


class DecreasingTest(unittest.TestCase):
    def test_strong_induction_on_a_measure(self) -> None:
        ct = build(STRONG, "real")
        self.assertEqual(ct.check().hyps, ())

    def test_a_self_call_that_does_not_decrease_is_refused(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(STRONG.replace("f(m)", "f(m + 1)"), "real")
        self.assertIn("must decrease the measure", str(cm.exception))
        self.assertIn("m + 1 < k", str(cm.exception))

    def test_the_natural_recursion_on_n_minus_one(self) -> None:
        for decl in ("assert 0 < n, by(linarith)\n        ", ""):
            ct = build('''
def strong_ok(n: nat):
    show(0 <= n)
    decreasing(n)
    if n == 0:
        assert 0 <= n, by(linarith)
    else:
        %sih = strong_ok(n - 1)
        assert 0 <= n, by(linarith)
''' % decl, "real")
            self.assertEqual(ct.check().hyps, ())

    def test_the_reason_can_be_given_on_the_call(self) -> None:
        ct = build(STRONG.replace("ih = f(m)", "ih = f(m, by(linarith))"), "real")
        self.assertEqual(ct.check().hyps, ())
        with self.assertRaises(PyProofError) as cm:
            build(STRONG.replace("ih = f(m)", "ih = f(m + 1, by(linarith))"), "real")
        self.assertIn("by(linarith) failed", str(cm.exception))

    def test_the_refusal_is_stated_in_the_authors_terms(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(STRONG.replace("f(m)", "f(m + 1)"), "real")
        msg = str(cm.exception)
        self.assertIn("to show: m + 1 < n", msg.replace("n + 1", "n + 1"))  # not in terms of k
        self.assertIn("facts tried", msg)
        self.assertIn("f(..., by(...))", msg)

    def test_the_measure_is_nat(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(STRONG.replace("decreasing(n)", "decreasing(n == 0)"), "real")
        self.assertIn("must be nat", str(cm.exception))

    def test_other_parameters_are_generalised(self) -> None:
        ct = build('''
def f(n: nat, k: nat):
    show(n + k == k + n)
    decreasing(n)
    match n:
        case 0:
            assert 0 + k == k + 0, by(auto)
        case Suc(m):
            ih = f(m, k + 1)
            assert m + 1 + k == k + (m + 1), by(linarith, ih)
''', "real")
        self.assertEqual(ct.check().hyps, ())


BYINDUCT = '''
def f(n: nat):
    show(n + 0 == n)
    assert 0 + 0 == 0, by(auto)
    for m in nat:
        if m + 0 == m:
            assert m + 1 + 0 == m + 1, by(auto)
    assert n + 0 == n, by({how})
'''


NONLINEAR = '''
def f(n: nat):
    show(n * n >= n)
    assert 0 * 0 >= 0, by(auto)
    assert n * n >= n, by({how})
'''


class ByInductTest(unittest.TestCase):
    def test_default_rule_and_named_rule(self) -> None:
        for how in ("induct(n)", "induct(L.nat_induct, n)"):
            ct = build(BYINDUCT.format(how=how), "real")
            self.assertEqual(ct.check().hyps, (), how)

    def test_a_missing_premise_is_printed(self) -> None:
        # a premise linear arithmetic cannot prove (a product of the induction variable)
        with self.assertRaises(PyProofError) as cm:
            build(NONLINEAR.format(how="induct(n)"), "real")
        self.assertIn("needs the premise", str(cm.exception))

    def test_an_omitted_premise_that_arithmetic_proves_is_reported(self) -> None:
        src = BYINDUCT.format(how="induct(n)").replace(
            "    for m in nat:\n        if m + 0 == m:\n            assert m + 1 + 0 == m + 1, by(auto)\n", "")
        ct = build(src, "real")
        self.assertEqual(ct.check().hyps, ())
        self.assertTrue(any("by linear arithmetic" in u for u in ct.uses))
        self.assertIn((5, "linarith (premise)"), ct.auto_steps)  # the line of the induct step

    def test_the_variable_must_be_in_the_claim_and_a_variable(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            build(BYINDUCT.format(how="induct(k)").replace("(n: nat)", "(n: nat, k: nat)"), "real")
        self.assertIn("does not mention 'k'", str(cm.exception))
        with self.assertRaises(PyProofError) as cm:
            build(BYINDUCT.format(how="induct(n + 1)"), "real")
        self.assertIn("is not one", str(cm.exception))


class PremiseByArithmeticTest(unittest.TestCase):
    def test_module_report_and_json_show_the_premise_the_search_proved(self) -> None:
        from holpy.logic.pyproof import compile_module
        from holpy.logic.tests import pyproof_fixture_premise as fx
        cm = compile_module(fx)
        self.assertEqual(cm.report["plus_zero"].status, "proved")
        self.assertTrue(any("linarith (premise)" in a for a in cm.report["plus_zero"].auto))
        self.assertTrue(any("by linear arithmetic" in u for u in cm["plus_zero"].result.uses))
        self.assertTrue(any(a["solver"] == "linarith (premise)" for a in cm["plus_zero"].full["auto"]))
        cm.check()  # the stored proof has the macro step spelled out and re-checks


class ExportTest(unittest.TestCase):
    def test_inductions_survive_export_and_reload(self) -> None:
        import importlib
        import tempfile
        from holpy.logic.pyproof import compile_module
        cm = compile_module(importlib.import_module("holpy.logic.tests.pyproof_fixture_match"))
        verdicts = cm.check()  # the exported JSON proofs are parsed back and kernel-checked
        self.assertIn("plus_zero_strong", verdicts)
        self.assertIn("by_induct_rule", verdicts)
        self.assertEqual({v.status for v in verdicts.values()}, {"checked"})
        self.assertTrue(all(not v.trusted for v in verdicts.values()))
        with tempfile.TemporaryDirectory() as d:
            self.assertTrue(cm.save(d).exists())


if __name__ == "__main__":
    unittest.main()
