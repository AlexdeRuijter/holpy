"""Which library theorems without a proof a kernel-checked proof rests on."""

import unittest

from holpy.logic.pyproof import check_module, compile_module, compile_source
from holpy.logic.pyproof.check import main
from holpy.logic.tests import pyproof_fixture_assume as fx


class AssumptionsTest(unittest.TestCase):
    def test_cited_theorem_without_proof_is_listed(self) -> None:
        ct = compile_source('''
def sup_use(S: Set[real]):
    given((~(S == set())) & any(all(x <= u for x in S) for u in real))
    show(any(has_sup(S, l) for l in real))
    assert any(has_sup(S, l) for l in real), by(L.sup_exists)
''', filename="t.py", theory_name="realset")
        got = {a.name: a.status for a in ct.assumptions()}
        self.assertEqual(got, {"sup_exists": "no proof"})

    def test_self_contained_proof_reports_nothing(self) -> None:
        ct = compile_source('''
def twice(n: nat):
    show(n + n == 2 * n)
    assert n + n == 2 * n, by(auto)
''', filename="t.py", theory_name="nat")
        self.assertEqual(ct.assumptions(), ())

    def test_linarith_on_reals_reports_field_axioms(self) -> None:
        ct = compile_source('''
def lin(x: real, y: real):
    given(x <= y)
    show(x <= y + 1)
    assert x <= y + 1, by(linarith)
''', filename="t.py", theory_name="real")
        names = {a.name for a in ct.assumptions()}
        self.assertIn("real_add_assoc", names)

    def test_module_report_and_json(self) -> None:
        cm = compile_module(fx)
        self.assertTrue(cm.report["lin_step"].assumptions)
        self.assertIn("assumes:", str(cm.report))
        self.assertTrue(cm["lin_step"].full["assumptions"])
        self.assertNotIn("assumes", str(cm.report["twice"].assumptions))
        self.assertEqual(cm["twice"].full["assumptions"], [])

    def test_check_lists_them_and_the_flag_makes_them_problems(self) -> None:
        info: list[str] = []
        self.assertEqual(check_module(fx, info=info), [])
        self.assertTrue(any(line.startswith("lin_step: assumes real_") for line in info))
        self.assertFalse(any(line.startswith("twice:") for line in info))
        problems = check_module(fx, no_assumptions=True)
        self.assertTrue(problems and all(p.startswith("lin_step: assumes") for p in problems))
        self.assertEqual(main(["check", fx.__name__]), 0)
        self.assertEqual(main(["check", fx.__name__, "--no-assumptions"]), 1)


if __name__ == "__main__":
    unittest.main()
