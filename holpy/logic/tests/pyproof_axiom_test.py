"""``by(axiom)``: a whole statement with no proof intended, listed by every report."""

import unittest

from holpy.logic.pyproof import PyProofError, check_module, compile_module, compile_source
from holpy.logic.pyproof.check import main
from holpy.logic.pyproof.inherited import _status
from holpy.logic.tests import pyproof_fixture_axiom as fx
from holpy.server import items


class AxiomTest(unittest.TestCase):
    def test_status_is_axiom_not_conditional(self) -> None:
        cm = compile_module(fx)
        ct = cm["half_pos"].result
        self.assertEqual((ct.status, ct.conditional, ct.is_axiom), ("axiom", False, True))
        self.assertEqual([g.kind for g in ct.gaps], ["axiom"])
        # citing it gives a proved theorem (the axiom is the assumption, not a debt)
        self.assertEqual(cm["uses_half"].result.status, "proved")
        self.assertEqual(cm.report["uses_half"].status, "proved")
        self.assertEqual(cm.check()["uses_half"].oracles, ())

    def test_every_report_lists_it_in_its_own_group(self) -> None:
        cm = compile_module(fx)
        self.assertEqual(list(cm.report["half_pos"].groups), ["axiom"])
        direct = cm.report["uses_half"].groups["axiom"]
        self.assertEqual((direct[0]["through"], direct[0]["where"]), ("half_pos", "gap in half_pos"))
        deep = cm.report["uses_uses_half"].groups["axiom"]  # transitive
        self.assertEqual(deep[0]["through"], "half_pos")
        self.assertEqual(cm["uses_uses_half"].full["rests_on_sources"]["axiom"][0]["through"],
                         "half_pos")
        self.assertIn("rests on axiom", str(cm.report))

    def test_export_is_a_statement_without_proof_and_reloads_as_axiom(self) -> None:
        data = compile_module(fx).export()
        item = next(i for i in data["content"] if i["name"] == "half_pos")
        self.assertEqual(item["ty"], "thm.ax")
        self.assertNotIn("proof", item)
        loaded = items.parse_item(dict(item))
        self.assertEqual(loaded.ty, "thm.ax")
        self.assertEqual(_status(loaded), "axiom")
        used = next(i for i in data["content"] if i["name"] == "uses_half")
        self.assertEqual(used["ty"], "thm")
        self.assertTrue(used["proof"])  # proved, citing the axiom

    def test_check_passes_with_axioms_and_prints_them(self) -> None:
        info: list[str] = []
        self.assertEqual(check_module(fx, info=info), [])
        self.assertTrue(any(line.startswith("uses_half: rests on axiom") for line in info))
        problems = check_module(fx, no_assumptions=True)
        self.assertTrue(problems and all("assumes axiom half_pos" in p or p.startswith("half_pos")
                                         for p in problems))
        self.assertEqual(main(["check", fx.__name__]), 0)
        self.assertEqual(main(["check", fx.__name__, "--no-assumptions"]), 1)

    def test_axiom_inside_a_longer_proof_is_an_error(self) -> None:
        src = '''
def f(x: real):
    given(0 < x)
    show(0 < x / 2)
    assert 0 < x, by(axiom)
    assert 0 < x / 2, by(auto)
'''
        with self.assertRaises(PyProofError) as ctx:
            compile_source(src, filename="t.py", theory_name="realset")
        msg = str(ctx.exception)
        self.assertIn("an axiom is a whole statement", msg)
        self.assertIn("by(sorry)", msg)
        self.assertIn("by(hol_light", msg)

    def test_the_claim_must_be_the_statement(self) -> None:
        src = '''
def f(x: real):
    given(0 < x)
    show(0 < x / 2)
    assert 0 < x, by(axiom)
'''
        with self.assertRaises(PyProofError) as ctx:
            compile_source(src, filename="t.py", theory_name="realset")
        self.assertIn("must be the statement shown", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
