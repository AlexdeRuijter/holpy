"""``by(mp_arith)``: the case-split procedure as a justification, with the facts in scope.

The theory is the fixture of ``holpy/macros/tests/mp_arith_test.py`` (extended reals
defined by cases, as the max-plus library defines them), saved as a theory file so that
proof functions can be compiled against it.
"""

from __future__ import annotations

import copy
import json
import tempfile
import unittest
from pathlib import Path

import holpy
from holpy.kernel.report import ProofReport
from holpy.kernel import theory
from holpy.macros.tests.mp_arith_test import ITEMS
from holpy.pyproof import PyProofError, compile_source

THEORY = "pyproof_mp_arith_fixture"
_dir = None


def setUpModule() -> None:
    global _dir
    _dir = tempfile.TemporaryDirectory(prefix="pyproof_mp_arith_")
    data = {"name": THEORY, "imports": ["real"], "description": "extended reals for the by(mp_arith) tests",
            "content": copy.deepcopy(ITEMS)}
    (Path(_dir.name) / f"{THEORY}.json").write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    holpy.add_theory_path(_dir.name)


def tearDownModule() -> None:
    if _dir is not None:
        _dir.cleanup()


def build(src: str):
    return compile_source(src, filename="t.py", theory_name=THEORY)


def body(*lines: str, args: str = "u: ereal, v: ereal, w: ereal") -> str:
    return f"def f({args}):\n" + "".join(f"    {ln}\n" for ln in lines)


def plans(ct) -> list:
    return [it for it in ct.pt.export().items if it.rule == "mp_arith_plan"]


class ByMpArithTest(unittest.TestCase):
    def checked(self, src: str):
        ct = build(src)
        rpt = ProofReport()
        th = theory.check_proof(ct.pt.export(), rpt, no_gaps=True)
        self.assertEqual(th.hyps, ())
        self.assertEqual(rpt.macros_eval, set())  # expanded by the kernel, not trusted
        self.assertEqual((ct.gaps, sorted(ct.oracles)), ([], []))
        return ct

    def test_registered_by_default_and_stored_as_a_plan(self) -> None:
        ct = self.checked(body("show(ereal_max(u, v) == ereal_max(v, u))",
                               "assert ereal_max(u, v) == ereal_max(v, u), by(mp_arith)"))
        (step,) = plans(ct)
        self.assertTrue(step.args[0].startswith("auto-generated"))
        self.assertEqual(len(step.prevs), 0)

    def test_cited_facts_alone_when_they_suffice(self) -> None:
        ct = self.checked(body("given(h=u <= v, other=v <= w)", "show(ereal_max(u, v) == v)",
                               "assert ereal_max(u, v) == v, by(mp_arith, h)"))
        (step,) = plans(ct)
        self.assertEqual(len(step.prevs), 1)
        self.assertFalse(any("mp_arith" in u for u in ct.uses))

    def test_given_fact_in_scope_is_used_without_being_cited(self) -> None:
        ct = self.checked(body("given(u <= v, v <= w)", "show(ereal_max(u, v) == v)",
                               "assert ereal_max(u, v) == v, by(mp_arith)"))
        (step,) = plans(ct)
        self.assertEqual(len(step.prevs), 1)  # `v <= w` was dropped again
        (use,) = [u for u in ct.uses if "mp_arith" in u]
        self.assertIn("facts in scope", use)
        self.assertIn("u", use)
        self.assertNotIn("w", use)

    def test_branch_hypothesis_is_seen(self) -> None:
        # the pilot's case: inside `if u <= v:` the hypothesis had to be named and cited
        self.checked(body(
            "show(ereal_max(u, v) + w == ereal_max(u + w, v + w))",
            "assert (u <= v) | (v <= u), by(mp_arith, name='tot')",
            "if u <= v:",
            "    assert ereal_max(u, v) == v, by(mp_arith, name='mx')",
            "    assert u + w <= v + w, by(mp_arith, name='mono')",
            "    assert ereal_max(u + w, v + w) == v + w, by(mp_arith, mono, name='mxw')",
            "    assert ereal_max(u, v) + w == v + w == ereal_max(u + w, v + w), by(mx, mxw)",
            "elif v <= u:",
            "    assert ereal_max(u, v) == u, by(mp_arith, name='mx')",
            "    assert ereal_max(u + w, v + w) == u + w, by(mp_arith, name='mxw')",
            "    assert ereal_max(u, v) + w == u + w == ereal_max(u + w, v + w), by(mx, mxw)"))

    def test_facts_connected_through_another_fact(self) -> None:
        # `v <= w` shares no variable with the claim's u... it does through `u <= v`
        ct = self.checked(body("given(u <= v, v <= w)", "show(u <= w)",
                               "assert u <= w, by(mp_arith)"))
        (step,) = plans(ct)
        self.assertEqual(len(step.prevs), 2)

    def test_quantified_fact_in_scope_is_left_out_not_an_error(self) -> None:
        ct = self.checked(body("given(all(b(i) <= u for i in nat), u <= v)", "show(ereal_max(u, v) == v)",
                               "assert ereal_max(u, v) == v, by(mp_arith)",
                               args="u: ereal, v: ereal, b: Fn[nat, ereal]"))
        (step,) = plans(ct)
        self.assertEqual(len(step.prevs), 1)

    def test_failure_shows_the_counterexample_and_the_facts_given(self) -> None:
        with self.assertRaises(PyProofError) as err:
            build(body("given(v <= w)", "show(u <= v)", "assert u <= v, by(mp_arith)"))
        msg = str(err.exception)
        self.assertIn("counterexample", msg)
        self.assertIn("facts given to mp_arith", msg)
        self.assertIn("v ≤ w", msg.replace("<=", "≤"))


if __name__ == "__main__":
    unittest.main()
