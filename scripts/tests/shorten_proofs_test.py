"""Tests for scripts/shorten_proofs.py."""

from __future__ import annotations

import json
import unittest

import scripts.shorten_proofs as shorten_proofs
from holpy._paths import library_dir
from holpy.kernel.type import NatType
from holpy.logic import basic, context

LONG = [  # c + (a + b) = c + (b + a), step by step
    {"id": "0", "rule": "apply_theorem_for", "args": "add_comm, {x: a, y: b}", "prevs": [], "th": ""},
    {"id": "1", "rule": "reflexive", "args": "λx::nat. c + x", "prevs": [], "th": ""},
    {"id": "2", "rule": "combination", "args": "", "prevs": ["1", "0"], "th": ""},
    {"id": "3", "rule": "symmetric", "args": "", "prevs": ["2"], "th": ""},
    {"id": "4", "rule": "symmetric", "args": "", "prevs": ["3"], "th": ""},
]
VARS = {"a": NatType, "b": NatType, "c": NatType}


class ShortenProofsTest(unittest.TestCase):
    def test_a_long_proof_gets_shorter_and_expands_to_primitive_rules(self) -> None:
        basic.load_theory("nat")
        with context.fresh_context(vars=VARS):
            lines = [dict(line) for line in LONG]
            th, _rpt, _prf = shorten_proofs.check(lines)
            out = shorten_proofs.shorten("t", lines, VARS)
            self.assertEqual(out.status, "shorter", out.note)
            self.assertLess(out.after, out.before)
            self.assertGreater(out.primitive, 0)
            self.assertEqual(shorten_proofs.check(out.lines)[0], th)
        self.assertEqual(lines[0], LONG[0])  # the input is not changed

    def test_gaps_and_broken_proofs_stay(self) -> None:
        basic.load_theory("nat")
        gap = [{"id": "0", "rule": "sorry", "args": "", "prevs": [], "th": "⊢ a = b"}]
        self.assertEqual(shorten_proofs.shorten("t", gap, VARS).status, "skipped")
        broken = [{"id": "0", "rule": "reflexive", "args": "a", "prevs": [], "th": "⊢ a = b"}]
        self.assertEqual(shorten_proofs.shorten("t", broken, VARS).status, "skipped")

    def test_stored_proofs_are_already_short(self) -> None:
        """Nothing is left to do for the library, and each expansion checks."""
        for thy in ("logic_base", "card", "realset"):
            data = json.loads((library_dir() / f"{thy}.json").read_text(encoding="utf-8"))
            outcomes = shorten_proofs.run_shard(thy, 0, 1)
            self.assertEqual(len(outcomes), sum(bool(x.get("proof")) for x in data["content"]))
            for o in outcomes.values():
                self.assertEqual((o.status, o.primitive > 0), ("kept", True), (thy, o.name, o.note))


if __name__ == "__main__":
    unittest.main()
