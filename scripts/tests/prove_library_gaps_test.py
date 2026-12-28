"""Tests for scripts/prove_library_gaps.py and the theorems it stores."""

from __future__ import annotations

import json
import os
import unittest

import scripts.check_library as check_library
import scripts.prove_library_gaps as prove_library_gaps
from holpy._paths import library_dir


class ProveLibraryGapsTest(unittest.TestCase):
    """The stored proofs are the ones the script builds, and they check."""

    @classmethod
    def setUpClass(cls) -> None:
        # As the command line does: without a limit one Z3 query that answers ``unknown``
        # (realderivative.lhospital) never returns and the replay of its theory hangs.
        check_library._set_z3_timeout(60)

    def test_new_theorems_are_stored_after_their_anchor(self) -> None:
        """Every theorem in NEW is in its theory file, right after the theorem it follows."""
        for thy, after, item in prove_library_gaps.NEW:
            with open(f"{library_dir()}/{thy}.json", encoding="utf-8") as f:
                names = [raw.get("name") for raw in json.load(f)["content"]]
            self.assertIn(item["name"], names)
            self.assertLess(names.index(after), names.index(item["name"]))

    def test_new_theorems_check_without_gaps(self) -> None:
        """The checker replays the new proofs (and finite_induct) with status ok."""
        by_theory: dict[str, set[str]] = {}
        for thy, _after, item in prove_library_gaps.NEW:
            if item["ty"] == "def":  # a helper definition has no proof to replay
                continue
            by_theory.setdefault(thy, set()).add(item["name"])
        # finite_induct was stored with a sorry before finite_rule_induct existed.
        by_theory["set"].add("finite_induct")
        for thy, names in by_theory.items():
            rows = [row for row in check_library.process_theory(thy) if row.name in names]
            self.assertEqual(sorted(row.name for row in rows), sorted(names))
            for row in rows:
                self.assertEqual(row.status, "ok", (thy, row.name, row.error_type))

    def test_pyproof_sourced_theorems_check_without_gaps(self) -> None:
        """Library theorems whose stored proof was compiled from scripts/library_pyproofs
        replay with status ok, and every one of them has its source there."""
        for thy in prove_library_gaps.PYPROOF_THEORIES:
            with open(f"{library_dir()}/{thy}.json", encoding="utf-8") as f:
                names = {raw["name"] for raw in json.load(f)["content"]
                         if raw.get("source", {}).get("module") == "scripts.library_pyproofs." + thy}
            with open(f"{os.path.dirname(prove_library_gaps.__file__)}/library_pyproofs/{thy}.py", encoding="utf-8") as f:
                has_proofs = "@theorem" in f.read()
            self.assertEqual(bool(names), has_proofs, thy)
            rows = [row for row in check_library.process_theory(thy) if row.name in names]
            self.assertEqual(sorted(row.name for row in rows), sorted(names))
            for row in rows:
                self.assertEqual((row.status, row.macros_eval), ("ok", ""), (thy, row.name))


if __name__ == "__main__":
    unittest.main()
