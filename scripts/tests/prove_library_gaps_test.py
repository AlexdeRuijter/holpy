"""Tests for scripts/prove_library_gaps.py and the theorems it stores."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import scripts.check_library as check_library
import scripts.prove_library_gaps as prove_library_gaps
from holpy._paths import library_dir

SOURCES = Path(prove_library_gaps.__file__).parent / "library_pyproofs"


def new_theorems() -> dict[str, set[str]]:
    """The theorems in NEW by theory; a helper definition has no proof to replay."""
    out: dict[str, set[str]] = {}
    for thy, _after, item in prove_library_gaps.NEW:
        if item["ty"] != "def":
            out.setdefault(thy, set()).add(item["name"])
    # finite_induct was stored with a sorry before finite_rule_induct existed.
    out["set"].add("finite_induct")
    return out


def theories() -> list[str]:
    """The theories to replay, those with the longest sources first: tests that run in parallel
    then do not wait for a long one that starts last."""
    def size(thy: str) -> int:
        file = SOURCES / f"{thy}.py"
        return file.stat().st_size if file.exists() else 0

    return sorted({*prove_library_gaps.PYPROOF_THEORIES, *new_theorems()},
                  key=lambda thy: (-size(thy), thy))


def test_new_theorems_are_stored_after_their_anchor() -> None:
    """Every theorem in NEW is in its theory file, right after the theorem it follows."""
    stored: dict[str, list[str]] = {}
    for thy, after, item in prove_library_gaps.NEW:
        if thy not in stored:
            with open(f"{library_dir()}/{thy}.json", encoding="utf-8") as f:
                stored[thy] = [raw.get("name") for raw in json.load(f)["content"]]
        names = stored[thy]
        assert item["name"] in names
        assert names.index(after) < names.index(item["name"])


@pytest.mark.parametrize("thy", theories())
def test_stored_theorems_check_without_gaps(thy: str) -> None:
    """The new theorems of a theory (and finite_induct) replay with status ok. So do those whose
    stored proof was compiled from scripts/library_pyproofs, without a macro that is evaluated
    on trust, and every one of them has its source there."""
    # As the command line does: without a limit one Z3 query that answers ``unknown``
    # (realderivative.lhospital) never returns and the replay of its theory hangs.
    check_library._set_z3_timeout(60)
    new = new_theorems().get(thy, set())
    compiled: set[str] = set()
    if thy in prove_library_gaps.PYPROOF_THEORIES:
        with open(f"{library_dir()}/{thy}.json", encoding="utf-8") as f:
            compiled = {raw["name"] for raw in json.load(f)["content"]
                        if raw.get("source", {}).get("module") == "scripts.library_pyproofs." + thy}
        has_proofs = "@theorem" in (SOURCES / f"{thy}.py").read_text(encoding="utf-8")
        assert bool(compiled) == has_proofs
    rows = [row for row in check_library.process_theory(thy) if row.name in new | compiled]
    assert sorted(row.name for row in rows) == sorted(new | compiled)
    for row in rows:
        assert row.status == "ok", (row.name, row.error_type)
        if row.name in compiled:
            assert row.macros_eval == "", row.name
