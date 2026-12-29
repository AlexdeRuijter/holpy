"""Tests for ``python -m holpy.trust``."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from holpy import trust
from holpy.trust import Fact, Library

REPO_ROOT = Path(trust.__file__).resolve().parents[1]


def _line(id: int, rule: str, args: str = "", prevs: tuple[int, ...] = (), th: str = "") -> dict:
    return {"id": str(id), "rule": rule, "args": args, "prevs": [str(p) for p in prevs], "th": th}


def _thm(name: str, prop: str, proof: list[dict] | None = None, **vars: str) -> dict:
    item = {"ty": "thm", "name": name, "prop": prop, "vars": vars}
    if proof is not None:
        item.update(proof=proof, num_gaps=0)
    return item


#: a theory with one theorem of every kind
CONTENT = [
    _thm("bare", "A ⟶ A ∨ B", A="bool", B="bool"),
    _thm("cites_bare", "A ⟶ A ∨ B", [_line(0, "apply_theorem_for", "bare, {A: A, B: B}", th="⊢ A ⟶ A ∨ B")],
         A="bool", B="bool"),
    _thm("cites_twice", "A ⟶ A ∨ B", [_line(0, "apply_theorem_for", "cites_bare, {A: A, B: B}", th="⊢ A ⟶ A ∨ B")],
         A="bool", B="bool"),
    _thm("open", "A ⟶ B", [_line(0, "sorry", th="⊢ A ⟶ B")], A="bool", B="bool"),
    _thm("other", "A ⟶ B", [_line(0, "apply_theorem_for", "disjI1, {A: A, B: B}", th="⊢ A ⟶ A ∨ B")],
         A="bool", B="bool"),
    _thm("sound", "A ⟶ A", [_line(0, "assume", "A"), _line(1, "implies_intr", "A", (0,))],
         A="bool"),
    _thm("sum", "(2::nat) + 2 = 4", [_line(0, "nat_eval", "(2::nat) + 2 = 4")]),
    {"ty": "thm.ax", "name": "assumed", "prop": "A ⟶ B", "vars": {"A": "bool", "B": "bool"}},
    _thm("inhabited", "∃x::bool. x"),
    {"ty": "type.def", "name": "tiny", "args": [], "rep_type": "bool", "pred": "λx::bool. x",
     "witness": "inhabited", "abs": "mk_tiny", "rep": "dest_tiny"},
    _thm("uses_type", "mk_tiny (dest_tiny a) = a",
         [_line(0, "apply_theorem_for", "tiny_abs_rep, {a: a}", th="⊢ mk_tiny (dest_tiny a) = a")], a="tiny"),
]


class TrustTest(unittest.TestCase):
    """The report on a small theory, made once through the command line."""

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        cls.dir = Path(cls._tmp.name)
        (cls.dir / "kinds.json").write_text(json.dumps(
            {"name": "kinds", "imports": ["nat"], "description": "", "content": CONTENT}),
            encoding="utf-8")
        cls.saved = cls.dir / "saved" / "facts.json"
        cls.saved.parent.mkdir()
        cls.summary = cls.run_trust("kinds")
        cls.lib = Library.load(cls.saved)

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    @classmethod
    def run_trust(cls, *args: str) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ, PYTHONPATH=str(REPO_ROOT), PYTHONIOENCODING="utf-8")
        return subprocess.run(
            [sys.executable, "-W", "ignore", "-m", "holpy.trust", *args, "--path", str(cls.dir),
             "--save", str(cls.saved), "--jobs", "2"],
            cwd=cls.dir, env=env, capture_output=True, text=True, encoding="utf-8", check=False)

    def groups(self, name: str) -> dict[str, list[str]]:
        found = self.lib.groups("kinds." + name)
        found.pop("axiom", None)
        return found

    def test_each_kind_has_its_group(self) -> None:
        self.assertEqual(self.summary.returncode, 0, self.summary.stderr)
        self.assertEqual(self.groups("bare"), {"unproved": ["kinds.bare"]})
        self.assertEqual(self.groups("open"), {"sorry": ["kinds.open"]})
        self.assertEqual(self.groups("sound"), {})
        self.assertEqual(self.groups("sum"), {"oracle:nat_eval": ["kinds.sum"]})
        self.assertEqual(self.lib.groups("kinds.assumed"), {"axiom": ["kinds.assumed"]})

    def test_a_proof_of_another_statement_is_no_proof(self) -> None:
        self.assertEqual(self.groups("other"), {"failed": ["kinds.other"]})
        # the kernel does accept the proof, for what it proves
        self.assertEqual(self.lib.facts["kinds.other"].cites, ("logic_base.disjI1",))

    def test_citations_are_followed(self) -> None:
        self.assertEqual(self.groups("cites_twice"), {"unproved": ["kinds.bare"]})
        self.assertEqual(self.lib.way("kinds.cites_twice", "kinds.bare"),
                         ["kinds.cites_twice", "kinds.cites_bare", "kinds.bare"])

    def test_a_type_rests_on_its_witness(self) -> None:
        self.assertEqual(self.groups("uses_type"), {"unproved": ["kinds.inhabited"]})

    def test_a_theorem_that_only_a_macro_cites_is_found(self) -> None:
        """The stored lines of ``logic.disj_comm`` are macros; the axioms come from expanding."""
        self.assertIn("logic_base.disjE", self.lib.groups("logic.disj_comm")["axiom"])

    def test_forbid_sets_the_exit_code(self) -> None:
        result = self.run_trust("--theorem", "kinds.sum", "--forbid", "oracle")
        self.assertEqual(result.returncode, 1)
        self.assertIn("kinds.sum rests on oracle:nat_eval", result.stderr)
        result = self.run_trust("--theorem", "kinds.sound", "--forbid", "oracle")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_unknown_names_are_errors(self) -> None:
        for args in (["nothing_here"], ["--theorem", "kinds.nothing"]):
            self.assertEqual(self.run_trust(*args).returncode, 2)


class LibraryTest(unittest.TestCase):
    def test_the_last_word_goes_to_the_least_trusted(self) -> None:
        self.assertEqual(trust.verdict(["import:lean", "oracle:z3", "axiom"]), "oracle")
        self.assertEqual(trust.verdict(["oracle:z3", "sorry"]), "open")
        self.assertEqual(trust.verdict(["axiom"]), "kernel")

    def test_save_and_load(self) -> None:
        lib = Library({"t.a": Fact("t", "a", "proved", ("t.b",), ("z3",)),
                       "t.b": Fact("t", "b", "axiom")}, {"t": "0"})
        with tempfile.TemporaryDirectory() as tmp:
            lib.save(Path(tmp) / "f.json")
            self.assertEqual(Library.load(Path(tmp) / "f.json"), lib)


if __name__ == "__main__":
    unittest.main()
