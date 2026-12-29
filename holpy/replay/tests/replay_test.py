"""Tests for the independent checker and the export to it."""

from __future__ import annotations

import ast
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from holpy.replay import checker

REPO_ROOT = Path(checker.__file__).resolve().parents[2]

#: types 0 bool, 1 'a, 2 'a => bool, 3 'b; terms 0 p, 1 q (statements), 2 x :: 'a, 3 y :: 'a,
#: 4 P x for a predicate P, 5 z :: 'b, 6 p --> p
START = """\
ty c bool
ty v a
ty c fun 1 0
ty v b
tm v p 0
tm v q 0
tm v x 1
tm v y 1
tm v P 2
tm a 4 2
tm v z 3
""".splitlines()
P, Q, X, Y, PRED, PX, Z = range(7)


def check(*lines: str) -> checker.Checker:
    """Check START followed by ``lines``."""
    c = checker.Checker()
    c.read([*START, *lines])
    return c


class RulesTest(unittest.TestCase):
    """Every rule refuses what is not sound. A slip here would be a hole in the logic."""

    def refuses(self, message: str, *lines: str) -> None:
        with self.assertRaisesRegex(checker.Error, message):
            check(*lines)

    def shown(self, *lines: str) -> str:
        """The conclusion of the last step, read before the check for an unfinished proof."""
        c = checker.Checker()
        found = []
        for name in c.RULES:
            rule = getattr(c, "rule_" + name)
            setattr(c, "rule_" + name,
                    lambda *args, rule=rule: found.append(rule(*args)) or found[-1])
        with self.assertRaisesRegex(checker.Error, "has no end"):
            c.read([*START, *lines])
        hyps, concl = found[-1]
        return ", ".join(sorted(map(checker.show, hyps))) + " |- " + checker.show(concl)

    def test_a_proof(self) -> None:
        c = check("assume 0", "implies_intr 0 0", "ty c fun 0 0", "ty c fun 0 4",
                  "tm c implies 5", "tm a 7 0", "tm a 8 0", "qed refl 9")
        self.assertEqual(checker.show(c.theorems["refl"]), "(p --> p)")
        self.assertEqual(c.rests["refl"], frozenset())

    def test_a_hypothesis_cannot_be_left(self) -> None:
        self.refuses("a hypothesis is left", "assume 0", "qed wrong 0")

    def test_the_statement_is_compared(self) -> None:
        self.refuses("another statement", "given axiom ax 0", "theorem ax", "qed wrong 1")

    def test_only_statements_are_assumed(self) -> None:
        self.refuses("not a statement", "assume 2")
        self.refuses("not a statement", "given axiom ax 2")
        self.refuses("not a statement", "assume 0", "implies_intr 2 0")

    def test_modus_ponens_needs_the_premise(self) -> None:
        self.refuses("premise is another", "assume 0", "implies_intr 0 0", "assume 1",
                     "implies_elim 1 2")
        self.refuses("with implies", "assume 0", "implies_elim 0 0")

    def test_equality_rules_compare_their_terms(self) -> None:
        self.refuses("middle terms differ", "reflexive 0", "reflexive 1", "transitive 0 1")
        self.refuses("two directions", "assume 0", "implies_intr 0 0", "implies_intr 1 0",
                     "equal_intr 1 2")
        self.refuses("left side is another", "reflexive 0", "assume 1", "equal_elim 0 1")
        self.refuses("types do not fit", "reflexive 4", "reflexive 6", "combination 0 1")

    def test_a_variable_of_a_hypothesis_stays_free(self) -> None:
        self.refuses("in a hypothesis", "assume 5", "forall_intr 2 0")
        self.assertEqual(self.shown("assume 5", "forall_intr 3 0"), "(P x) |- (!y::'a. (P x))")
        # from x = y |- x = y to (%x. x) = (%x. y)
        self.refuses("in a hypothesis", "ty c fun 1 2", "tm c equals 4", "tm a 7 2", "tm a 8 3",
                     "assume 9", "abstraction 2 0")

    def test_only_a_variable_is_bound(self) -> None:
        self.refuses("only a variable", "reflexive 0", "forall_intr 5 0")

    def test_instances_of_a_statement_for_all(self) -> None:
        lines = ["tm b 0 1", "tm a 4 7", "tm l x 1 8", "ty c fun 2 0", "tm c all 4", "tm a 10 9",
                 "assume 11"]
        self.assertTrue(self.shown(*lines, "forall_elim 3 0").endswith("|- (P y)"))
        self.refuses("types do not fit", *lines, "forall_elim 6 0")
        self.refuses("not of the form", "assume 0", "forall_elim 0 0")

    def test_no_variable_is_captured(self) -> None:
        # (%x. %y. x) y is %y'. y, not the identity
        shown = self.shown("tm b 1 1", "tm l y 1 7", "tm l x 1 8", "tm a 9 3", "beta 10")
        self.assertTrue(shown.endswith("= (%y'::'a. y))"), shown)
        # and x := y in (%y. x) = (%y. x)
        shown = self.shown("tm l y 1 2", "reflexive 7", "inst 0 2 3")
        self.assertEqual(shown, " |- ((%y'::'a. y) = (%y'::'a. y))")

    def test_beta_needs_a_redex(self) -> None:
        self.refuses("not a closed redex", "beta 5")

    def test_open_terms_are_refused(self) -> None:
        loose = ["tm b 0 1", "tm a 4 7"]
        self.refuses("not a statement", *loose, "assume 8")
        self.refuses("not closed", *loose, "reflexive 7")
        self.refuses("closed term of its type", *loose, "assume 5", "inst 0 2 7")

    def test_a_bound_variable_keeps_its_type(self) -> None:
        self.refuses("types do not fit", "tm b 0 1", "tm l x 3 7")

    def test_instances_keep_types(self) -> None:
        self.refuses("closed term of its type", "assume 5", "inst 0 2 6")
        self.refuses("not a type variable", "assume 5", "inst_type 0 0 1")
        # the hypotheses change too
        self.assertEqual(self.shown("assume 5", "inst 0 2 3"), "(P y) |- (P y)")

    def test_instances_are_simultaneous(self) -> None:
        shown = self.shown("ty c fun 1 2", "tm v R 4", "tm a 7 2", "tm a 8 3", "assume 9",
                           "inst 0 2 3 3 2")
        self.assertTrue(shown.endswith("|- (R y x)"), shown)

    def test_variables_with_one_name_and_two_types_differ(self) -> None:
        shown = self.shown("tm v x 3", "assume 5", "forall_intr 7 0")
        self.assertEqual(shown, "(P x) |- (!x'::'b. (P x))")

    def test_constants_have_their_type(self) -> None:
        self.refuses("unknown constant", "tm c c 0")
        self.refuses("does not have this type", "const c 0", "tm c c 1")
        self.refuses("does not have this type", "tm c equals 0")
        self.refuses("declared twice", "const c 0", "const c 0")
        self.refuses("declared twice", "const equals 0")

    def test_types_have_their_arguments(self) -> None:
        self.refuses("unknown type", "ty c list 0")
        self.refuses("wrong number", "type list 1", "ty c list")
        self.refuses("declared twice", "type bool 0")

    def test_names_are_used_once(self) -> None:
        self.refuses("two theorems", "given axiom ax 0", "given axiom ax 1")
        self.refuses("no theorem", "theorem later", "given axiom later 0")

    def test_numbers(self) -> None:
        for line in ("assume 99", "assume -1", "assume x", "assume", "assume 0 1", "nonsense 0",
                     "tm b -1 0", "tm q x 0", "ty q x"):
            self.refuses("^line 12: ", line)

    def test_steps_do_not_outlive_their_proof(self) -> None:
        self.refuses("no number 0", "given axiom ax 0", "theorem ax", "qed again 0",
                     "symmetric 0")
        self.refuses("without steps", "qed nothing 0")
        self.refuses("has no end", "reflexive 0")

    def test_what_a_theorem_rests_on(self) -> None:
        c = check("given axiom ax 0", "given import:lean im 1", "theorem ax", "qed one 0",
                  "theorem one", "qed two 0", "theorem im", "qed three 1")
        self.assertEqual(c.rests["two"], {"ax"})
        self.assertEqual(c.rests["three"], {"im"})


class IndependenceTest(unittest.TestCase):
    def test_the_checker_imports_only_the_standard_library(self) -> None:
        tree = ast.parse(Path(checker.__file__).read_text(encoding="utf-8"))
        found = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                found |= {a.name.split(".")[0] for a in node.names}
            elif isinstance(node, ast.ImportFrom):
                self.assertEqual(node.level, 0)
                found.add((node.module or "").split(".")[0])
        self.assertLessEqual(found, set(sys.stdlib_module_names) | {"__future__"})


class ExportTest(unittest.TestCase):
    """From a stored proof to a checked file, through the command line."""

    def run_replay(self, *args: str, cwd: str) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ, PYTHONPATH=str(REPO_ROOT), PYTHONIOENCODING="utf-8")
        return subprocess.run([sys.executable, "-W", "ignore", "-m", "holpy.replay", *args],
                              cwd=cwd, env=env, capture_output=True, text=True, encoding="utf-8",
                              check=False)

    def test_a_folder_stands_alone(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            made = self.run_replay("export", "nat.add_comm", "-o", "out", cwd=tmp)
            self.assertEqual(made.returncode, 0, made.stderr)
            out = Path(tmp) / "out"
            self.assertEqual({p.name for p in out.iterdir()},
                             {"proof.txt", "checker.py", "README.md"})
            result = subprocess.run([sys.executable, "-I", "checker.py", "proof.txt",
                                     "--statements"], cwd=out, capture_output=True, text=True,
                                    encoding="utf-8", check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("((x + y) = (y + x))    for x :: nat, y :: nat", result.stdout)
            self.assertIn("It uses 3 rules of definitions", result.stdout)
            self.assertNotIn("unproved", result.stdout)

            # only what the theorem needs is in it
            text = (out / "proof.txt").read_text(encoding="utf-8")
            self.assertNotIn("nat_times", text)

            # one changed step is found
            lines = text.splitlines()
            at = max(i for i, line in enumerate(lines) if line.startswith("implies_elim"))
            a, b = re.findall(r"\d+", lines[at])
            lines[at] = f"implies_elim {b} {a}"
            (out / "proof.txt").write_text("\n".join(lines), encoding="utf-8")
            result = subprocess.run([sys.executable, "-I", "checker.py", "proof.txt"], cwd=out,
                                    capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 1)
            self.assertIn("NOT ACCEPTED", result.stderr)

            again = self.run_replay("export", "nat.add_comm", "-o", "out", cwd=tmp)
            self.assertEqual(again.returncode, 2)

    def test_a_type_definition(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            made = self.run_replay("export", "rat.rat_abs_rep", "topology.topology_abs_rep",
                                   "-o", "out", cwd=tmp)
            self.assertEqual(made.returncode, 0, made.stderr)
            text = (Path(tmp) / "out" / "proof.txt").read_text(encoding="utf-8")
            self.assertRegex(text, r"(?m)^qed rat/inhabited \d+$")
            self.assertRegex(text, r"(?m)^typedef \d+ \d+ \d+ rat/inhabited$")
            self.assertRegex(text, r"(?m)^typedef \d+ \d+ \d+ topology/inhabited$")

    def test_whole_theories(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            result = self.run_replay("library", "logic", "--jobs", "2", cwd=tmp)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Taken without proof: axiom 18", result.stdout)

    def test_a_wrong_stored_proof_is_not_written(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            line = {"id": "0", "rule": "apply_theorem_for", "args": "disjI1, {A: A, B: B}",
                    "prevs": [], "th": ""}
            item = {"ty": "thm", "name": "wrong", "prop": "A ⟶ B", "num_gaps": 0,
                    "vars": {"A": "bool", "B": "bool"}, "proof": [line]}
            (Path(tmp) / "mine.json").write_text(json.dumps(
                {"name": "mine", "imports": ["logic"], "description": "", "content": [item]}),
                encoding="utf-8")
            result = self.run_replay("export", "mine.wrong", "-o", "out", "--path", tmp, cwd=tmp)
            self.assertEqual(result.returncode, 1)
            self.assertIn("not the stated", result.stderr)
            self.assertFalse((Path(tmp) / "out").exists())


if __name__ == "__main__":
    unittest.main()
