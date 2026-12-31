"""Tests for the statements with their definitions, and for the three formats."""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

from holpy.reader.__main__ import main
from holpy.reader.latex import Link, Notation
from holpy.reader.library import DATATYPE, DEFINED, RECURSIVE, SMALLEST, UNDEFINED, Reader
from holpy.reader.write import after


class LibraryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.reader = Reader()

    def test_the_definitions_behind_a_statement(self) -> None:
        shown = self.reader.theorem("ergodic", "birkhoff")
        self.assertEqual(len(shown.statement.assumptions), 2)
        self.assertTrue(shown.proof)
        self.assertIn("ergodic.measure_preserving", shown.uses)
        behind = {m.key: m for m in after(self.reader.glossary, shown.uses)}
        self.assertIn("ergodic.measure_map", behind)  # only in the definition of the other
        self.assertEqual(behind["ergodic.measure_map"].kind, DEFINED)

    def test_definitions_go_from_simple_to_complex(self) -> None:
        shown = self.reader.theorem("ergodic", "birkhoff")
        steps = after(self.reader.glossary, shown.uses)
        self.assertEqual(list(steps.values()), sorted(steps.values()))
        done: set[str] = set()
        for meaning, step in steps.items():
            with self.subTest(meaning.key):
                self.assertLessEqual(set(meaning.uses) - {meaning.key}, done)
                self.assertEqual(step == 1, not set(meaning.uses) - {meaning.key})
            done.add(meaning.key)

    def test_the_kinds_of_definition(self) -> None:
        self.reader.load("transcendentals")
        kinds = {name: self.reader.glossary[self.reader._constant(name, name)].kind
                 for name in ("real_divide", "real_inverse", "nat_nat_power", "finite")}
        self.assertEqual(kinds, {"real_divide": DEFINED, "real_inverse": UNDEFINED,
                                 "nat_nat_power": RECURSIVE, "finite": SMALLEST})
        self.assertEqual(self.reader.glossary[self.reader._type("list")].kind, DATATYPE)

    def test_a_statement_without_a_proof_is_marked(self) -> None:
        found = [self.reader.theorem("real", name) for name in self.reader.names("real")]
        self.assertTrue(any(s.proof for s in found))
        self.assertTrue(any(not s.proof for s in found))

    def test_a_note_names_theorems_that_exist(self) -> None:
        for name, entry in Notation.load().constants.items():
            for key in entry.by:
                with self.subTest(name, by=key):
                    self.reader.theorem(*key.split("."))


    def test_a_link_says_how_the_definition_differs(self) -> None:
        self.reader.load("set")
        image, finite = (self.reader.glossary[self.reader._constant(name, name)].link
                         for name in ("image", "finite"))
        self.assertEqual(image.words, "the same definition")
        self.assertTrue(finite.words.startswith("here: "))
        with self.assertRaises(ValueError):
            Link("a page", "javascript:alert(1)")


class CommandTest(unittest.TestCase):
    def run_main(self, *argv: str) -> str:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(main(argv), 0)
        return out.getvalue()

    def test_formats(self) -> None:
        wanted = "nat.add_comm"
        self.assertIn("### `nat.add_comm`", self.run_main(wanted))
        self.assertIn(r"\begin{document}", self.run_main(wanted, "--format", "tex"))
        page = self.run_main(wanted, "--format", "html", "--title", "A < B")
        self.assertIn("<title>A &lt; B</title>", page)
        self.assertNotIn("@@", page)

    def test_a_list_with_text(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            entries, out = Path(folder, "list.json"), Path(folder, "out.html")
            entries.write_text(json.dumps([{"title": "Sums", "text": "</script>50% & more",
                                            "theorems": ["nat.add_comm", "nat.add_assoc"]}]))
            self.run_main("--list", str(entries), "-o", str(out))
            data = out.read_text(encoding="utf-8").split('id="data">')[1].split("</script>")[0]
            entry = json.loads(data)["entries"][0]
            self.assertEqual(entry["text"], "</script>50% & more")
            self.assertEqual([t["key"] for t in entry["theorems"]],
                             ["nat.add_comm", "nat.add_assoc"])
            self.assertIn(r"50\% \& more", self.run_main("--list", str(entries), "--format", "tex"))

    def test_a_wrong_name(self) -> None:
        for wanted in ("nat.no_such_theorem", "no_such_theory"):
            err = io.StringIO()
            with self.subTest(wanted), contextlib.redirect_stderr(err), \
                    self.assertRaises(SystemExit):
                main([wanted])
            self.assertIn("no such theo", err.getvalue())


if __name__ == "__main__":
    unittest.main()
