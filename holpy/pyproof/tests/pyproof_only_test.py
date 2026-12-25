"""``python -m holpy.pyproof check MODULE --only NAME --jobs N``."""

from __future__ import annotations

import contextlib
import io
import unittest

from holpy.pyproof import PyProofError, check_module, compile_module
from holpy.pyproof.check import _circle, _shares, main
from holpy.pyproof.tests import pyproof_fixture_circle as circle
from holpy.pyproof.tests import pyproof_fixture_only as fx
from holpy.pyproof.tests import pyproof_fixture_small as small


def run(*args: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = main(["check", *args])
    return code, out.getvalue(), err.getvalue()


class OnlyTest(unittest.TestCase):
    def test_the_other_proofs_are_left_out(self) -> None:
        cm = compile_module(fx, only=["uses_wrong"])
        self.assertEqual({i.name: i.status for i in cm.items},
                         {"first": "stated", "wrong": "stated", "uses_wrong": "proved"})
        self.assertEqual(cm["uses_wrong"].result.cites, ["first", "wrong"])
        verdicts = cm.check()
        self.assertEqual(verdicts["uses_wrong"].status, "checked")
        self.assertEqual(verdicts["wrong"].status, "assumed")
        for allow in (False, True):
            with self.assertRaisesRegex(PyProofError, "were left out"):
                cm.export(allow_unproved=allow)

    def test_definitions_are_there(self) -> None:
        cm = compile_module(fx, only=["twice_zero"])
        self.assertEqual(cm["twice"].status, "defined")
        self.assertEqual(cm["twice_zero"].status, "proved")

    def test_problems_of_the_named_theorems_only(self) -> None:
        self.assertEqual(check_module(fx, only=["uses_wrong", "last"]), [])
        problems = check_module(fx, only=["wrong"])
        self.assertEqual(len(problems), 1)
        self.assertTrue(problems[0].startswith("wrong: line "))

    def test_an_unknown_name(self) -> None:
        code, _, err = run(fx.__name__, "--only", "frist")
        self.assertEqual(code, 2)
        self.assertIn("has no theorem or definition `frist` (nearest: first", err)

    def test_the_command(self) -> None:
        code, out, _ = run(fx.__name__, "--only", "first", "--only", "last")
        self.assertEqual(code, 0)
        self.assertIn("(first, last; the theorems before as stated): ok", out)

    def test_several_processes(self) -> None:
        code, _, err = run(fx.__name__, "--jobs", "2")
        self.assertEqual(code, 1)
        self.assertIn("wrong: line ", err)
        self.assertNotIn("twice", err)

    def test_a_circle_across_processes(self) -> None:
        code, _, err = run(circle.__name__, "--jobs", "2")
        self.assertEqual(code, 1)
        self.assertIn("cite each other in a circle: one_way -> other_way -> one_way", err)
        self.assertEqual(run(circle.__name__)[0], 1)

    def test_circles(self) -> None:
        self.assertEqual(_circle({"a": ["b", "c"], "b": ["c"], "c": []}), [])
        self.assertEqual(_circle({"a": ["b"], "b": ["c"], "c": ["b"]}), ["b", "c", "b"])
        self.assertEqual(_circle({"a": ["a"]}), ["a", "a"])

    def test_shares(self) -> None:
        names = [("a", 9), ("b", 5), ("c", 4), ("d", 1)]
        self.assertEqual(_shares(names, 2), [["a", "d"], ["b", "c"]])
        self.assertEqual(_shares(names[:1], 4), [["a"]])

    def test_a_proof_that_does_not_read_back_is_named(self) -> None:
        cm = compile_module(small)
        cm.items[0].full["proof"][0]["args"] = "((("
        with self.assertRaisesRegex(PyProofError, "plus_zero: line .* does not read back"):
            cm.check()


if __name__ == "__main__":
    unittest.main()
