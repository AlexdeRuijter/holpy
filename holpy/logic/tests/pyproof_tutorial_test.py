"""Run the code cells of ``docs/tutorial/pyproof.ipynb`` and compare with its stored outputs.

The notebook is read as JSON and its cells are executed in order in one namespace, so the
test needs neither Jupyter nor a kernel. Cells tagged ``install`` are skipped, ``%%writefile``
cells write their module into a temporary directory, and cells that depend on the max-plus
repository are run but their output is not compared (they print a skip notice without it).
"""

from __future__ import annotations

import ast
import contextlib
import io
import json
import linecache
import re
import os
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

from holpy.syntax.settings import settings

NOTEBOOK = Path(__file__).resolve().parents[3] / "docs" / "tutorial" / "pyproof.ipynb"
FLAGS = __import__("__future__").annotations.compiler_flag


def stored_text(cell: dict[str, Any]) -> str:
    out = []
    for o in cell.get("outputs", []):
        if o["output_type"] == "stream" and o["name"] == "stdout":
            out.append("".join(o["text"]))
        elif o["output_type"] == "execute_result":
            out.append("".join(o["data"]["text/plain"]) + "\n")
    return "".join(out)


def comparable(text: str) -> str:
    """The text with the failure message of the ``auto.solve`` solver left out: it is the
    message of whichever registered macro tried the claim last, so it depends on which
    modules the process has loaded (running the macro tests first changes it)."""
    return re.sub(r"(auto\.solve: )[^\n]*", r"\1...", text).strip()


def run_cell(source: str, filename: str, ns: dict[str, Any]) -> str:
    """Execute like IPython: statements, then display the value of a final expression."""
    linecache.cache[filename] = (len(source), None, source.splitlines(True), filename)
    tree = ast.parse(source, filename)
    last = None
    if tree.body and isinstance(tree.body[-1], ast.Expr):
        last = ast.Expression(tree.body.pop().value)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        exec(compile(tree, filename, "exec", flags=FLAGS, dont_inherit=True), ns)
        if last is not None:
            value = eval(compile(last, filename, "eval", flags=FLAGS, dont_inherit=True), ns)
            if value is not None:
                print(repr(value))
    return buf.getvalue()


@unittest.skipUnless(NOTEBOOK.exists(), "tutorial notebook not in this checkout")
class PyProofTutorialTest(unittest.TestCase):
    def test_notebook_cells_run_and_outputs_match(self) -> None:
        cells = json.loads(NOTEBOOK.read_text(encoding="utf-8"))["cells"]
        ns: dict[str, Any] = {"__name__": "__main__"}
        unicode_before = settings.unicode
        cwd = os.getcwd()
        with tempfile.TemporaryDirectory() as tmp:
            os.chdir(tmp)
            sys.path.insert(0, tmp)
            try:
                for i, cell in enumerate(cells):
                    if cell["cell_type"] != "code":
                        continue
                    if "install" in cell.get("metadata", {}).get("tags", []):
                        continue
                    source = "".join(cell["source"])
                    if source.startswith("%%writefile "):
                        name, _, body = source[len("%%writefile "):].partition("\n")
                        Path(tmp, name.strip()).write_text(body, encoding="utf-8")
                        continue
                    with self.subTest(cell=i):
                        got = run_cell(source, os.path.join(tmp, f"cell_{i}.py"), ns)
                        if "have_max_plus" not in source:
                            self.assertEqual(comparable(got), comparable(stored_text(cell)))
            finally:
                os.chdir(cwd)
                sys.path.remove(tmp)
                for name in [m for m in sys.modules if m.startswith("tutorial_")]:
                    del sys.modules[name]
                settings.unicode = unicode_before


if __name__ == "__main__":
    unittest.main()
