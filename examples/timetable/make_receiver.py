"""Pack what a receiver needs into one file that runs without holpy.

    python make_receiver.py timetable-receiver.pyz

The file has the separate checker of holpy, the reader of a network, receive.py and
`reference.txt`: every definition and every statement without proof of holpy's theory `real` and of
theory.py, in the format of the checker.  `python -m zipfile -e` unpacks it, to read.
"""

from __future__ import annotations

import hashlib
import io
import sys
import tempfile
import zipfile
from pathlib import Path

import holpy
from holpy.kernel import theory as kernel_theory
from holpy.logic import basic
from holpy.pyproof import compile_module
from holpy.replay import checker, export

import theory

HERE = Path(__file__).parent


def reference() -> str:
    """The definitions and the given statements, without the proved theorems."""
    out = io.StringIO()
    writer = export.Writer(out)
    with tempfile.TemporaryDirectory() as scratch:
        compile_module(theory, name="timetable_theory").save(scratch)
        holpy.add_theory_path(scratch)
        for name in basic.get_import_order(["timetable_theory"]):
            for item, before in export._snapshots(name):
                if item.ty == "thm" and item.proof:
                    continue
                kernel_theory.thy = before
                entries = export._entries(item, name)
                kernel_theory.thy.unchecked_extend(item.get_extension())
                for ext in item.get_extension():
                    if ext.is_tconst():
                        writer.declare_type(ext.name)
                    elif ext.is_constant():
                        writer.declare_constant(ext.name)
                for entry in entries:
                    writer.entry(entry)
    return out.getvalue()


def make(file: Path) -> str:
    """Write the file; its SHA-256.  The same sources give the same file."""
    parts = {
        "__main__.py": (HERE / "receive.py").read_text(encoding="utf-8"),
        "checker.py": Path(checker.__file__).read_text(encoding="utf-8"),
        "network.py": (HERE / "network.py").read_text(encoding="utf-8"),
        "reference.txt": reference(),
        "VERSION": f"holpy {holpy.__version__}\n",
    }
    with zipfile.ZipFile(file, "w") as pack:
        for name, text in parts.items():
            info = zipfile.ZipInfo(name)  # with a fixed date
            info.compress_type = zipfile.ZIP_STORED  # compressed bytes depend on the zlib version
            pack.writestr(info, text.encode("utf-8"))
    return hashlib.sha256(file.read_bytes()).hexdigest()


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python make_receiver.py FILE.pyz")
    print(f"{make(Path(sys.argv[1]))}  {sys.argv[1]}")
