"""Write stored statements in LaTeX: ``python -m holpy.reader realset limits.has_limit_add``.

See ``docs/reader.md``.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

import holpy
from holpy.reader.latex import Notation
from holpy.reader.library import Reader, read
from holpy.reader.write import Entry, latex, markdown, page


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m holpy.reader",
        description="Write the stored statements in LaTeX, with the definitions that they use.")
    parser.add_argument("wanted", nargs="*", metavar="THEORY[.THEOREM]",
                        help="a theorem, or a theory for all of its theorems")
    parser.add_argument("--list", type=Path, metavar="FILE",
                        help='a JSON list of {"title", "text", "label", "theorems"}: theorems to '
                             "read together, with what a person says about them")
    parser.add_argument("--format", choices=("md", "tex", "html"),
                        help="Markdown, a LaTeX document or a web page (default: from the name "
                             "of the output file, or else Markdown)")
    parser.add_argument("--title", default="Statements")
    parser.add_argument("--about", default="", help="a sentence under the title of the web page")
    parser.add_argument("--path", action="append", default=[], metavar="DIR",
                        help="a directory with theories of your own; its meta/notation.json is "
                             "used if there is one (repeatable)")
    parser.add_argument("--notation", action="append", type=Path, default=[], metavar="FILE",
                        help="more notation, as in holpy/library/meta/notation.json (repeatable)")
    parser.add_argument("-o", "--output", type=Path, metavar="FILE")
    args = parser.parse_args(argv)
    if not args.wanted and args.list is None:
        parser.error("name a theory or a theorem, or give --list")

    files = []
    for directory in args.path:
        holpy.add_theory_path(directory)
        file = Path(directory).expanduser() / "meta" / "notation.json"
        files += [file] if file.exists() else []
    reader = Reader(Notation.load([*files, *args.notation]))
    entries = [Entry((shown,)) for shown in _read(parser, reader, args.wanted)]
    if args.list is not None:
        for raw in json.loads(args.list.read_text(encoding="utf-8")):
            entries.append(Entry(tuple(_read(parser, reader, raw["theorems"])),
                                 raw.get("title", ""), raw.get("text", ""), raw.get("label", "")))

    kind = args.format or (args.output.suffix[1:] if args.output else "md")
    if kind == "html":
        out = page(entries, reader, args.title, args.about)
    elif kind == "tex":
        out = latex(entries, reader, args.title)
    elif kind == "md":
        out = markdown(entries, reader, args.title)
    else:
        parser.error(f"give --format: the output file ends in .{kind}")
    if args.output:
        args.output.write_text(out, encoding="utf-8")
    else:
        print(out)
    return 0


def _read(parser: argparse.ArgumentParser, reader: Reader, wanted: Sequence[str]) -> list:
    try:
        return read(reader, wanted)
    except FileNotFoundError as err:
        parser.error(f"no such theory: {err}")
    except KeyError as err:
        parser.error(f"no such theorem: {err.args[0]}")


if __name__ == "__main__":
    sys.exit(main())
