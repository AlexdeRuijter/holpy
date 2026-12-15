"""Every statement of the bundled library survives printing and parsing.

Each item of each theory file is parsed as the loader parses it; its
statement is then printed, as the JSON export prints it (Unicode, lines of
at most 80 characters) and in ASCII, and parsed again. Notation added to the
parser and printer has to keep this true for the whole library.
"""

from __future__ import annotations

import copy
import unittest

from holpy._paths import library_dir
from holpy.kernel import theory
from holpy.logic import basic, context
from holpy.server import items
from holpy.syntax import parser, printer
from holpy.syntax.settings import global_setting


def _theory_names() -> list[str]:
    return sorted(p.stem for p in library_dir().glob("*.json"))


class LibraryRoundTripTest(unittest.TestCase):
    def test_every_statement_round_trips(self) -> None:
        checked = 0
        for name in _theory_names():
            with self.subTest(theory=name):
                basic.load_theory(name, limit="start")
                data = basic.load_json_data(name)
                for raw in data["content"]:
                    item = items.parse_item(copy.deepcopy(raw))
                    if item.error is not None:
                        continue
                    # Definitions refer to their own constant, so extend first.
                    theory.thy.unchecked_extend(item.get_extension())
                    prop = getattr(item, "prop", None)
                    if prop is None or isinstance(prop, str):
                        continue
                    checked += 1
                    free = {v.name: v.T for v in prop.get_vars()}
                    with context.fresh_context(vars=free):
                        for unicode, line_length in ((True, 80), (False, None)):
                            with global_setting(unicode=unicode, line_length=line_length):
                                printed = printer.print_term(prop)
                            self.assertEqual(parser.parse_term(printed), prop,
                                             "%s.%s: %s" % (name, raw.get("name"), printed))
        # The library has about 3,900 statements; a much smaller count means
        # that theories were skipped.
        self.assertGreater(checked, 3500)


if __name__ == "__main__":
    unittest.main()
