"""The parse loop of lalr_driver gives the results and errors of Lark's own loop."""

from __future__ import annotations

import json
import unittest

from lark import exceptions
from lark.parsers.lalr_parser import _Parser

from holpy._paths import library_dir
from holpy.logic import basic
from holpy.syntax import lalr_driver, parser


def _strings(value: object) -> set[str]:
    if isinstance(value, str):
        return {value}
    if isinstance(value, dict):
        value = list(value.values())
    return set().union(*map(_strings, value)) if isinstance(value, list) else set()


def _outcome(lark, text: str):
    try:
        res = lark.parse(text)
    except exceptions.UnexpectedToken as e:
        return "token", e.token, e.token.type, e.column, sorted(e.expected), str(e)
    except exceptions.UnexpectedCharacters as e:
        return "character", e.column, str(e)
    except Exception as e:  # an action refused the text
        return type(e).__name__, str(e)
    if hasattr(res, "hyps"):
        return "ok", repr(res.prop), [repr(h) for h in res.hyps]
    return "ok", repr(res)


class LalrDriverTest(unittest.TestCase):
    def test_same_as_lark(self) -> None:
        basic.load_theory("real")
        texts: set[str] = set()
        for name in ("logic", "set", "nat", "real"):
            texts |= _strings(json.loads(
                (library_dir() / f"{name}.json").read_text(encoding="utf-8")))
        some = sorted(texts)[::7]
        self.assertGreater(len(some), 500)
        parsed = 0
        for lark in (parser.term_parser, parser.thm_parser, parser.type_parser):
            lalr = lark.parser.parser
            driver = lalr.parser
            self.assertIsInstance(driver, lalr_driver._Driver)
            fast = [_outcome(lark, s) for s in some]
            lalr.parser = _Parser(driver.parse_table, driver.callbacks, False)
            try:
                self.assertEqual(fast, [_outcome(lark, s) for s in some])
            finally:
                lalr.parser = driver
            parsed += sum(res[0] == "ok" for res in fast)
        self.assertGreater(parsed, 300)   # not only errors were compared


if __name__ == "__main__":
    unittest.main()
