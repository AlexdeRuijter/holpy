# Author: Bohua Zhan

import json
import tempfile
import unittest
from pathlib import Path

from holpy.logic import basic, context
from holpy.imperative import imp
from holpy.imperative.parser import parse_com, process_file
from holpy.server import items, server
from holpy.syntax import parser

basic.load_theory('hoare')


class HoareParserTest(unittest.TestCase):
    def setUp(self):
        # Reload per test: the theory is process-wide and other test
        # modules load theirs after this one is imported.
        basic.load_theory('hoare')

    def testHoareParser(self):
        test_data = [
            ("while (a != 5) { b := b + 7; a := a + 1 }",
             "While (%s. ~s (0::nat) = (5::nat)) (%s. true) (Seq (Assign 1 (%s. s 1 + 7)) (Assign 0 (%s. s 0 + 1)))"),

            ("if (a == 0) then a := a + 1 else skip",
             "Cond (%s. s (0::nat) = (0::nat)) (Assign 0 (%s. s 0 + 1)) Skip")
        ]

        for s, res in test_data:
            t = parse_com(s)
            t_res = parser.parse_term(res)
            self.assertEqual(t, t_res)

    def testParseFile(self):
        """The programs of examples/test.json are written as a theory whose proofs check."""
        with tempfile.TemporaryDirectory() as folder:
            process_file("test", "hoare_test_output", folder)
            data = json.loads((Path(folder) / "hoare_test_output.json").read_text(encoding="utf-8"))
        self.assertEqual([item["name"] for item in data["content"]],
                         ["eval0", "eval1", "vcg0", "vcg1", "vcg2"])
        for raw in data["content"]:
            with self.subTest(name=raw["name"]):
                item = items.parse_item(raw)
                self.assertIsNone(item.error)
                context.set_context(None, vars=item.vars)
                state = server.parse_proof(item.proof)
                self.assertEqual(state.check_proof().prop, item.prop)


if __name__ == "__main__":
    unittest.main()
