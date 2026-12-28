"""Unit test for auto."""

import unittest

from holpy.logic import basic
from holpy.prover.auto import auto


class AutoTest(unittest.TestCase):
    def testIstopologyEmpty(self):
        basic.load_theory('topology')

        st = auto.init_proof_theorem('istopology_empty')
        st.step_for(20, debug=False)
        self.assertEqual(st.step_count, 8)
        self.assertEqual(len(st.updates), 7)


if __name__ == "__main__":
    unittest.main()
