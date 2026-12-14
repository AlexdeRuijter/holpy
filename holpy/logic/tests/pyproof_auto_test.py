"""by(linarith), by(ring), by(auto) solver dispatch and its reporting."""

import unittest

from holpy.logic.pyproof import PyProofError, compile_source
from holpy.logic.pyproof.registries import AUTO_SOLVERS, register_auto_solver


LIN = ("def f(a: nat, b: nat):\n    given(h1=a <= b, h2=b <= 3)\n    show(a <= 3)\n"
       "    assert a <= 3, by({how})\n")


class AutoSolverTest(unittest.TestCase):
    def test_linarith_by_name_and_auto(self) -> None:
        for how in ("linarith, h1, h2", "linarith", "auto"):
            ct = compile_source(LIN.format(how=how), filename="t.py", theory_name="real")
            self.assertEqual(ct.check().hyps, (), how)

        self.assertTrue(all(s in ("simp", "auto.solve", "ring", "linarith")
                            for _, s in ct.auto_steps))

    def test_linarith_failure_is_an_error(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compile_source("def f(a: nat, b: nat):\n    given(h=a <= b)\n    show(b <= a)\n"
                           "    assert b <= a, by(linarith)\n", filename="t.py",
                           theory_name="real")
        self.assertIn("by(linarith) failed", str(cm.exception))

    def test_ring(self) -> None:
        ct = compile_source("def f(n: nat):\n    show((n+1)*(n+1) == n*n + 2*n + 1)\n"
                            "    assert (n+1)*(n+1) == n*n + 2*n + 1, by(ring)\n",
                            filename="t.py", theory_name="nat")
        self.assertEqual(ct.check().hyps, ())

    def test_ring_on_real(self) -> None:
        stmt = "(x + y) * (x + y) == x * x + 2 * x * y + y * y"
        src = f"def f(x: real, y: real):\n    show({stmt})\n    assert {stmt}, by(ring)\n"
        ct = compile_source(src, filename="t.py", theory_name="real")
        self.assertEqual(ct.check().hyps, ())
        bad = "(x + y) * (x + y) == x * x + y * y"
        with self.assertRaises(PyProofError) as cm:
            compile_source(f"def f(x: real, y: real):\n    show({bad})\n    assert {bad}, by(ring)\n",
                           filename="t.py", theory_name="real")
        self.assertIn("by(ring) failed", str(cm.exception))

    def test_ring_on_real_with_coefficients_and_subtraction(self) -> None:
        for stmt in ("3 * x * y + x * y * 2 == 5 * (y * x)", "(x - y) * (x + y) == x * x - y * y",
                     "x - x == 0", "-(x + y) == -x - y"):
            src = f"def f(x: real, y: real):\n    show({stmt})\n    assert {stmt}, by(ring)\n"
            ct = compile_source(src, filename="t.py", theory_name="real")
            self.assertEqual(ct.check().hyps, (), stmt)

    def test_every_by_name_is_importable(self) -> None:
        from holpy.logic.pyproof import auto, linarith, ring, simp, sorry  # noqa: F401

    def test_auto_step_is_recorded(self) -> None:
        ct = compile_source("def f(n: nat):\n    show((n+1)*(n+1) == n*n + 2*n + 1)\n"
                            "    assert (n+1)*(n+1) == n*n + 2*n + 1, by(auto)\n",
                            filename="t.py", theory_name="nat")
        self.assertEqual([s for _, s in ct.auto_steps], ["ring"])

    def test_auto_never_registers_an_oracle(self) -> None:
        with self.assertRaises(PyProofError):
            register_auto_solver("z3x", lambda c, cl, f: True, lambda *a: None, oracle=True)
        self.assertNotIn("z3x", [a.name for a in AUTO_SOLVERS])


class ScopedRegistriesTest(unittest.TestCase):
    """A module's registrations apply to it, not to an unrelated module compiled later or
    earlier in the same process."""

    def _compile(self, name: str):
        import importlib
        from holpy.logic.pyproof import compile_module
        return compile_module(importlib.import_module(f"holpy.logic.tests.{name}"))

    def check_order(self, first: str, second: str) -> None:
        a = self._compile(first)
        b = self._compile(second)
        for mod, own in ((a, first[-1]), (b, second[-1])):
            self.assertEqual(mod["own"].status, "proved", own)
            gaps = mod["other"].result.gaps  # the other module's resolver is not visible
            self.assertEqual([g.kind for g in gaps], ["failed"])
            self.assertIn("res_" + ("b" if own == "a" else "a"), gaps[0].message)

    def test_dotted_import_form_counts_as_imported(self) -> None:
        """`import a.b.c` binds only `a`; the registrations of a.b.c still apply."""
        cm = self._compile("pyproof_fixture_scope_c")
        self.assertEqual(cm["via_import"].status, "proved")

    def test_a_then_b(self) -> None:
        self.check_order("pyproof_fixture_scope_a", "pyproof_fixture_scope_b")

    def test_b_then_a(self) -> None:
        self.check_order("pyproof_fixture_scope_b", "pyproof_fixture_scope_a")


class CheckEntryPointTest(unittest.TestCase):
    def test_check_module_flags_failed_steps_and_passes_clean_modules(self) -> None:
        import importlib
        from holpy.logic.pyproof import check_module
        a = importlib.import_module("holpy.logic.tests.pyproof_fixture_scope_a")
        problems = check_module(a)  # `other` cites res_b, which module a never registered
        self.assertEqual(len(problems), 1)
        self.assertIn("other", problems[0])
        self.assertIn("failed", problems[0])

    def test_command_line_exit_codes(self) -> None:
        from holpy.logic.pyproof.check import main
        self.assertEqual(main(["check", "holpy.logic.tests.pyproof_fixture_scope_a"]), 1)
        self.assertEqual(main(["check", "holpy.logic.tests.pyproof_fixture_orders_nat",
                               "--theory", "nat"]), 0)


class SizeReportTest(unittest.TestCase):
    def test_report_lists_source_stored_and_kernel_steps(self) -> None:
        import importlib
        from holpy.logic.pyproof import compile_module
        cm = compile_module(importlib.import_module("holpy.logic.tests.pyproof_fixture_scope_a"))
        z = cm.report["own"].sizes
        self.assertEqual(z["source"], 1)
        self.assertGreaterEqual(z["kernel"], z["stored"] > 0 and 1)
        self.assertEqual(z["macro"], 0)
        self.assertEqual(z["thm"] + z["prim"] + z["macro"], z["kernel"])
        self.assertIn("own", cm.report.size_table())


class LibraryComparisonTest(unittest.TestCase):
    def test_size_comparison_against_the_stored_library_proof(self) -> None:
        from holpy.logic.pyproof import compare_sizes
        from holpy.logic.pyproof_example import mult_2
        table = compare_sizes({"mult_2": (mult_2, "mult_2")})
        row = next(ln for ln in table.splitlines() if ln.startswith("mult_2"))
        self.assertRegex(row, r"\d+/\d+\s+\d+/\d+\s+\d+\.\d+")


if __name__ == "__main__":
    unittest.main()
