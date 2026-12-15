"""The old import path holpy.logic.pyproof still works and is the same package."""

import subprocess
import sys
import unittest
import warnings


class ShimTest(unittest.TestCase):
    def test_old_path_is_the_new_package(self) -> None:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            import holpy.logic.pyproof as old
            import holpy.logic.pyproof.check as old_check
            from holpy.logic.pyproof import compile_source
        import holpy.pyproof as new
        import holpy.pyproof.check as new_check
        self.assertIs(old, new)
        self.assertIs(old_check, new_check)  # one copy of each module, shared registries
        self.assertIs(compile_source, new.compile_source)

    def test_old_command_line_forwards(self) -> None:
        out = subprocess.run([sys.executable, "-W", "ignore", "-m", "holpy.logic.pyproof", "check",
                              "holpy.pyproof.tests.pyproof_fixture_scope_c"],
                             capture_output=True, text=True)
        self.assertIn("pyproof_fixture_scope_c", out.stdout + out.stderr)

    def test_importing_the_old_path_warns(self) -> None:
        code = ("import warnings; warnings.simplefilter('error'); "
                "import holpy.logic.pyproof")
        out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
        self.assertNotEqual(out.returncode, 0)
        self.assertIn("holpy.pyproof", out.stderr)


if __name__ == "__main__":
    unittest.main()
