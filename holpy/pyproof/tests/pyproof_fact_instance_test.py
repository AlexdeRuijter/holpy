"""``h(a, b)`` instantiates the named ∀ fact ``h`` at its leading binders, as ``L.x(a, b)``
does for a library theorem; the premises left are found in scope."""

from __future__ import annotations

import unittest

from holpy.pyproof import PyProofError, compile_source
from holpy.syntax.settings import settings

HALL = ("all(all(all(implies(a1 in s, implies(b1 in s, implies(a1 <= c1, implies(c1 <= b1,"
        " c1 in s)))) for c1 in real) for b1 in real) for a1 in real)")
HEAD = ("def t(s: Set[real], a: real, b: real, x: real):\n"
        f"    given(hall={HALL}, ha=a in s, hb=b in s, h1=a <= x, h2=x <= b)\n")


def compiles(src: str):
    return compile_source(src, filename="t.py", theory_name="realseries", namespace={})


class FactInstanceTest(unittest.TestCase):
    def setUp(self) -> None:
        old = settings.unicode
        settings.unicode = False
        self.addCleanup(setattr, settings, "unicode", old)

    def test_binding(self) -> None:
        # the claim fixes only c1: before, `by(hall)` could not find a and b
        compiles(HEAD + "    show(x in s)\n    k = hall(a, b, x)\n    return k\n")

    def test_reason(self) -> None:
        compiles(HEAD + "    show(x in s)\n    return hall(a, b, x)\n")
        compiles(HEAD + "    show(x in s)\n    assert x in s, by(hall(a, b, x))\n")

    def test_partial_instance(self) -> None:
        compiles(HEAD + "    show(x in s)\n"
                 "    k: all(implies(a in s, implies(b in s, implies(a <= c1, implies(c1 <= b,"
                 " c1 in s)))) for c1 in real) = hall(a, b)\n    return auto\n")

    def test_too_many_arguments(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compiles(HEAD + "    show(x in s)\n    k = ha(x)\n    return k\n")
        self.assertIn("the fact ha has no more ∀ binders for `x`", str(cm.exception))

    def test_argument_of_the_wrong_type(self) -> None:
        with self.assertRaises(PyProofError) as cm:
            compiles(HEAD + "    show(x in s)\n    k = hall(s, b, x)\n    return k\n")
        self.assertIn("the argument `s` has type real set, but hall quantifies a1 over real",
                      str(cm.exception))


if __name__ == "__main__":
    unittest.main()
