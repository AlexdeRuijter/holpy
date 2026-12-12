"""Example plain-Python proof: ``resolution_left`` from ``logic_base``.

Compare with the original proof in ``holpy/library/logic_base.json`` (9 kernel
items); the library proof is kept unchanged. This file is parsed, not run.
"""

from __future__ import annotations

from holpy.logic.pyproof import by, given, show


# The names negE_gen / disjE are library lemmas, resolved by the front end.
def resolution_left_source(A: bool, B: bool):  # noqa: F821
    given(A | B, ~A)
    show(B)
    if A:
        assert B, by(negE_gen)  # noqa: F821
    if B:
        assert B
    assert B, by(disjE)  # noqa: F821
