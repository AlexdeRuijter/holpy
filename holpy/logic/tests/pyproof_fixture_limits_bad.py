# ruff: noqa: F821, F401
"""A registered sup used as a value."""

from __future__ import annotations

from holpy.logic.pyproof import theorem
from holpy.logic.tests.pyproof_fixture_limits import has_inf_unique, has_sup_unique


@theorem(theory="realset")
def bad_sup_value(S: Set[real], b: real):
    show(sup(x for x in S) <= b)
    ...
