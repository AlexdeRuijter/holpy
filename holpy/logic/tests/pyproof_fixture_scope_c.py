# ruff: noqa: F821
"""Imports module a only as `import ...scope_a` (binds the name `holpy`), then uses its resolver."""

from __future__ import annotations
import holpy.logic.tests.pyproof_fixture_scope_a  # noqa: F401
from holpy.logic.pyproof import nat, theorem  # noqa: F401


@theorem(theory="nat")
def via_import(n: nat):
    show((n+1)*(n+1) == n*n + 2*n + 1)
    assert (n+1)*(n+1) == n*n + 2*n + 1, by(res_a)
