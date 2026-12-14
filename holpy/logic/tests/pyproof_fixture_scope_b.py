# ruff: noqa: F821
"""Registers its own resolver, 'res_b'; compiled by the scoping test."""

from __future__ import annotations
from holpy.logic.pyproof import nat, theorem  # noqa: F401
from holpy.logic.pyproof.registries import register_resolver
from holpy.logic.pyproof.resolvers import _resolve_auto


@register_resolver("res_b")
def _res(c, st, claim, cited, facts):
    return _resolve_auto(c, st, claim, cited, facts)


@theorem(theory="nat")
def own(n: nat):
    show((n+1)*(n+1) == n*n + 2*n + 1)
    assert (n+1)*(n+1) == n*n + 2*n + 1, by(res_b)


@theorem(theory="nat")
def other(n: nat):
    show((n+1)*(n+1) == n*n + 2*n + 1)
    assert (n+1)*(n+1) == n*n + 2*n + 1, by(res_a)
