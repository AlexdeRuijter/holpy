# ruff: noqa: F821
"""A definition over a sort-typed parameter, and a theorem using its equation."""

from __future__ import annotations

from holpy.logic.pyproof import L, Sort, by, closure, definition, show, theorem


class Seq(Sort):
    holpy_type = "nat list"
    params = ("n",)

    def invariant(self: Seq[n]):
        return length(self) == n

    @closure(L.length_append)
    def __add__(self: Seq[m], other: Seq[n]) -> Seq[m + n]:
        return append(self, other)


@definition(theory="list")
def dup(n: nat, xs: Seq[n]) -> Seq[n + n]:
    return xs + xs


@theorem(theory="list")
def dup_is_append(n: nat, xs: Seq[n]):
    show(dup(n, xs) == append(xs, xs))
    assert dup(n, xs) == append(xs, xs), by(L.dup_def)
