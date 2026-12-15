# ruff: noqa: F821
"""Steps taken from another prover, and library statements recorded as imported."""

from __future__ import annotations

from holpy.logic.pyproof import by, given, hol_light, show, sorry, theorem  # noqa: F401


@theorem(theory="realset")
def complete(S: Set[real]):
    given((~(S == set())) & any(all(x <= u for x in S) for u in real))
    show(any(has_sup(S, l) for l in real))
    assert any(has_sup(S, l) for l in real), by(hol_light("REAL_COMPLETE", file="real.ml"))


@theorem(theory="realset")
def uses_complete(S: Set[real]):
    given((~(S == set())) & any(all(x <= u for x in S) for u in real))
    show(any(has_sup(S, l) for l in real))
    assert any(has_sup(S, l) for l in real), by(complete)


@theorem(theory="realset")
def uses_library(S: Set[real]):
    given((~(S == set())) & any(all(x <= u for x in S) for u in real))
    show(any(has_sup(S, l) for l in real))
    assert any(has_sup(S, l) for l in real), by(L.sup_exists)


@theorem(theory="realset")
def plain_sorry(S: Set[real]):
    given((~(S == set())) & any(all(x <= u for x in S) for u in real))
    show(any(has_sup(S, l) for l in real))
    assert any(has_sup(S, l) for l in real), by(sorry)
