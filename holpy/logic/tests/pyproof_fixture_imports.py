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


@theorem(theory="realset")
def uses_uses_library(S: Set[real]):
    given((~(S == set())) & any(all(x <= u for x in S) for u in real))
    show(any(has_sup(S, l) for l in real))
    assert any(has_sup(S, l) for l in real), by(uses_library)


@theorem(theory="realset")
def sup_vector(S: Fn[nat, Set[real]], n: nat, y0: Fn[nat, real]):
    given(all((~(S(i) == set())) & any(all(x <= u for x in S(i)) for u in real)
              for i in nat if i <= n))
    show(any(all(has_sup(S(i), y(i)) for i in nat if i <= n) for y in type(y0)))
    for i in nat:
        if i <= n:
            assert (~(S(i) == set())) & any(all(x <= u for x in S(i)) for u in real), by(auto)
            assert sup(S(i)) == sup(S(i)), by(auto)
            assert ((~(S(i) == set()))
                    & (any(all(x <= u for x in S(i)) for u in real) & (sup(S(i)) == sup(S(i))))), by(auto)
            assert has_sup(S(i), sup(S(i))), by(L.has_sup_sup)
    assert all(has_sup(S(i), (lambda k: sup(S(k)))(i)) for i in nat if i <= n), by(auto)
    assert any(all(has_sup(S(i), y(i)) for i in nat if i <= n) for y in type(y0)), by(witness=lambda i: sup(S(i)))
