"""Example plain-Python proofs. They are parsed, never run.

* ``resolution_left`` (``logic_base``): the library proof has 9 kernel items.
* ``mult_2`` (``nat``): the library proof is 5 items of ``rewrite_goal``.

The library versions are kept unchanged; ``pyproof_test`` checks that these prove the
same statements.
"""

from __future__ import annotations

from holpy.logic.pyproof import L, by, given, show, theorem


@theorem(theory="logic_base")
def resolution_left(A: bool, B: bool):  # type: ignore[no-untyped-def]
    given(A | B, ~A)
    show(B)
    if A:
        assert B, by(L.negE_gen)
    if B:
        assert B
    assert B, by(L.disjE)


@theorem(theory="nat")
def mult_2(n: nat):  # type: ignore[name-defined]  # noqa: F821
    show(2 * n == n + n)
    assert 2 * n == (1 + 1) * n == n + n, by((L.bit0_def, L.nat_of_nat_def),
                                              (L.distrib_r, L.mult_1_left))


@theorem(theory="logic")
def all_conj_distrib(A: "'a ⇒ bool", B: "'a ⇒ bool", a: "'a"):  # type: ignore[no-untyped-def]  # noqa: F722
    given(h=all(A(x) & B(x) for x in type(a)))  # noqa: F821
    show(all(A(x) for x in type(a)) & all(B(x) for x in type(a)))  # noqa: F821
    for x in type(a):  # noqa: F821
        assert A(x) & B(x), by(h)  # instance of the ∀ fact  # noqa: F821
        assert A(x), by(L.conjD1)
    for x in type(a):  # noqa: F821
        assert A(x) & B(x), by(h)  # noqa: F821
        assert B(x), by(L.conjD2)
    assert all(A(x) for x in type(a)) & all(B(x) for x in type(a)), by(L.conjI)  # noqa: F821
