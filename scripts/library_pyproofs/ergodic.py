# ruff: noqa: F821, F841, F842  (a step may only name a fact)
"""Proofs of ``ergodic``: Kingman's subadditive ergodic theorem and Birkhoff's ergodic theorem.

The proof is the one of Katznelson and Weiss, arranged for a theory without integrals of functions
with infinite values. For ``g n <= 0`` the averages ``g n / n`` are cut off below at ``-K``
(``cut_rate``) and ``lower_rate g K`` is their lower limit.

1. ``lower_rate g K`` does not decrease along an orbit. So every orbit is covered by blocks on
   which ``g`` grows at most a little faster than the lower rate, except for a set of starting
   points whose probability tends to 0 (``cover``, ``no_block_vanish``). This gives
   ``c <= E (lower_rate g K)`` if ``n * c <= E (g n)`` for all ``n`` (``cocycle_lower``).
2. The same bound for the additive cocycle of ``-(g k / k)``, cut off, bounds the upper limit of the
   averages by ``E (g k) / k`` (``lower_neg_rate_ge``).
3. Hence the upper and the lower limit have the same expectation when the cut-off is removed, so
   they are equal almost surely, and monotone convergence gives the limit (``kingman_nonpos``).

A general cocycle is ``g 1`` summed along the orbit plus a cocycle that is nowhere positive
(``drift``). ``g 1`` itself is the difference of two functions of one sign, which gives Birkhoff's
theorem on the way.

A process ``X m n`` that is subadditive and stationary in law is moved to the space of double
sequences with its law (``path_law``). The shift preserves this law, but the entries are a
subadditive cocycle only on the subadditive double sequences. ``path_step`` is therefore the
identity on the others, which have probability 0."""

from __future__ import annotations

from typing import TypeVar

from holpy.pyproof import (
    Domain,
    Fn,
    L,
    Pred,
    auto,
    by,
    choose,
    decreasing,
    given,
    implies,
    linarith,
    nat,
    real,
    register_domain,
    ring,
    show,
    theorem,
)
from holpy.pyproof.library import (
    almost_surely,
    cut_rate,
    diff,
    drift,
    ergodic,
    expect_pos,
    generated,
    has_expect,
    inter,
    iterate,
    lower_lim,
    lower_neg_rate,
    lower_rate,
    lower_sum,
    measure_map,
    measure_preserving,
    member,
    no_block,
    orbit_sum,
    path_events,
    path_law,
    path_shift,
    path_step,
    path_value,
    prob_space,
    psum,
    random_var,
    seq_lim,
    sigma_algebra,
    simple_var,
    stationary_law,
    subadditive,
    subadditive_cocycle,
    subadditive_path,
    univ,
)
from holpy.syntax import parser

a = TypeVar("a")
b = TypeVar("b")


@register_domain("events")
def _events(_compiler, _node):
    """``for x in events``: x of type ``'a set``."""
    return Domain(parser.parse_type("'a set"))


@register_domain("event_seqs")
def _event_seqs(_compiler, _node):
    """``for x in event_seqs``: x of type ``nat => 'a set``."""
    return Domain(parser.parse_type("nat => 'a set"))


@register_domain("events_b")
def _events_b(_compiler, _node):
    """``for x in events_b``: x of type ``'b set``."""
    return Domain(parser.parse_type("'b set"))


@register_domain("event_seqs_b")
def _event_seqs_b(_compiler, _node):
    """``for x in event_seqs_b``: x of type ``nat => 'b set``."""
    return Domain(parser.parse_type("nat => 'b set"))


@register_domain("families")
def _families(_compiler, _node):
    """``for x in families``: x of type ``'a set set``."""
    return Domain(parser.parse_type("'a set set"))


@register_domain("functions_b")
def _functions_b(_compiler, _node):
    """``for x in functions_b``: x of type ``'b => real``."""
    return Domain(parser.parse_type("'b => real"))


@register_domain("path_functions")
def _path_functions(_compiler, _node):
    """``for x in path_functions``: x of type ``(nat => nat => real) => real``."""
    return Domain(parser.parse_type("(nat => nat => real) => real"))


@register_domain("path_sets")
def _path_sets(_compiler, _node):
    """``for x in path_sets``: x of type ``(nat => nat => real) set``."""
    return Domain(parser.parse_type("(nat => nat => real) set"))


@register_domain("paths")
def _paths(_compiler, _node):
    """``for x in paths``: x of type ``nat => nat => real``."""
    return Domain(parser.parse_type("nat => nat => real"))


@register_domain("variables")
def _variables(_compiler, _node):
    """``for x in variables``: x of type ``'a => real``."""
    return Domain(parser.parse_type("'a => real"))


@register_domain("sequences")
def _sequences(_compiler, _node):
    """``for x in sequences``: x of type ``nat => real``."""
    return Domain(parser.parse_type("nat => real"))


# --- almost sure statements ----------------------------------------------------------------------


@theorem(theory="ergodic")
def expect_as(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], m: real):
    """Random variables that are equal almost surely have the same expectation."""
    h, rv, eq = given(
        has_expect(M, P, X, m), random_var(M, Y), almost_surely(M, P, lambda w: X(w) == Y(w))
    )
    show(has_expect(M, P, Y, m))
    one = L.conjD2(L.almost_surely_def(eq))
    return L.expect_ae_same(h, rv, one)


@theorem(theory="ergodic")
def collect_cong(Q: Pred[a], R: Pred[a]):
    """Equivalent properties describe the same set."""
    eq = given(all(Q(w) == R(w) for w in a))
    show({w for w in a if Q(w)} == {w for w in a if R(w)})
    for w in a:
        l: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        r: (w in {w for w in a if R(w)}) == R(w) = L.member_collect
        m: Q(w) == R(w) = eq
        _: (w in {w for w in a if Q(w)}) == (w in {w for w in a if R(w)}) = by(auto, l, m, r)
    return L.member_ext


@theorem(theory="ergodic")
def as_null(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a]):
    """A property that holds almost surely fails on an event of probability 0."""
    prob, h = given(prob_space(M, P), almost_surely(M, P, Q))
    show({w for w in a if ~Q(w)} in M and P({w for w in a if ~Q(w)}) == 0)
    parts = L.almost_surely_def(h)
    ev = L.conjD1(parts)
    one = L.conjD2(parts)
    e2: {w for w in a if ~Q(w)} in M = L.event_not(L.prob_space_sigma(prob), ev)
    for w in a:
        m: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        iff: (~(w in {w for w in a if Q(w)})) == (~Q(w)) == (~Q(w)) = by(m, auto)
    same: {w for w in a if ~(w in {w for w in a if Q(w)})} == {
        w for w in a if ~Q(w)
    } = collect_cong(iff)
    c: P({w for w in a if ~(w in {w for w in a if Q(w)})}) == 1 - P(
        {w for w in a if Q(w)}
    ) = L.prob_compl(prob, ev)
    d: (
        P({w for w in a if ~Q(w)})
        == P({w for w in a if ~(w in {w for w in a if Q(w)})})
        == P({w for w in a if ~(w in {w for w in a if Q(w)})})
    ) = by(same, auto)
    z: P({w for w in a if ~Q(w)}) == 0 = linarith(c, d, one)
    return L.conjI(e2, z)


@theorem(theory="ergodic")
def as_of_null(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a]):
    """A property that fails on an event of probability 0 holds almost surely."""
    prob, ev, zero = given(
        prob_space(M, P), {w for w in a if Q(w)} in M, P({w for w in a if ~Q(w)}) == 0
    )
    show(almost_surely(M, P, Q))
    for w in a:
        m: (w in {w for w in a if Q(w)}) == Q(w) = L.member_collect
        iff: (~(w in {w for w in a if Q(w)})) == (~Q(w)) == (~Q(w)) = by(m, auto)
    same: {w for w in a if ~(w in {w for w in a if Q(w)})} == {
        w for w in a if ~Q(w)
    } = collect_cong(iff)
    c: P({w for w in a if ~(w in {w for w in a if Q(w)})}) == 1 - P(
        {w for w in a if Q(w)}
    ) = L.prob_compl(prob, ev)
    d: (
        P({w for w in a if ~Q(w)})
        == P({w for w in a if ~(w in {w for w in a if Q(w)})})
        == P({w for w in a if ~(w in {w for w in a if Q(w)})})
    ) = by(same, auto)
    one: P({w for w in a if Q(w)}) == 1 = linarith(c, d, zero)
    res = L.conjI(ev, one)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def as_all(M: Set[Set[a]], P: Fn[Set[a], real], Q: Fn[nat, a, bool]):
    """Countably many properties that hold almost surely hold together almost surely."""
    prob, h = given(prob_space(M, P), all(almost_surely(M, P, Q(n)) for n in nat))
    show(almost_surely(M, P, lambda w: all(Q(n, w) for n in nat)))
    sig = L.prob_space_sigma(prob)
    for n in nat:
        ev: {w for w in a if Q(n, w)} in M = L.conjD1(L.almost_surely_def(h(n)))
    every: {w for w in a if all(Q(n, w) for n in nat)} in M = L.event_all(sig, ev)
    for n in nat:
        nu: {w for w in a if ~Q(n, w)} in M and P(
            {w for w in a if ~Q(n, w)}
        ) == 0 = as_null(prob, h(n))
        n1: {w for w in a if ~Q(n, w)} in M = L.conjD1(nu)
        n2: P({w for w in a if ~Q(n, w)}) == 0 = L.conjD2(nu)
    for w in a:
        if w in {w for w in a if ~all(Q(n, w) for n in nat)}:
            m0: (w in {w for w in a if ~all(Q(n, w) for n in nat)}) == (
                ~all(Q(n, w) for n in nat)
            ) = L.member_collect
            bad: ~all(
                Q(n, w) for n in nat
            ) = by(auto, m0, w in {w for w in a if ~all(Q(n, w) for n in nat)})
            some: any(~Q(n, w) for n in nat) = L.not_all(bad)
            n, nq = choose(some)
            m1: (w in {w for w in a if ~Q(n, w)}) == (~Q(n, w)) = L.member_collect
            x: w in {w for w in a if ~Q(n, w)} = by(auto, m1, nq)
            one: any(w in {w for w in a if ~Q(n, w)} for n in nat) = by(x, witness=n)
        if any(w in {w for w in a if ~Q(n, w)} for n in nat):
            n, x = choose(any(w in {w for w in a if ~Q(n, w)} for n in nat))
            m1: (w in {w for w in a if ~Q(n, w)}) == (~Q(n, w)) = L.member_collect
            y: ~Q(n, w) = by(auto, m1, x)
            sm: any(~Q(n, w) for n in nat) = by(y, witness=n)
            bad: ~all(Q(n, w) for n in nat) = L.not_all(sm)
            m0: (w in {w for w in a if ~all(Q(n, w) for n in nat)}) == (
                ~all(Q(n, w) for n in nat)
            ) = L.member_collect
            two: w in {w for w in a if ~all(Q(n, w) for n in nat)} = by(auto, m0, bad)
        iff: (w in {w for w in a if ~all(Q(n, w) for n in nat)}) == any(
            w in {w for w in a if ~Q(n, w)} for n in nat
        ) = by(auto, one, two)
    zero: P({w for w in a if ~all(Q(n, w) for n in nat)}) == 0 = L.prob_null_union(
        prob, n1, n2, iff
    )
    return as_of_null(prob, every, zero)


@theorem(theory="ergodic")
def as_and(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a], R: Pred[a]):
    prob, hq, hr = given(prob_space(M, P), almost_surely(M, P, Q), almost_surely(M, P, R))
    show(almost_surely(M, P, lambda w: Q(w) and R(w)))
    sig = L.prob_space_sigma(prob)
    q = as_null(prob, hq)
    r = as_null(prob, hr)
    qe: {w for w in a if Q(w)} in M = L.conjD1(L.almost_surely_def(hq))
    re: {w for w in a if R(w)} in M = L.conjD1(L.almost_surely_def(hr))
    ev: {w for w in a if Q(w) and R(w)} in M = L.event_and(sig, qe, re)
    q1 = L.conjD1(q)
    r1 = L.conjD1(r)
    q2 = L.conjD2(q)
    r2 = L.conjD2(r)
    ce: {w for w in a if ~(Q(w) and R(w))} in M = L.event_not(sig, ev)
    for w in a:
        if w in {w for w in a if ~(Q(w) and R(w))}:
            m0: (w in {w for w in a if ~(Q(w) and R(w))}) == (~(Q(w) and R(w))) = L.member_collect
            bad: ~(Q(w) and R(w)) = by(auto, m0, w in {w for w in a if ~(Q(w) and R(w))})
            mq: (w in {w for w in a if ~Q(w)}) == (~Q(w)) = L.member_collect
            mr: (w in {w for w in a if ~R(w)}) == (~R(w)) = L.member_collect
            cov: w in {w for w in a if ~Q(w)} or w in {
                w for w in a if ~R(w)
            } = by(auto, bad, mq, mr)
    le: P({w for w in a if ~(Q(w) and R(w))}) <= P({w for w in a if ~Q(w)}) + P(
        {w for w in a if ~R(w)}
    ) = L.prob_union_le(prob, q1, r1, ce, cov)
    ge: 0 <= P({w for w in a if ~(Q(w) and R(w))}) = L.prob_nonneg(prob, ce)
    zero: P({w for w in a if ~(Q(w) and R(w))}) == 0 = linarith(le, ge, q2, r2)
    return as_of_null(prob, ev, zero)


@theorem(theory="ergodic")
def as_mono(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a], R: Pred[a]):
    """A consequence of something that holds almost surely holds almost surely, if it is an
    event."""
    prob, hq, ev, imp = given(
        prob_space(M, P),
        almost_surely(M, P, Q),
        {w for w in a if R(w)} in M,
        all(implies(Q(w), R(w)) for w in a),
    )
    show(almost_surely(M, P, R))
    parts = L.almost_surely_def(hq)
    eq = L.conjD1(parts)
    one = L.conjD2(parts)
    for w in a:
        if w in {w for w in a if Q(w)}:
            x: Q(w) = L.member_collect(w in {w for w in a if Q(w)})
            y: R(w) = imp
            sub: w in {w for w in a if R(w)} = L.member_collect(y)
    le: P({w for w in a if Q(w)}) <= P({w for w in a if R(w)}) = L.prob_mono(prob, eq, ev, sub)
    top: P({w for w in a if R(w)}) <= 1 = L.prob_le_1(prob, ev)
    p: P({w for w in a if R(w)}) == 1 = linarith(le, top, one)
    res = L.conjI(ev, p)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def rv_eq_event(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real]):
    prob, rx, ry = given(prob_space(M, P), random_var(M, X), random_var(M, Y))
    show({w for w in a if X(w) == Y(w)} in M)
    n1: random_var(M, lambda w: -1 * Y(w)) = L.rv_scale(L.prob_space_sigma(prob), ry)
    d1: random_var(M, lambda w: X(w) + -1 * Y(w)) = L.rv_add(L.prob_space_sigma(prob), rx, n1)
    d2: random_var(M, lambda w: -1 * (X(w) + -1 * Y(w))) = L.rv_scale(L.prob_space_sigma(prob), d1)
    e1: {w for w in a if X(w) + -1 * Y(w) <= 0} in M = L.rv_le(d1)
    e2: {w for w in a if -1 * (X(w) + -1 * Y(w)) <= 0} in M = L.rv_le(d2)
    e3: {
        w for w in a if X(w) + -1 * Y(w) <= 0 and -1 * (X(w) + -1 * Y(w)) <= 0
    } in M = L.event_and(L.prob_space_sigma(prob), e1, e2)
    for w in a:
        if X(w) + -1 * Y(w) <= 0 and -1 * (X(w) + -1 * Y(w)) <= 0:
            h1: X(w) + -1 * Y(w) <= 0 = auto
            h2: -1 * (X(w) + -1 * Y(w)) <= 0 = auto
            one: X(w) == Y(w) = linarith(h1, h2)
        if X(w) == Y(w):
            h1: X(w) + -1 * Y(w) <= 0 = linarith(X(w) == Y(w))
            h2: -1 * (X(w) + -1 * Y(w)) <= 0 = linarith(X(w) == Y(w))
            two = L.conjI(h1, h2)
        iff: (X(w) + -1 * Y(w) <= 0 and -1 * (X(w) + -1 * Y(w)) <= 0) == (
            X(w) == Y(w)
        ) = by(auto, one, two)
    same = collect_cong(iff)
    return by(same, e3)


@theorem(theory="ergodic")
def as_zero(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real]):
    """A nonnegative random variable with expectation 0 is 0 almost surely."""
    h, pos = given(has_expect(M, P, X, 0), all(0 <= X(w) for w in a))
    show(almost_surely(M, P, lambda w: X(w) == 0))
    prob = L.expect_space(h)
    zero: random_var(M, lambda w: real(0)) = L.rv_const(L.prob_space_sigma(prob))
    ev: {w for w in a if X(w) == 0} in M = rv_eq_event(prob, L.expect_rv(h), zero)
    one = L.expect_zero_ae(h, pos)
    res = L.conjI(ev, one)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def lim_event(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], Y: Fn[a, real]):
    """That a sequence of random variables tends to a given one is an event."""
    prob, rx, ry = given(prob_space(M, P), all(random_var(M, X(n)) for n in nat), random_var(M, Y))
    show({w for w in a if seq_lim(lambda n: X(n, w), Y(w))} in M)
    sig = L.prob_space_sigma(prob)
    for j in nat:
        for N in nat:
            for n in nat:
                up: random_var(M, lambda w: Y(w) + 1 / (real(j) + 1)) = L.rv_add_const(sig, ry)
                lo: random_var(M, lambda w: X(N + n, w) + 1 / (real(j) + 1)) = L.rv_add_const(
                    sig, rx(N + n)
                )
                e1: {
                    w for w in a if X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                } in M = L.event_rv_lt(sig, rx(N + n), up)
                e2: {
                    w for w in a if Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                } in M = L.event_rv_lt(sig, ry, lo)
                e3: {
                    w
                    for w in a
                    if X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                    and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                } in M = L.event_and(sig, e1, e2)
            e4: {
                w
                for w in a
                if all(
                    X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                    and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                    for n in nat
                )
            } in M = L.event_all(sig, e3)
        e5: {
            w
            for w in a
            if any(
                all(
                    X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                    and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                    for n in nat
                )
                for N in nat
            )
        } in M = L.event_ex(sig, e4)
    e6: {
        w
        for w in a
        if all(
            any(
                all(
                    X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                    and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                    for n in nat
                )
                for N in nat
            )
            for j in nat
        )
    } in M = L.event_all(sig, e5)
    for w in a:
        if all(
            any(
                all(
                    X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                    and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                    for n in nat
                )
                for N in nat
            )
            for j in nat
        ):
            close: all(
                any(
                    all(
                        X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                        and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                        for n in nat
                    )
                    for N in nat
                )
                for j in nat
            )
            for d in real:
                if 0 < d:
                    J, small = choose(L.small_inverse(0 < d))
                    sj: 1 / (real(J) + 1) < d = small
                    N, near = choose(close(J))
                    for n in nat:
                        if N <= n:
                            k = n - N
                            o: N + k == n = linarith(N <= n)
                            both: X(N + k, w) < Y(w) + 1 / (real(J) + 1) and Y(w) < X(
                                N + k, w
                            ) + 1 / (real(J) + 1) = near
                            c1: X(N + k, w) < Y(w) + 1 / (real(J) + 1) = auto
                            c2: Y(w) < X(N + k, w) + 1 / (real(J) + 1) = auto
                            q: X(N + k, w) == X(n, w) == X(n, w) = by(o, auto)
                            b: abs(X(n, w) - Y(w)) < d = linarith(c1, c2, q, sj)
                    ex: any(
                        all(implies(N <= n, abs(X(n, w) - Y(w)) < d) for n in nat) for N in nat
                    ) = by(b, witness=N)
            one: seq_lim(lambda n: X(n, w), Y(w)) = L.seq_lim_def(ex)
        if seq_lim(lambda n: X(n, w), Y(w)):
            tends: seq_lim(lambda n: X(n, w), Y(w))
            for j in nat:
                p: 0 < 1 / (real(j) + 1) = L.small_inverse_pos
                N, near = choose(L.seq_lim_near(tends, p))
                for n in nat:
                    o: N <= N + n = auto
                    ab: abs(X(N + n, w) - Y(w)) < 1 / (real(j) + 1) = near
                    c1: X(N + n, w) < Y(w) + 1 / (real(j) + 1) = linarith(ab)
                    c2: Y(w) < X(N + n, w) + 1 / (real(j) + 1) = linarith(ab)
                    c = L.conjI(c1, c2)
                ex: any(
                    all(
                        X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                        and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                        for n in nat
                    )
                    for N in nat
                ) = by(c, witness=N)
            two: all(
                any(
                    all(
                        X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                        and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                        for n in nat
                    )
                    for N in nat
                )
                for j in nat
            )
        i: all(
            any(
                all(
                    X(N + n, w) < Y(w) + 1 / (real(j) + 1)
                    and Y(w) < X(N + n, w) + 1 / (real(j) + 1)
                    for n in nat
                )
                for N in nat
            )
            for j in nat
        ) == seq_lim(lambda n: X(n, w), Y(w)) = by(auto, one, two)
    return L.event_same(e6, i)


@theorem(theory="ergodic")
def expect_increasing_lim(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    X: Fn[nat, a, real],
    p: Fn[nat, real],
    Y: Fn[a, real],
    l: real,
):
    """Monotone convergence when the expectation of the limit is known."""
    ex, mono, conv, ey = given(
        all(has_expect(M, P, X(n), p(n)) for n in nat),
        all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat),
        all(seq_lim(lambda n: X(n, w), Y(w)) for w in a),
        has_expect(M, P, Y, l),
    )
    show(seq_lim(p, l))
    for n in nat:
        up: p(n) <= p(Suc(n)) = L.expect_mono(ex(n), ex(Suc(n)), mono(n))
    for n in nat:
        for w in a:
            for k in nat:
                m1: X(k, w) <= X(Suc(k), w) = mono
            lx = conv(w)
            le = L.increasing_le_limit(lx, m1, n=n)
        top: p(n) <= l = L.expect_mono(ex(n), ey, le)
    m, both = choose(L.seq_lim_increasing(up, top))
    lim = L.conjD1(both)
    em = L.expect_monotone(ex, mono, conv, lim)
    same: m == l = L.expect_unique(em, ey)
    return L.seq_lim_value(lim, same)


@theorem(theory="ergodic")
def beppo_levi_as(
    M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, a, real], p: Fn[nat, real], l: real
):
    """Beppo Levi's theorem, with the convergence stated with ``almost_surely``."""
    ex, mono, lim = given(
        all(has_expect(M, P, X(n), p(n)) for n in nat),
        all(all(X(n, w) <= X(Suc(n), w) for w in a) for n in nat),
        seq_lim(p, l),
    )
    show(
        any(
            has_expect(M, P, Y, l)
            and almost_surely(M, P, lambda w: seq_lim(lambda n: X(n, w), Y(w)))
            for Y in variables
        )
    )
    Y, h = choose(L.beppo_levi(ex, mono, lim))
    eY = L.conjD1(h)
    one = L.conjD2(h)
    prob = L.expect_space(eY)
    for n in nat:
        rv = L.expect_rv(ex(n))
    ev = lim_event(prob, rv, L.expect_rv(eY))
    conv: almost_surely(M, P, lambda w: seq_lim(lambda n: X(n, w), Y(w))) = L.almost_surely_def(
        L.conjI(ev, one)
    )
    both = L.conjI(eY, conv)
    return by(both, witness=Y)


@theorem(theory="ergodic")
def prob_vanish(M: Set[Set[a]], P: Fn[Set[a], real], Q: Fn[nat, a, bool]):
    """Events that decrease to nothing have probabilities that tend to 0."""
    prob, ev, down, gone = given(
        prob_space(M, P),
        all({w for w in a if Q(n, w)} in M for n in nat),
        all(all(implies(Q(Suc(n), w), Q(n, w)) for w in a) for n in nat),
        all(any(~Q(n, w) for n in nat) for w in a),
    )
    show(seq_lim(lambda n: P({w for w in a if Q(n, w)}), 0))
    for n in nat:
        for w in a:
            if w in {w for w in a if Q(Suc(n), w)}:
                q1: Q(Suc(n), w) = L.member_collect(w in {w for w in a if Q(Suc(n), w)})
                q0: Q(n, w) = down
                dec: w in {w for w in a if Q(n, w)} = L.member_collect(q0)
    for w in a:
        if w in {w for w in a if all(Q(n, w) for n in nat)}:
            m3: (w in {w for w in a if all(Q(n, w) for n in nat)}) == all(
                Q(n, w) for n in nat
            ) = L.member_collect
            every: all(Q(n, w) for n in nat) = by(
                auto, m3, w in {w for w in a if all(Q(n, w) for n in nat)}
            )
            for n in nat:
                now: Q(n, w) = every
                m2: w in {w for w in a if Q(n, w)} = L.member_collect(now)
            one: all(w in {w for w in a if Q(n, w)} for n in nat)
        if all(w in {w for w in a if Q(n, w)} for n in nat):
            each: all(w in {w for w in a if Q(n, w)} for n in nat)
            for n in nat:
                m2: w in {w for w in a if Q(n, w)} = each
                now: Q(n, w) = L.member_collect(m2)
            m3: (w in {w for w in a if all(Q(n, w) for n in nat)}) == all(
                Q(n, w) for n in nat
            ) = L.member_collect
            two: w in {w for w in a if all(Q(n, w) for n in nat)} = by(auto, m3, now)
        iff: (w in {w for w in a if all(Q(n, w) for n in nat)}) == all(
            w in {w for w in a if Q(n, w)} for n in nat
        ) = by(auto, one, two)
    lim: seq_lim(
        lambda n: P({w for w in a if Q(n, w)}), P({w for w in a if all(Q(n, w) for n in nat)})
    ) = L.prob_decreasing(prob, ev, dec, iff)
    for w in a:
        if w in {w for w in a if all(Q(n, w) for n in nat)}:
            m3: (w in {w for w in a if all(Q(n, w) for n in nat)}) == all(
                Q(n, w) for n in nat
            ) = L.member_collect
            every: all(Q(n, w) for n in nat) = by(
                auto, m3, w in {w for w in a if all(Q(n, w) for n in nat)}
            )
            n, nq = choose(gone(w))
            _: False = by(auto, every(n), nq)
        none: ~(w in {w for w in a if all(Q(n, w) for n in nat)}) = auto
    zero: P({w for w in a if all(Q(n, w) for n in nat)}) == 0 = L.prob_none(prob, none)
    return L.seq_lim_value(lim, zero)


@theorem(theory="ergodic")
def rv_min_const(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], c: real):
    prob, rv = given(prob_space(M, P), random_var(M, X))
    show(random_var(M, lambda w: min(X(w), c)))
    sig = L.prob_space_sigma(prob)
    k: random_var(M, lambda w: c) = L.rv_const(sig)
    return L.rv_min(sig, rv, k)


@theorem(theory="ergodic")
def rv_max_const(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], c: real):
    prob, rv = given(prob_space(M, P), random_var(M, X))
    show(random_var(M, lambda w: max(X(w), c)))
    sig = L.prob_space_sigma(prob)
    k: random_var(M, lambda w: c) = L.rv_const(sig)
    return L.rv_max(sig, rv, k)


@theorem(theory="ergodic")
def member_nonempty(s: Set[a], x: a):
    h = given(x in s)
    show(s != set())
    if s == set():
        gone: ~(x in s) = by(s == set(), L.member_empty)
        _: False = auto
    return auto


# --- the lower limit of a bounded sequence -------------------------------------------------------


@theorem(theory="ergodic")
def lower_lim_late(u: Fn[nat, real], K: real, c: real):
    """Every number below the lower limit is a lower bound from some index on."""
    low, high, below = given(
        all(-K <= u(n) for n in nat), all(u(n) <= K for n in nat), c < lower_lim(u)
    )
    show(any(all(implies(N <= n, c <= u(n)) for n in nat) for N in nat))
    S = {b for b in real if any(all(implies(N <= n, b <= u(n)) for n in nat) for N in nat)}
    for n in nat:
        if 0 <= n:
            _: -K <= u(n) = low
    has_low: any(all(implies(N <= n, -K <= u(n)) for n in nat) for N in nat) = by(witness=0)
    in_low: -K in S = L.member_collect(has_low)
    nonempty: S != set() = member_nonempty(in_low)
    for b in real:
        if b in S:
            N, late = choose(L.member_collect(b in S))
            _: b <= K = linarith(late(N), high(N))
    bounded: any(all(implies(b in S, b <= B) for b in real) for B in real) = by(witness=K)
    above: c < sup(S) = L.lower_lim_def(below)
    b, more = choose(L.sup_approach(nonempty, bounded, above))
    in_b: b in S = L.conjD1(more)
    lt: c < b = L.conjD2(more)
    N, late = choose(L.member_collect(in_b))
    for n in nat:
        if N <= n:
            _: c <= u(n) = linarith(late(n), lt)
    return by(witness=N)


@theorem(theory="ergodic")
def lower_lim_ge(u: Fn[nat, real], K: real, N: nat, c: real):
    high, late = given(all(u(n) <= K for n in nat), all(implies(N <= n, c <= u(n)) for n in nat))
    show(c <= lower_lim(u))
    S = {b for b in real if any(all(implies(N <= n, b <= u(n)) for n in nat) for N in nat)}
    ex: any(all(implies(N <= n, c <= u(n)) for n in nat) for N in nat) = by(late, witness=N)
    in_c: c in S = L.member_collect(ex)
    for b in real:
        if b in S:
            N1, late1 = choose(L.member_collect(b in S))
            _: b <= K = linarith(late1(N1), high(N1))
    bounded: any(all(implies(b in S, b <= B) for b in real) for B in real) = by(witness=K)
    le: c <= sup(S) = L.element_le_sup(bounded, in_c)
    return L.lower_lim_def(le)


@theorem(theory="ergodic")
def lower_lim_often(u: Fn[nat, real], K: real, c: real, N: nat):
    """A sequence goes below every number above its lower limit, at arbitrarily late indices."""
    high, below = given(all(u(n) <= K for n in nat), lower_lim(u) < c)
    show(any(N <= n and u(n) < c for n in nat))
    if ~any(N <= n and u(n) < c for n in nat):
        for n in nat:
            if N <= n:
                if u(n) < c:
                    _: any(N <= n and u(n) < c for n in nat) = by(witness=n)
                    _: False = auto
                no: ~(u(n) < c) = auto
                _: c <= u(n) = linarith(no)
        le: c <= lower_lim(u) = lower_lim_ge
        _: False = linarith(le, below)
    return auto


@theorem(theory="ergodic")
def lower_lim_bounds(u: Fn[nat, real], K: real):
    low, high = given(all(-K <= u(n) for n in nat), all(u(n) <= K for n in nat))
    show(-K <= lower_lim(u) and lower_lim(u) <= K)
    for n in nat:
        if 0 <= n:
            _: -K <= u(n) = low
    ge: -K <= lower_lim(u) = lower_lim_ge(u, K, 0, -K)
    if K < lower_lim(u):
        mid: (K + lower_lim(u)) / 2 < lower_lim(u) = linarith
        N, late = choose(lower_lim_late(low, high, mid))
        _: False = linarith(late(N), high(N), K < lower_lim(u))
    no: ~(K < lower_lim(u)) = auto
    le: lower_lim(u) <= K = linarith(no)
    return auto


@theorem(theory="ergodic")
def lower_lim_mono(u: Fn[nat, real], v: Fn[nat, real], K: real):
    ul, uh, vh, near = given(
        all(-K <= u(n) for n in nat),
        all(u(n) <= K for n in nat),
        all(v(n) <= K for n in nat),
        all(
            all(
                implies(
                    0 < e,
                    any(
                        all(
                            implies(N1 <= n, any(N <= m and u(m) <= v(n) + e for m in nat))
                            for n in nat
                        )
                        for N1 in nat
                    ),
                )
                for N in nat
            )
            for e in real
        ),
    )
    show(lower_lim(u) <= lower_lim(v))
    if lower_lim(v) < lower_lim(u):
        e = (lower_lim(u) - lower_lim(v)) / 3
        pos: 0 < e = linarith
        below: lower_lim(u) - e < lower_lim(u) = linarith
        N, late = choose(lower_lim_late(ul, uh, below))
        N1, close = choose(near(e, N, pos))
        for n in nat:
            if N1 <= n:
                m, both = choose(close(n))
                _: N <= m = L.conjD1(both)
                b: u(m) <= v(n) + e = L.conjD2(both)
                _: lower_lim(u) - e - e <= v(n) = linarith(b, late(m))
        ge: lower_lim(u) - e - e <= lower_lim(v) = lower_lim_ge(v, K, N1, lower_lim(u) - e - e)
        _: False = linarith(ge, lower_lim(v) < lower_lim(u))
    no: ~(lower_lim(v) < lower_lim(u)) = auto
    return linarith(no)


@theorem(theory="ergodic")
def lower_lim_neg(u: Fn[nat, real], K: real):
    """The lower limit is at most the upper limit, which is minus the lower limit of ``-u``."""
    low, high = given(all(-K <= u(n) for n in nat), all(u(n) <= K for n in nat))
    show(lower_lim(u) + lower_lim(lambda n: -u(n)) <= 0)
    if 0 < lower_lim(u) + lower_lim(lambda n: -u(n)):
        e = (lower_lim(u) + lower_lim(lambda n: -u(n))) / 3
        for n in nat:
            nl: -K <= -u(n) = linarith(high(n))
        for n in nat:
            nh: -u(n) <= K = linarith(low(n))
        b1: lower_lim(u) - e < lower_lim(u) = linarith
        b2: lower_lim(lambda n: -u(n)) - e < lower_lim(lambda n: -u(n)) = linarith
        N1, late1 = choose(lower_lim_late(low, high, b1))
        N2, late2 = choose(lower_lim_late(nl, nh, b2))
        _: False = linarith(
            late1(N1 + N2), late2(N1 + N2), 0 < lower_lim(u) + lower_lim(lambda n: -u(n))
        )
    no: ~(0 < lower_lim(u) + lower_lim(lambda n: -u(n))) = auto
    return linarith(no)


@theorem(theory="ergodic")
def lower_lim_seq_lim(u: Fn[nat, real], K: real):
    """If the lower limit is not below the upper limit, the sequence converges."""
    low, high, zero = given(
        all(-K <= u(n) for n in nat),
        all(u(n) <= K for n in nat),
        0 <= lower_lim(u) + lower_lim(lambda n: -u(n)),
    )
    show(seq_lim(u, lower_lim(u)))
    for n in nat:
        nl: -K <= -u(n) = linarith(high(n))
    for n in nat:
        nh: -u(n) <= K = linarith(low(n))
    for e in real:
        if 0 < e:
            b1: lower_lim(u) - e / 2 < lower_lim(u) = linarith
            b2: lower_lim(lambda n: -u(n)) - e / 2 < lower_lim(lambda n: -u(n)) = linarith
            N1, late1 = choose(lower_lim_late(low, high, b1))
            N2, late2 = choose(lower_lim_late(nl, nh, b2))
            for n in nat:
                if N1 + N2 <= n:
                    _: abs(u(n) - lower_lim(u)) < e = linarith(late1(n), late2(n), zero, 0 < e)
            _: any(all(implies(N <= n, abs(u(n) - lower_lim(u)) < e) for n in nat) for N in nat) = (
                by(witness=N1 + N2)
            )
    return L.seq_lim_def


# --- iterates of a map and sums along an orbit ---------------------------------------------------


@theorem(theory="ergodic")
def iterate_add(T: Fn[a, a], m: nat, n: nat, w: a):
    show(iterate(T, m + n, w) == iterate(T, n, iterate(T, m, w)))
    match n:
        case 0:
            _: iterate(T, m + 0, w) == iterate(T, m, w) == iterate(T, 0, iterate(T, m, w)) = by(
                L.add_0_right, L.iterate_def_1
            )
        case Suc(k):
            ih = iterate_add(T, m, k, w)
            assoc: m + Suc(k) == Suc(m + k) = auto
            _: (
                iterate(T, m + Suc(k), w)
                == iterate(T, Suc(m + k), w)
                == T(iterate(T, m + k, w))
                == T(iterate(T, k, iterate(T, m, w)))
                == iterate(T, Suc(k), iterate(T, m, w))
            ) = by(assoc, L.iterate_def_2, ih, L.iterate_def_2)


@theorem(theory="ergodic")
def iterate_one(T: Fn[a, a], w: a):
    show(iterate(T, 1, w) == T(w))
    one: 1 == Suc(0) = auto
    _: iterate(T, 1, w) == iterate(T, Suc(0), w) == T(iterate(T, 0, w)) == T(w) = by(
        one, L.iterate_def_2, L.iterate_def_1
    )


@theorem(theory="ergodic")
def iterate_inside(T: Fn[a, a], n: nat, w: a):
    show(iterate(T, n + 1, w) == iterate(T, n, T(w)))
    comm: n + 1 == 1 + n = auto
    _: (
        iterate(T, n + 1, w)
        == iterate(T, 1 + n, w)
        == iterate(T, n, iterate(T, 1, w))
        == iterate(T, n, T(w))
    ) = by(comm, iterate_add, iterate_one)


@theorem(theory="ergodic")
def orbit_sum_0(T: Fn[a, a], f: Fn[a, real], w: a):
    show(orbit_sum(T, f, 0, w) == 0)
    _: orbit_sum(T, f, 0, w) == psum(lambda i: f(iterate(T, i, w)), 0) == 0 = by(
        L.orbit_sum_def, L.psum_def_1
    )


@theorem(theory="ergodic")
def orbit_sum_Suc(T: Fn[a, a], f: Fn[a, real], n: nat, w: a):
    show(orbit_sum(T, f, Suc(n), w) == orbit_sum(T, f, n, w) + f(iterate(T, n, w)))
    _: (
        orbit_sum(T, f, Suc(n), w)
        == psum(lambda i: f(iterate(T, i, w)), Suc(n))
        == psum(lambda i: f(iterate(T, i, w)), n) + f(iterate(T, n, w))
        == orbit_sum(T, f, n, w) + f(iterate(T, n, w))
    ) = by(L.orbit_sum_def, L.psum_def_2, L.orbit_sum_def)


@theorem(theory="ergodic")
def orbit_sum_add(T: Fn[a, a], f: Fn[a, real], m: nat, n: nat, w: a):
    show(orbit_sum(T, f, m + n, w) == orbit_sum(T, f, m, w) + orbit_sum(T, f, n, iterate(T, m, w)))
    match n:
        case 0:
            z: orbit_sum(T, f, 0, iterate(T, m, w)) == 0 = orbit_sum_0
            z2: orbit_sum(T, f, m + 0, w) == orbit_sum(T, f, m, w) = by((L.add_0_right,))
            _: orbit_sum(T, f, m + 0, w) == orbit_sum(T, f, m, w) + orbit_sum(
                T, f, 0, iterate(T, m, w)
            ) = linarith(z, z2)
        case Suc(k):
            ih = orbit_sum_add(T, f, m, k, w)
            assoc: m + Suc(k) == Suc(m + k) = auto
            s1: (
                orbit_sum(T, f, m + Suc(k), w)
                == orbit_sum(T, f, Suc(m + k), w)
                == orbit_sum(T, f, m + k, w) + f(iterate(T, m + k, w))
            ) = by(assoc, orbit_sum_Suc)
            s2: orbit_sum(T, f, Suc(k), iterate(T, m, w)) == orbit_sum(
                T, f, k, iterate(T, m, w)
            ) + f(iterate(T, k, iterate(T, m, w))) = orbit_sum_Suc
            s3: f(iterate(T, m + k, w)) == f(iterate(T, k, iterate(T, m, w))) = by((iterate_add,))
            _: orbit_sum(T, f, m + Suc(k), w) == orbit_sum(T, f, m, w) + orbit_sum(
                T, f, Suc(k), iterate(T, m, w)
            ) = linarith(ih, s1, s2, s3)


@theorem(theory="ergodic")
def orbit_sum_cocycle(T: Fn[a, a], f: Fn[a, real]):
    """The sums along an orbit are an additive cocycle."""
    show(subadditive_cocycle(T, orbit_sum(T, f)))
    for m in nat:
        for n in nat:
            for w in a:
                e: orbit_sum(T, f, m + n, w) == orbit_sum(T, f, m, w) + orbit_sum(
                    T, f, n, iterate(T, m, w)
                ) = orbit_sum_add
                _: orbit_sum(T, f, m + n, w) <= orbit_sum(T, f, m, w) + orbit_sum(
                    T, f, n, iterate(T, m, w)
                ) = linarith(e)
    return L.subadditive_cocycle_def


@theorem(theory="ergodic")
def real_add1(n: nat):
    show(real(n + 1) == real(n) + 1)
    _: real(n + 1) == real(n) + of_nat(1) == real(n) + 1 = by(L.real_of_nat_add, L.real_one_def)


@theorem(theory="ergodic")
def nat_above(e: real, b: real):
    """A multiple of e > 0 passes every bound."""
    pos = given(0 < e)
    show(any(b <= real(N) * e for N in nat))
    N, big = choose(L.real_arch_simple(x=b / e))
    r: b <= real(N) * e = L.real_le_ldiv_eq(pos, big)
    return by(r, witness=N)


@theorem(theory="ergodic")
def real_Suc(n: nat):
    show(real(Suc(n)) == real(n) + 1)
    e: Suc(n) == n + 1 = auto
    _: real(Suc(n)) == real(n + 1) == real(n) + of_nat(1) == real(n) + 1 = by(
        e, L.real_of_nat_add, L.real_one_def
    )


@theorem(theory="ergodic")
def orbit_sum_ge(T: Fn[a, a], f: Fn[a, real], c: real, n: nat, w: a):
    low = given(all(implies(i < n, c <= f(iterate(T, i, w))) for i in nat))
    show(real(n) * c <= orbit_sum(T, f, n, w))
    match n:
        case 0:
            z: orbit_sum(T, f, 0, w) == 0 = orbit_sum_0
            z1: real(nat(0)) == 0 = L.real_zero_def
            z0: real(nat(0)) * c == 0 * c == 0 = by(z1, L.real_mul_lzero)
            _: real(nat(0)) * c <= orbit_sum(T, f, 0, w) = linarith(z, z0)
        case Suc(k):
            for i in nat:
                if i < k:
                    lt: i < Suc(k) = linarith
                    _: c <= f(iterate(T, i, w)) = low
            ih: real(k) * c <= orbit_sum(T, f, k, w) = orbit_sum_ge(T, f, c, k, w)
            lt: k < Suc(k) = linarith
            last: c <= f(iterate(T, k, w)) = low
            s: orbit_sum(T, f, Suc(k), w) == orbit_sum(T, f, k, w) + f(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            r1: real(Suc(k)) == real(k) + 1 = real_Suc
            r: real(Suc(k)) * c == (real(k) + 1) * c == real(k) * c + c = by(r1, ring)
            _: real(Suc(k)) * c <= orbit_sum(T, f, Suc(k), w) = linarith(ih, last, s, r)


@theorem(theory="ergodic")
def orbit_mono(T: Fn[a, a], G: Fn[a, real], n: nat, w: a):
    up = given(all(G(w) <= G(T(w)) for w in a))
    show(G(w) <= G(iterate(T, n, w)))
    match n:
        case 0:
            _: G(w) <= G(iterate(T, 0, w)) = by(L.iterate_def_1, L.real_le_refl)
        case Suc(k):
            ih = orbit_mono(T, G, k, w)
            s: G(iterate(T, k, w)) <= G(T(iterate(T, k, w))) = up
            e: G(iterate(T, Suc(k), w)) == G(T(iterate(T, k, w))) = by((L.iterate_def_2,))
            _: G(w) <= G(iterate(T, Suc(k), w)) = linarith(ih, s, e)


@theorem(theory="ergodic")
def cocycle_split(T: Fn[a, a], g: Fn[nat, a, real], m: nat, n: nat, w: a):
    coc = given(subadditive_cocycle(T, g))
    show(g(m + n, w) <= g(m, w) + g(n, iterate(T, m, w)))
    sub: all(
        all(all(g(m + n, w) <= g(m, w) + g(n, iterate(T, m, w)) for w in a) for n in nat)
        for m in nat
    ) = L.subadditive_cocycle_def(coc)
    return sub


@theorem(theory="ergodic")
def nat_mul_mono(K: real, m: nat, n: nat):
    pos, le = given(0 <= K, m <= n)
    show(real(m) * K <= real(n) * K)
    le2 = L.real_of_nat_le(le)
    r: K * real(m) <= K * real(n) = L.real_le_lmul(pos, le2)
    return linarith(r)


# --- the block argument, for one orbit -----------------------------------------------------------


@theorem(theory="ergodic")
def cover(T: Fn[a, a], g: Fn[nat, a, real], F: Fn[a, real], K: real, N: nat, n: nat, w: a):
    """Greedy blocks: every point starts a block of length at most N on which g is at most the
    sum of F."""
    pos, coc, high, low, start = given(
        0 <= K,
        subadditive_cocycle(T, g),
        all(all(g(n, w) <= real(n) * K for w in a) for n in nat),
        all(-K <= F(w) for w in a),
        all(any(1 <= l and l <= N and g(l, w) <= orbit_sum(T, F, l, w) for l in nat) for w in a),
    )
    show(g(n, w) <= orbit_sum(T, F, n, w) + 2 * real(N) * K)
    decreasing(n)
    l, more = choose(start(w))
    l1: 1 <= l = by(auto, more)
    lN: l <= N = by(auto, more)
    block: g(l, w) <= orbit_sum(T, F, l, w) = by(auto, more)
    if l <= n:
        v = iterate(T, l, w)
        ih: g(n - l, v) <= orbit_sum(T, F, n - l, v) + 2 * real(N) * K = cover(
            T, g, F, K, N, n - l, v
        )
        split: l + (n - l) == n = auto
        c2: g(n, w) == g(l + (n - l), w) <= g(l, w) + g(n - l, v) = by(split, cocycle_split(coc))
        s2: (
            orbit_sum(T, F, n, w)
            == orbit_sum(T, F, l + (n - l), w)
            == orbit_sum(T, F, l, w) + orbit_sum(T, F, n - l, v)
        ) = by(split, orbit_sum_add)
        return linarith(ih, c2, s2, block)
    else:
        nN: n <= N = linarith
        nN3: real(n) * K <= real(N) * K = nat_mul_mono(pos, nN)
        hi: g(n, w) <= real(n) * K = high
        for i in nat:
            if i < n:
                _: -K <= F(iterate(T, i, w)) = low
        lo: real(n) * -K <= orbit_sum(T, F, n, w) = orbit_sum_ge
        lo2: real(n) * -K == -(real(n) * K) = ring
        r: 2 * real(N) * K == 2 * (real(N) * K) = ring
        return linarith(nN3, hi, lo, lo2, r)


@theorem(theory="ergodic")
def max_ge_left(x: real, y: real):
    show(x <= max(x, y))
    r: x <= x = L.real_le_refl
    either: x <= x or x <= y = auto
    return L.real_le_max(either)


@theorem(theory="ergodic")
def max_ge_right(x: real, y: real):
    show(y <= max(x, y))
    r: y <= y = L.real_le_refl
    either: y <= x or y <= y = auto
    return L.real_le_max(either)


@theorem(theory="ergodic")
def real_pos_nat(n: nat):
    h = given(1 <= n)
    show(0 < real(n))
    lt: 0 < n = linarith(h)
    r = L.real_of_nat_lt(lt)
    z: real(nat(0)) == 0 = L.real_zero_def
    return linarith(r, z)


@theorem(theory="ergodic")
def cut_rate_ge(g: Fn[nat, a, real], K: real, n: nat, w: a):
    show(-K <= cut_rate(g, K, n, w))
    m: -K <= max(g(n, w) / real(n), -K) = max_ge_right
    return L.cut_rate_def(m)


@theorem(theory="ergodic")
def cut_rate_value(g: Fn[nat, a, real], K: real, n: nat, w: a):
    h = given(1 <= n)
    show(g(n, w) <= real(n) * cut_rate(g, K, n, w))
    p: 0 < real(n) = real_pos_nat(h)
    m: g(n, w) / real(n) <= max(g(n, w) / real(n), -K) = max_ge_left
    m2: g(n, w) / real(n) <= cut_rate(g, K, n, w) = L.cut_rate_def(m)
    m3: g(n, w) <= cut_rate(g, K, n, w) * real(n) = L.real_le_ldiv_eq(p, m2)
    return linarith(m3)


@theorem(theory="ergodic")
def cut_rate_le(g: Fn[nat, a, real], K: real, n: nat, w: a, y: real):
    h, low, le = given(1 <= n, -K <= y, g(n, w) <= real(n) * y)
    show(cut_rate(g, K, n, w) <= y)
    p: 0 < real(n) = real_pos_nat(h)
    le2: g(n, w) <= y * real(n) = linarith(le)
    q: g(n, w) / real(n) <= y = L.real_le_ldiv_eq(p, le2)
    both: g(n, w) / real(n) <= y and -K <= y = auto
    m: max(g(n, w) / real(n), -K) <= y = L.real_max_le(both)
    return L.cut_rate_def(m)


@theorem(theory="ergodic")
def cut_rate_high(g: Fn[nat, a, real], K: real, n: nat, w: a):
    pos, high = given(0 <= K, all(all(g(n, w) <= real(n) * K for w in a) for n in nat))
    show(cut_rate(g, K, n, w) <= K)
    if 1 <= n:
        low: -K <= K = linarith(pos)
        hi: g(n, w) <= real(n) * K = high
        _: cut_rate(g, K, n, w) <= K = cut_rate_le(low, hi)
    else:
        n0: n == 0 = linarith
        z: real(n) == real(nat(0)) == 0 = by(n0, L.real_zero_def)
        q: g(n, w) / real(n) == g(n, w) / 0 == g(n, w) * real_inverse(0) == g(n, w) * 0 == 0 = by(
            z, L.real_divide_def, L.real_inv_0, L.real_mul_rzero
        )
        q2: g(n, w) / real(n) <= K = linarith(q, pos)
        low: -K <= K = linarith(pos)
        both: g(n, w) / real(n) <= K and -K <= K = auto
        m: max(g(n, w) / real(n), -K) <= K = L.real_max_le(both)
        _: cut_rate(g, K, n, w) <= K = L.cut_rate_def(m)


@theorem(theory="ergodic")
def lower_rate_bounds(g: Fn[nat, a, real], K: real, w: a):
    pos, high = given(0 <= K, all(all(g(n, w) <= real(n) * K for w in a) for n in nat))
    show(-K <= lower_rate(g, K, w) and lower_rate(g, K, w) <= K)
    for n in nat:
        l: -K <= cut_rate(g, K, n, w) = cut_rate_ge
    for n in nat:
        h: cut_rate(g, K, n, w) <= K = cut_rate_high(pos, high)
    b = lower_lim_bounds(l, h)
    return L.lower_rate_def(b)


@theorem(theory="ergodic")
def lower_rate_block(g: Fn[nat, a, real], K: real, w: a, e: real):
    """From every point some block has an average close to the lower rate."""
    pos, high, epos = given(0 <= K, all(all(g(n, w) <= real(n) * K for w in a) for n in nat), 0 < e)
    show(any(1 <= l and g(l, w) <= real(l) * (lower_rate(g, K, w) + e) for l in nat))
    for n in nat:
        h: cut_rate(g, K, n, w) <= K = cut_rate_high(pos, high)
    d: lower_rate(g, K, w) == lower_lim(lambda n: cut_rate(g, K, n, w)) = L.lower_rate_def
    lt: lower_lim(lambda n: cut_rate(g, K, n, w)) < lower_rate(g, K, w) + e = linarith(d, epos)
    l, more = choose(lower_lim_often(h, lt, N=1))
    l1: 1 <= l = L.conjD1(more)
    r: cut_rate(g, K, l, w) < lower_rate(g, K, w) + e = L.conjD2(more)
    r1: cut_rate(g, K, l, w) <= lower_rate(g, K, w) + e = linarith(r)
    v: g(l, w) <= real(l) * cut_rate(g, K, l, w) = cut_rate_value(l1)
    p: 0 < real(l) = real_pos_nat(l1)
    p0: 0 <= real(l) = linarith(p)
    m: real(l) * cut_rate(g, K, l, w) <= real(l) * (
        lower_rate(g, K, w) + e
    ) = L.real_le_lmul(p0, r1)
    f: g(l, w) <= real(l) * (lower_rate(g, K, w) + e) = linarith(v, m)
    both: 1 <= l and g(l, w) <= real(l) * (lower_rate(g, K, w) + e) = auto
    return by(both, witness=l)


@theorem(theory="ergodic")
def lower_rate_mono(T: Fn[a, a], g: Fn[nat, a, real], K: real, w: a):
    """The lower rate does not decrease along an orbit."""
    pos, high, coc = given(
        0 <= K, all(all(g(n, w) <= real(n) * K for w in a) for n in nat), subadditive_cocycle(T, g)
    )
    show(lower_rate(g, K, w) <= lower_rate(g, K, T(w)))
    for n in nat:
        l: -K <= cut_rate(g, K, n, w) = cut_rate_ge
    for n in nat:
        h: cut_rate(g, K, n, w) <= K = cut_rate_high(pos, high)
    for n in nat:
        h2: cut_rate(g, K, n, T(w)) <= K = cut_rate_high(pos, high)
    for e in real:
        for N in nat:
            if 0 < e:
                N1, big = choose(nat_above(e, 2 * K))
                for n in nat:
                    if N + N1 + 1 <= n:
                        n1: 1 <= n = linarith
                        nN: N <= n + 1 = linarith
                        n2: 1 <= n + 1 = linarith
                        le: N1 <= n = linarith
                        e0: 0 <= e = linarith
                        b2: real(N1) * e <= real(n) * e = nat_mul_mono(e0, le)
                        v = cut_rate(g, K, n, T(w))
                        vl: -K <= v = cut_rate_ge
                        val: g(n, T(w)) <= real(n) * v = cut_rate_value(n1)
                        one: iterate(T, 1, w) == T(w) = iterate_one
                        c0: g(1 + n, w) <= g(1, w) + g(n, iterate(T, 1, w)) = cocycle_split(coc)
                        comm: n + 1 == 1 + n = auto
                        c: (
                            g(n + 1, w)
                            == g(1 + n, w)
                            <= g(1, w) + g(n, iterate(T, 1, w))
                            == g(1, w) + g(n, T(w))
                        ) = by(comm, c0, one)
                        u: real(nat(1)) == 1 = L.real_one_def
                        g1: g(1, w) <= real(nat(1)) * K = high
                        g1b: real(nat(1)) * K == 1 * K == K = by(u, L.real_mul_lid)
                        s: (
                            real(n + 1) * (v + e)
                            == (real(n) + 1) * (v + e)
                            == real(n) * v + real(n) * e + v + e
                        ) = by(real_add1, ring)
                        t: g(n + 1, w) <= real(n + 1) * (
                            v + e
                        ) = linarith(c, g1, g1b, val, s, b2, big, vl, 0 < e)
                        vl2: -K <= v + e = linarith(vl, 0 < e)
                        f: cut_rate(g, K, n + 1, w) <= v + e = cut_rate_le(n2, vl2, t)
                        both: (
                            N <= n + 1 and cut_rate(g, K, n + 1, w) <= cut_rate(g, K, n, T(w)) + e
                        ) = auto
                        _: any(
                            N <= m and cut_rate(g, K, m, w) <= cut_rate(g, K, n, T(w)) + e
                            for m in nat
                        ) = by(both, witness=n + 1)
                _: any(
                    all(
                        implies(
                            N2 <= n,
                            any(
                                N <= m and cut_rate(g, K, m, w) <= cut_rate(g, K, n, T(w)) + e
                                for m in nat
                            ),
                        )
                        for n in nat
                    )
                    for N2 in nat
                ) = by(witness=N + N1 + 1)
    r: lower_lim(lambda n: cut_rate(g, K, n, w)) <= lower_lim(
        lambda n: cut_rate(g, K, n, T(w))
    ) = lower_lim_mono
    d1: lower_rate(g, K, w) == lower_lim(lambda n: cut_rate(g, K, n, w)) = L.lower_rate_def
    d2: lower_rate(g, K, T(w)) == lower_lim(lambda n: cut_rate(g, K, n, T(w))) = L.lower_rate_def
    return linarith(r, d1, d2)


# --- maps that preserve probabilities, and expectations ------------------------------------------


@theorem(theory="ergodic")
def map_event(
    M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], T: Fn[a, b], A: Set[b]
):
    """The preimage of an event is an event of the same probability."""
    pres, ev = given(measure_map(M, P, N, Q, T), A in N)
    show({w for w in a if T(w) in A} in M and P({w for w in a if T(w) in A}) == Q(A))
    every: all(
        implies(A in N, {w for w in a if T(w) in A} in M and P({w for w in a if T(w) in A}) == Q(A))
        for A in events_b
    ) = L.measure_map_def(pres)
    return by(every, ev)


@theorem(theory="ergodic")
def map_rv(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
):
    """A random variable on the image gives one on the source."""
    pres, rv = given(measure_map(M, P, N, Q, T), random_var(N, X))
    show(random_var(M, lambda w: X(T(w))))
    levels: all({w for w in b if X(w) <= c} in N for c in real) = L.random_var_def(rv)
    for c in real:
        A = {w for w in b if X(w) <= c}
        both = map_event(pres, levels(c))
        inside: {w for w in a if T(w) in A} in M = L.conjD1(both)
        for w in a:
            same: (T(w) in A) == (X(T(w)) <= c) = L.member_collect
        sets: {w for w in a if T(w) in A} == {w for w in a if X(T(w)) <= c} = collect_cong(same)
        _: {w for w in a if X(T(w)) <= c} in M = by(sets, inside)
    return L.random_var_def


@theorem(theory="ergodic")
def map_lower_sum(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    s: real,
):
    """A finite sum below ``X`` gives the same sum below ``X`` composed with the map."""
    pres, low = given(measure_map(M, P, N, Q, T), lower_sum(N, Q, X, s))
    show(lower_sum(M, P, lambda w: X(T(w)), s))

    def simple(Y: Fn[a, real], n: nat, c: Fn[nat, real], A: Fn[nat, Set[a]]):
        return (
            all(0 <= c(i) for i in nat)
            and all(A(i) in M for i in nat)
            and all(psum(lambda i: c(i) if w in A(i) else 0, n) <= Y(w) for w in a)
            and s == psum(lambda i: c(i) * P(A(i)), n)
        )

    def simple_b(n: nat, c: Fn[nat, real], A: Fn[nat, Set[b]]):
        return (
            all(0 <= c(i) for i in nat)
            and all(A(i) in N for i in nat)
            and all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in b)
            and s == psum(lambda i: c(i) * Q(A(i)), n)
        )

    ex: any(any(any(simple_b(n, c, A) for A in event_seqs_b) for c in sequences) for n in nat) = (
        L.lower_sum_def(low)
    )
    n, ex1 = choose(ex)
    c, ex2 = choose(ex1)
    A, parts = choose(ex2)
    c_pos: all(0 <= c(i) for i in nat) = by(auto, parts)
    A_ev: all(A(i) in N for i in nat) = by(auto, parts)
    below: all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in b) = by(auto, parts)
    total: s == psum(lambda i: c(i) * Q(A(i)), n) = by(auto, parts)
    for i in nat:
        both = map_event(pres, A_ev(i))
        B_ev: {w for w in a if T(w) in A(i)} in M = L.conjD1(both)
    for i in nat:
        both = map_event(pres, A_ev(i))
        keep: P({w for w in a if T(w) in A(i)}) == Q(A(i)) = L.conjD2(both)
        same: (
            c(i) * Q(A(i))
            == c(i) * P({w for w in a if T(w) in A(i)})
            == c(i) * P({w for w in a if T(w) in A(i)})
        ) = by(keep, auto)
    for w in a:
        for i in nat:
            iff: (w in {w for w in a if T(w) in A(i)}) == (T(w) in A(i)) = L.member_collect
            e: (
                (c(i) if w in {w for w in a if T(w) in A(i)} else 0)
                == (c(i) if T(w) in A(i) else 0)
                == (c(i) if T(w) in A(i) else 0)
            ) = by(iff, auto)
        cong: psum(lambda i: c(i) if w in {w for w in a if T(w) in A(i)} else 0, n) == psum(
            lambda i: c(i) if T(w) in A(i) else 0, n
        ) = L.psum_cong
        b: psum(lambda i: c(i) if T(w) in A(i) else 0, n) <= X(T(w)) = below
        B_below: psum(lambda i: c(i) if w in {w for w in a if T(w) in A(i)} else 0, n) <= X(
            T(w)
        ) = linarith(cong, b)
    tot1: psum(lambda i: c(i) * Q(A(i)), n) == psum(
        lambda i: c(i) * P({w for w in a if T(w) in A(i)}), n
    ) = L.psum_cong
    tot2: s == psum(lambda i: c(i) * P({w for w in a if T(w) in A(i)}), n) = linarith(total, tot1)
    all4: simple(lambda w: X(T(w)), n, c, lambda i: {w for w in a if T(w) in A(i)}) = auto
    e1: any(simple(lambda w: X(T(w)), n, c, A) for A in event_seqs) = by(
        all4, witness=lambda i: {w for w in a if T(w) in A(i)}
    )
    e2: any(any(simple(lambda w: X(T(w)), n, c, A) for A in event_seqs) for c in sequences) = by(
        e1, witness=c
    )
    e3: any(
        any(any(simple(lambda w: X(T(w)), n, c, A) for A in event_seqs) for c in sequences)
        for n in nat
    ) = by(e2, witness=n)
    return L.lower_sum_def(e3)


@theorem(theory="ergodic")
def expect_pos_cong(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], m: real):
    h, eq = given(expect_pos(M, P, X, m), all(X(w) == Y(w) for w in a))
    show(expect_pos(M, P, Y, m))
    for w in a:
        _: X(w) == Y(w) = eq
    same: X == Y
    return by(same, h)


@theorem(theory="ergodic")
def expect_cong(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], m: real):
    h, eq = given(has_expect(M, P, X, m), all(X(w) == Y(w) for w in a))
    show(has_expect(M, P, Y, m))
    for w in a:
        _: X(w) == Y(w) = eq
    same: X == Y
    return by(same, h)


@theorem(theory="ergodic")
def expect_pos_upper(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real, s: real):
    h, low = given(expect_pos(M, P, X, m), lower_sum(M, P, X, s))
    show(s <= m)
    parts = L.expect_pos_def(h)
    upper = L.conjD1(parts)
    return by(upper, low)


@theorem(theory="ergodic")
def lower_sum_least(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real, b: real):
    h, low = given(
        expect_pos(M, P, X, m), all(implies(lower_sum(M, P, X, s), s <= b) for s in real)
    )
    show(m <= b)
    parts = L.expect_pos_def(h)
    least = L.conjD2(parts)
    return by(least, low)


@theorem(theory="ergodic")
def lower_sum_split(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], s: real):
    """A lower sum of X is also one of every Y above X cut off at some bound."""
    low = given(lower_sum(M, P, X, s))
    show(
        any(
            0 <= K
            and all(
                implies(
                    all(
                        implies(X(w) <= K, X(w) <= Y(w)) and implies(K <= X(w), K <= Y(w))
                        for w in a
                    ),
                    lower_sum(M, P, Y, s),
                )
                for Y in variables
            )
            for K in real
        )
    )

    def simple(Y: Fn[a, real], n: nat, c: Fn[nat, real], A: Fn[nat, Set[a]]):
        return (
            all(0 <= c(i) for i in nat)
            and all(A(i) in M for i in nat)
            and all(psum(lambda i: c(i) if w in A(i) else 0, n) <= Y(w) for w in a)
            and s == psum(lambda i: c(i) * P(A(i)), n)
        )

    ex: any(any(any(simple(X, n, c, A) for A in event_seqs) for c in sequences) for n in nat) = (
        L.lower_sum_def(low)
    )
    n, ex1 = choose(ex)
    c, ex2 = choose(ex1)
    A, parts = choose(ex2)
    c_pos: all(0 <= c(i) for i in nat) = by(auto, parts)
    A_ev: all(A(i) in M for i in nat) = by(auto, parts)
    below: all(psum(lambda i: c(i) if w in A(i) else 0, n) <= X(w) for w in a) = by(auto, parts)
    total: s == psum(lambda i: c(i) * P(A(i)), n) = by(auto, parts)
    K = psum(c, n)
    K_pos: 0 <= K = L.psum_nonneg(c_pos)
    for w in a:
        for i in nat:
            if w in A(i):
                _: (c(i) if w in A(i) else 0) <= c(i) = by(L.if_P, L.real_le_refl)
            else:
                _: (c(i) if w in A(i) else 0) <= c(i) = by(L.if_not_P, c_pos)
        cap: psum(lambda i: c(i) if w in A(i) else 0, n) <= K = L.psum_mono
    for Y in variables:
        if all(implies(X(w) <= K, X(w) <= Y(w)) and implies(K <= X(w), K <= Y(w)) for w in a):
            above: all(
                implies(X(w) <= K, X(w) <= Y(w)) and implies(K <= X(w), K <= Y(w)) for w in a
            )
            for w in a:
                h: implies(X(w) <= K, X(w) <= Y(w)) and implies(K <= X(w), K <= Y(w)) = above
                h1 = L.conjD1(h)
                h2 = L.conjD2(h)
                if X(w) <= K:
                    y1: X(w) <= Y(w) = h1
                    b: psum(lambda i: c(i) if w in A(i) else 0, n) <= Y(w) = linarith(y1, below(w))
                else:
                    ge: K <= X(w) = linarith
                    y2: K <= Y(w) = h2
                    b: psum(lambda i: c(i) if w in A(i) else 0, n) <= Y(w) = linarith(y2, cap(w))
            all4: simple(Y, n, c, A) = auto
            e1: any(simple(Y, n, c, A) for A in event_seqs) = by(all4, witness=A)
            e2: any(any(simple(Y, n, c, A) for A in event_seqs) for c in sequences) = by(
                e1, witness=c
            )
            e3: any(
                any(any(simple(Y, n, c, A) for A in event_seqs) for c in sequences) for n in nat
            ) = by(e2, witness=n)
            every: lower_sum(M, P, Y, s) = L.lower_sum_def(e3)
    both = L.conjI(K_pos, every)
    return by(both, witness=K)


@theorem(theory="ergodic")
def map_expect_le(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    p: real,
    q: real,
):
    """One half of the equality of the expectations."""
    pres, hx, hy = given(
        measure_map(M, P, N, Q, T), expect_pos(N, Q, X, p), expect_pos(M, P, lambda w: X(T(w)), q)
    )
    show(p <= q)
    for s in real:
        if lower_sum(N, Q, X, s):
            low: lower_sum(N, Q, X, s)
            up = map_lower_sum(pres, low)
            _: s <= q = expect_pos_upper(hy, up)
    return lower_sum_least(hx)


@theorem(theory="ergodic")
def map_bounded(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    p: real,
    K: real,
):
    """The other half for a bounded variable, from the first half for ``K - X``."""
    prob, probQ, pres, rv, hx, pos, high = given(
        prob_space(M, P),
        prob_space(N, Q),
        measure_map(M, P, N, Q, T),
        random_var(N, X),
        expect_pos(N, Q, X, p),
        all(0 <= X(w) for w in b),
        all(X(w) <= K for w in b),
    )
    show(expect_pos(M, P, lambda w: X(T(w)), p))
    ex: has_expect(N, Q, X, p) = L.expect_of_pos(probQ, rv, pos, hx)
    rvT = map_rv(pres, rv)
    for w in a:
        t1: -K <= X(T(w)) = linarith(pos(T(w)), high(T(w)))
    for w in a:
        t2: X(T(w)) <= K = high
    for w in a:
        t3: 0 <= X(T(w)) = pos
    q, eT = choose(L.expect_bounded(prob, rvT, t1, t2))
    pT: expect_pos(M, P, lambda w: X(T(w)), q) = L.pos_of_expect(eT, t3)
    le1: p <= q = map_expect_le(pres, hx, pT)
    k: has_expect(M, P, lambda w: K, K) = L.expect_const(prob)
    kQ: has_expect(N, Q, lambda w: K, K) = L.expect_const(probQ)
    n: has_expect(N, Q, lambda w: -1 * X(w), -1 * p) = L.expect_scale(ex)
    nT: has_expect(M, P, lambda w: -1 * X(T(w)), -1 * q) = L.expect_scale(eT)
    r: has_expect(N, Q, lambda w: K + -1 * X(w), K + -1 * p) = L.expect_add(kQ, n)
    rT: has_expect(M, P, lambda w: K + -1 * X(T(w)), K + -1 * q) = L.expect_add(k, nT)
    for w in b:
        r0: 0 <= K + -1 * X(w) = linarith(high(w))
    for w in a:
        rT0: 0 <= K + -1 * X(T(w)) = linarith(high(T(w)))
    r2: expect_pos(N, Q, lambda w: K + -1 * X(w), K + -1 * p) = L.pos_of_expect(r, r0)
    rT2: expect_pos(M, P, lambda w: K + -1 * X(T(w)), K + -1 * q) = L.pos_of_expect(rT, rT0)
    le2: K + -1 * p <= K + -1 * q = map_expect_le(pres, r2, rT2)
    e: q == p = linarith(le1, le2)
    return by(e, pT)


@theorem(theory="ergodic")
def map_expect_pos(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    p: real,
):
    """A measure-preserving map keeps the expectation of a nonnegative variable."""
    prob, probQ, pres, rv, hx, pos = given(
        prob_space(M, P),
        prob_space(N, Q),
        measure_map(M, P, N, Q, T),
        random_var(N, X),
        expect_pos(N, Q, X, p),
        all(0 <= X(w) for w in b),
    )
    show(expect_pos(M, P, lambda w: X(T(w)), p))
    for s in real:
        if lower_sum(M, P, lambda w: X(T(w)), s):
            low: lower_sum(M, P, lambda w: X(T(w)), s)
            K, both = choose(lower_sum_split(low))
            K0 = L.conjD1(both)
            every = L.conjD2(both)
            for w in a:
                if X(T(w)) <= K:
                    one: X(T(w)) <= min(X(T(w)), K) = linarith
                if K <= X(T(w)):
                    two: K <= min(X(T(w)), K) = linarith
                caps = L.conjI(one, two)
            cut: lower_sum(M, P, lambda w: min(X(T(w)), K), s) = every
            rvZ: random_var(N, lambda w: min(X(w), K)) = rv_min_const(probQ, rv)
            for w in b:
                z0: 0 <= min(X(w), K) = linarith(pos(w), K0)
            for w in b:
                z1: -K <= min(X(w), K) = linarith(z0(w), K0)
            for w in b:
                z2: min(X(w), K) <= K = linarith
            for w in b:
                z3: min(X(w), K) <= X(w) = linarith
            z, eZ = choose(L.expect_bounded(probQ, rvZ, z1, z2))
            pZ: expect_pos(N, Q, lambda w: min(X(w), K), z) = L.pos_of_expect(eZ, z0)
            pZT = map_bounded(prob, probQ, pres, rvZ, pZ, z0, z2, X=lambda w: min(X(w), K), K=K)
            le1: s <= z = expect_pos_upper(pZT, cut)
            le2: z <= p = L.expect_pos_mono(pZ, hx, z3)
            upper: s <= p = linarith(le1, le2)
    for r in real:
        if all(implies(lower_sum(M, P, lambda w: X(T(w)), s), s <= r) for s in real):
            for s in real:
                if lower_sum(N, Q, X, s):
                    low: lower_sum(N, Q, X, s)
                    up = map_lower_sum(pres, low)
                    _: s <= r = auto
            least: p <= r = lower_sum_least(hx)
    both = L.conjI(upper, least)
    return L.expect_pos_def(both)


@theorem(theory="ergodic")
def expect_split(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], m: real):
    """The positive and the negative part of a variable with an expectation, written with
    ``max``."""
    h = given(has_expect(M, P, X, m))
    show(
        any(
            any(
                random_var(M, lambda w: max(X(w), 0))
                and random_var(M, lambda w: max(-1 * X(w), 0))
                and expect_pos(M, P, lambda w: max(X(w), 0), p)
                and expect_pos(M, P, lambda w: max(-1 * X(w), 0), q)
                and m == p - q
                for q in real
            )
            for p in real
        )
    )
    parts = L.has_expect_def(h)
    prob = L.conjD1(parts)
    rest = L.conjD2(parts)
    rv = L.conjD1(rest)
    p, ex1 = choose(L.conjD2(rest))
    q, split = choose(ex1)
    up: expect_pos(M, P, lambda w: X(w) if 0 <= X(w) else 0, p) = by(auto, split)
    down: expect_pos(M, P, lambda w: 0 if 0 <= X(w) else -X(w), q) = by(auto, split)
    diff: m == p - q = by(auto, split)
    for w in a:
        if 0 <= X(w):
            up_max: max(X(w), 0) == (X(w) if 0 <= X(w) else 0) = by(L.if_P, linarith)
        else:
            up_max: max(X(w), 0) == (X(w) if 0 <= X(w) else 0) = by(L.if_not_P, linarith)
    for w in a:
        if 0 <= X(w):
            down_max: max(-1 * X(w), 0) == (0 if 0 <= X(w) else -X(w)) = by(L.if_P, linarith)
        else:
            down_max: max(-1 * X(w), 0) == (0 if 0 <= X(w) else -X(w)) = by(L.if_not_P, linarith)
    r1: random_var(M, lambda w: max(X(w), 0)) = rv_max_const(prob, rv)
    neg: random_var(M, lambda w: -1 * X(w)) = L.rv_scale(L.prob_space_sigma(prob), rv)
    r2: random_var(M, lambda w: max(-1 * X(w), 0)) = rv_max_const(prob, neg)
    for w in a:
        up_eq: (X(w) if 0 <= X(w) else 0) == max(X(w), 0) = up_max
    up2: expect_pos(M, P, lambda w: max(X(w), 0), p) = expect_pos_cong(up, up_eq)
    for w in a:
        down_eq: (0 if 0 <= X(w) else -X(w)) == max(-1 * X(w), 0) = down_max
    down2: expect_pos(M, P, lambda w: max(-1 * X(w), 0), q) = expect_pos_cong(down, down_eq)
    all5: (
        random_var(M, lambda w: max(X(w), 0))
        and random_var(M, lambda w: max(-1 * X(w), 0))
        and expect_pos(M, P, lambda w: max(X(w), 0), p)
        and expect_pos(M, P, lambda w: max(-1 * X(w), 0), q)
        and m == p - q
    ) = auto
    e1: any(
        random_var(M, lambda w: max(X(w), 0))
        and random_var(M, lambda w: max(-1 * X(w), 0))
        and expect_pos(M, P, lambda w: max(X(w), 0), p)
        and expect_pos(M, P, lambda w: max(-1 * X(w), 0), q)
        and m == p - q
        for q in real
    ) = by(all5, witness=q)
    return by(e1, witness=p)


@theorem(theory="ergodic")
def expect_join(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], p: real, q: real):
    """An expectation from those of the positive and the negative part."""
    prob, rx, r1, r2, up, down = given(
        prob_space(M, P),
        random_var(M, X),
        random_var(M, lambda w: max(X(w), 0)),
        random_var(M, lambda w: max(-1 * X(w), 0)),
        expect_pos(M, P, lambda w: max(X(w), 0), p),
        expect_pos(M, P, lambda w: max(-1 * X(w), 0), q),
    )
    show(has_expect(M, P, X, p - q))
    for w in a:
        s1: 0 <= max(X(w), 0) = linarith
    for w in a:
        s2: 0 <= max(-1 * X(w), 0) = linarith
    e1 = L.expect_of_pos(prob, r1, s1, up)
    e2 = L.expect_of_pos(prob, r2, s2, down)
    e3: has_expect(M, P, lambda w: -1 * max(-1 * X(w), 0), -1 * q) = L.expect_scale(e2)
    e4: has_expect(M, P, lambda w: max(X(w), 0) + -1 * max(-1 * X(w), 0), p + -1 * q) = (
        L.expect_add(e1, e3)
    )
    for w in a:
        eq: max(X(w), 0) + -1 * max(-1 * X(w), 0) == X(w) = linarith
    e5: has_expect(M, P, X, p + -1 * q) = expect_cong(e4, eq)
    r: p + -1 * q == p - q = ring
    return by(r, e5)


@theorem(theory="ergodic")
def map_expect(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    m: real,
):
    """A measure-preserving map between probability spaces keeps expectations."""
    prob, pres, h = given(prob_space(M, P), measure_map(M, P, N, Q, T), has_expect(N, Q, X, m))
    show(has_expect(M, P, lambda w: X(T(w)), m))
    probQ = L.expect_space(h)
    rX = L.expect_rv(h)
    p, ex1 = choose(expect_split(h))
    q, split = choose(ex1)
    r1: random_var(N, lambda w: max(X(w), 0)) = by(auto, split)
    r2: random_var(N, lambda w: max(-1 * X(w), 0)) = by(auto, split)
    up: expect_pos(N, Q, lambda w: max(X(w), 0), p) = by(auto, split)
    down: expect_pos(N, Q, lambda w: max(-1 * X(w), 0), q) = by(auto, split)
    diff: m == p - q = by(auto, split)
    for w in b:
        s1: 0 <= max(X(w), 0) = linarith
    for w in b:
        s2: 0 <= max(-1 * X(w), 0) = linarith
    upT = map_expect_pos(prob, probQ, pres, r1, up, s1, X=lambda w: max(X(w), 0))
    downT = map_expect_pos(prob, probQ, pres, r2, down, s2, X=lambda w: max(-1 * X(w), 0))
    rT = map_rv(pres, rX)
    r1T = map_rv(pres, r1, X=lambda w: max(X(w), 0))
    r2T = map_rv(pres, r2, X=lambda w: max(-1 * X(w), 0))
    j = expect_join(prob, rT, r1T, r2T, upT, downT)
    return by(diff, j)


@theorem(theory="ergodic")
def preserving_event(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], A: Set[a]):
    pres, ev = given(measure_preserving(M, P, T), A in M)
    show({w for w in a if T(w) in A} in M and P({w for w in a if T(w) in A}) == P(A))
    m = L.measure_preserving_def(pres)
    return map_event(m, ev)


@theorem(theory="ergodic")
def preserving_rv(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], X: Fn[a, real]):
    pres, rv = given(measure_preserving(M, P, T), random_var(M, X))
    show(random_var(M, lambda w: X(T(w))))
    m = L.measure_preserving_def(pres)
    return map_rv(m, rv)


@theorem(theory="ergodic")
def preserving_expect(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], X: Fn[a, real], m: real):
    """A measure-preserving map does not change the expectation."""
    pres, h = given(measure_preserving(M, P, T), has_expect(M, P, X, m))
    show(has_expect(M, P, lambda w: X(T(w)), m))
    mp = L.measure_preserving_def(pres)
    prob = L.expect_space(h)
    return map_expect(prob, mp, h)


# --- the lower rate as a random variable ---------------------------------------------------------


@theorem(theory="ergodic")
def lower_lim_rv(M: Set[Set[a]], P: Fn[Set[a], real], u: Fn[nat, a, real], K: real):
    prob, rv, low, high = given(
        prob_space(M, P),
        all(random_var(M, u(n)) for n in nat),
        all(all(-K <= u(n, w) for w in a) for n in nat),
        all(all(u(n, w) <= K for w in a) for n in nat),
    )
    show(random_var(M, lambda w: lower_lim(lambda n: u(n, w))))
    for c in real:

        def near(j: nat, N: nat, n: nat, w: a):
            return N <= n and u(n, w) < c + 1 / (real(j) + 1)

        for j in nat:
            for N in nat:
                for n in nat:
                    if N <= n:
                        for w in a:
                            iff: (u(n, w) < c + 1 / (real(j) + 1)) == near(j, N, n, w) = auto
                        same = collect_cong(iff)
                        lt: {
                            w for w in a if u(n, w) < c + 1 / (real(j) + 1)
                        } in M = L.rv_lt(L.prob_space_sigma(prob), rv(n))
                        x0: {w for w in a if near(j, N, n, w)} in M = by(same, lt)
                    else:
                        for w in a:
                            iff: False == near(j, N, n, w) = auto
                        same = collect_cong(iff)
                        no: {w for w in a if False} in M = L.event_const(L.prob_space_sigma(prob))
                        x0: {w for w in a if near(j, N, n, w)} in M = by(same, no)
                x1: {
                    w for w in a if any(near(j, N, n, w) for n in nat)
                } in M = L.event_ex(L.prob_space_sigma(prob), x0)
            x2: {
                w for w in a if all(any(near(j, N, n, w) for n in nat) for N in nat)
            } in M = L.event_all(L.prob_space_sigma(prob), x1)
        x3: {
            w for w in a if all(all(any(near(j, N, n, w) for n in nat) for N in nat) for j in nat)
        } in M = L.event_all(L.prob_space_sigma(prob), x2)
        for w in a:
            for n in nat:
                lw: -K <= u(n, w) = low
            for n in nat:
                hw: u(n, w) <= K = high
            if all(all(any(near(j, N, n, w) for n in nat) for N in nat) for j in nat):
                often: all(all(any(near(j, N, n, w) for n in nat) for N in nat) for j in nat)
                if c < lower_lim(lambda n: u(n, w)):
                    d = (lower_lim(lambda n: u(n, w)) - c) / 2
                    d0: 0 < d = linarith
                    j, tinies = choose(L.small_inverse(d0))
                    jj: j <= j = L.less_eq_refl
                    tiny: 1 / (real(j) + 1) < d = by(tinies, jj)
                    mid: c + d < lower_lim(lambda n: u(n, w)) = linarith
                    N, late = choose(lower_lim_late(lw, hw, mid))
                    n, both = choose(often(j, N))
                    Nn = L.conjD1(both)
                    un = L.conjD2(both)
                    _: False = linarith(late(n), un, tiny)
                no: ~(c < lower_lim(lambda n: u(n, w))) = auto
                one: lower_lim(lambda n: u(n, w)) <= c = linarith(no)
            if lower_lim(lambda n: u(n, w)) <= c:
                for j in nat:
                    for N in nat:
                        ip: 0 < 1 / (real(j) + 1) = L.small_inverse_pos
                        lt: lower_lim(lambda n: u(n, w)) < c + 1 / (
                            real(j) + 1
                        ) = linarith(ip, lower_lim(lambda n: u(n, w)) <= c)
                        _: any(near(j, N, n, w) for n in nat) = lower_lim_often(hw, lt)
                two: all(all(any(near(j, N, n, w) for n in nat) for N in nat) for j in nat)
            iff: all(all(any(near(j, N, n, w) for n in nat) for N in nat) for j in nat) == (
                lower_lim(lambda n: u(n, w)) <= c
            ) = by(auto, one, two)
        same = collect_cong(iff)
        _: {w for w in a if lower_lim(lambda n: u(n, w)) <= c} in M = by(same, x3)
    return L.random_var_def


@theorem(theory="ergodic")
def cut_rate_rv(M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], K: real, n: nat):
    prob, rv = given(prob_space(M, P), random_var(M, g(n)))
    show(random_var(M, cut_rate(g, K, n)))
    s: random_var(M, lambda w: real_inverse(real(n)) * g(n, w)) = L.rv_scale(
        L.prob_space_sigma(prob), rv
    )
    m: random_var(M, lambda w: max(real_inverse(real(n)) * g(n, w), -K)) = rv_max_const(prob, s)
    for w in a:
        q: (
            real_inverse(real(n)) * g(n, w) == g(n, w) * real_inverse(real(n)) == g(n, w) / real(n)
        ) = by(ring, L.real_divide_def)
        e: (
            max(real_inverse(real(n)) * g(n, w), -K)
            == max(g(n, w) / real(n), -K)
            == cut_rate(g, K, n, w)
        ) = by(q, L.cut_rate_def)
    return L.rv_same(m, e)


@theorem(theory="ergodic")
def lower_rate_rv(M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], K: real):
    prob, rv, pos, high = given(
        prob_space(M, P),
        all(random_var(M, g(n)) for n in nat),
        0 <= K,
        all(all(g(n, w) <= real(n) * K for w in a) for n in nat),
    )
    show(random_var(M, lower_rate(g, K)))
    for n in nat:
        r: random_var(M, cut_rate(g, K, n)) = cut_rate_rv(prob, rv(n))
    for n in nat:
        for w in a:
            l: -K <= cut_rate(g, K, n, w) = cut_rate_ge
    for n in nat:
        for w in a:
            h: cut_rate(g, K, n, w) <= K = cut_rate_high(pos, high)
    lim: random_var(M, lambda w: lower_lim(lambda n: cut_rate(g, K, n, w))) = lower_lim_rv(
        prob, r, l, h
    )
    for w in a:
        e: lower_lim(lambda n: cut_rate(g, K, n, w)) == lower_rate(g, K, w) = L.lower_rate_def
    return L.rv_same(lim, e)


# --- the lower rate has at least the expected growth ---------------------------------------------


@theorem(theory="ergodic")
def multiples_bounded(d: real, b: real):
    h = given(all(real(n) * d <= b for n in nat))
    show(d <= 0)
    if 0 < d:
        n, big = choose(nat_above(d, b + 1))
        _: False = linarith(big, h(n))
    no: ~(0 < d) = auto
    return linarith(no)


@theorem(theory="ergodic")
def iterate_expect(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], f: Fn[a, real], p: real, i: nat
):
    pres, h = given(measure_preserving(M, P, T), has_expect(M, P, f, p))
    show(has_expect(M, P, lambda w: f(iterate(T, i, w)), p))
    match i:
        case 0:
            for w in a:
                e: f(w) == f(iterate(T, 0, w)) = by(L.iterate_def_1, auto)
            _: has_expect(M, P, lambda w: f(iterate(T, 0, w)), p) = expect_cong(h, e)
        case Suc(k):
            fT = preserving_expect(pres, h)
            ih = iterate_expect(M, P, T, lambda w: f(T(w)), p, k)
            for w in a:
                e: f(T(iterate(T, k, w))) == f(iterate(T, Suc(k), w)) = by(L.iterate_def_2, auto)
            _: has_expect(M, P, lambda w: f(iterate(T, Suc(k), w)), p) = expect_cong(ih, e)


@theorem(theory="ergodic")
def orbit_sum_expect(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], f: Fn[a, real], p: real, n: nat
):
    prob, pres, h = given(prob_space(M, P), measure_preserving(M, P, T), has_expect(M, P, f, p))
    show(has_expect(M, P, orbit_sum(T, f, n), real(n) * p))
    match n:
        case 0:
            z: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(prob)
            for w in a:
                e: real(0) == orbit_sum(T, f, 0, w) = orbit_sum_0
            y: has_expect(M, P, orbit_sum(T, f, 0), 0) = expect_cong(z, e)
            z1: real(nat(0)) == 0 = L.real_zero_def
            z0: 0 == 0 * p == real(nat(0)) * p = by(L.real_mul_lzero, z1)
            _: has_expect(M, P, orbit_sum(T, f, 0), real(nat(0)) * p) = by(z0, y)
        case Suc(k):
            ih: has_expect(M, P, orbit_sum(T, f, k), real(k) * p) = orbit_sum_expect(
                M, P, T, f, p, k
            )
            last: has_expect(M, P, lambda w: f(iterate(T, k, w)), p) = iterate_expect(pres, h)
            s: has_expect(
                M, P, lambda w: orbit_sum(T, f, k, w) + f(iterate(T, k, w)), real(k) * p + p
            ) = L.expect_add(ih, last)
            for w in a:
                e: orbit_sum(T, f, k, w) + f(iterate(T, k, w)) == orbit_sum(
                    T, f, Suc(k), w
                ) = orbit_sum_Suc
            y: has_expect(M, P, orbit_sum(T, f, Suc(k)), real(k) * p + p) = expect_cong(s, e)
            r1: real(Suc(k)) == real(k) + 1 = real_Suc
            r: real(k) * p + p == (real(k) + 1) * p == real(Suc(k)) * p = by(ring, r1)
            _: has_expect(M, P, orbit_sum(T, f, Suc(k)), real(Suc(k)) * p) = by(r, y)


@theorem(theory="ergodic")
def eps_le(x: real, y: real):
    h = given(all(implies(0 < e, x <= y + e) for e in real))
    show(x <= y)
    if y < x:
        half: 0 < (x - y) / 2 = linarith
        b: x <= y + (x - y) / 2 = by(h, half)
        _: False = linarith(b, y < x)
    no: ~(y < x) = auto
    return linarith(no)


@theorem(theory="ergodic")
def no_block_event(
    M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], K: real, d: real, N: nat
):
    prob, rvg, rvG = given(
        prob_space(M, P), all(random_var(M, g(n)) for n in nat), random_var(M, lower_rate(g, K))
    )
    show({w for w in a if no_block(g, K, d, N, w)} in M)

    def fails(l: nat, w: a):
        return implies(1 <= l and l <= N, ~(g(l, w) <= real(l) * (lower_rate(g, K, w) + d)))

    for l in nat:
        if 1 <= l and l <= N:
            inside: 1 <= l and l <= N
            s: random_var(M, lambda w: -real(l) * lower_rate(g, K, w)) = L.rv_scale(
                L.prob_space_sigma(prob), rvG
            )
            s2: random_var(M, lambda w: g(l, w) + -real(l) * lower_rate(g, K, w)) = L.rv_add(
                L.prob_space_sigma(prob), rvg(l), s
            )
            s3: {
                w for w in a if g(l, w) + -real(l) * lower_rate(g, K, w) <= real(l) * d
            } in M = L.rv_le(s2)
            s4: {
                w for w in a if ~(g(l, w) + -real(l) * lower_rate(g, K, w) <= real(l) * d)
            } in M = L.event_not(L.prob_space_sigma(prob), s3)
            for w in a:
                r: (
                    real(l) * (lower_rate(g, K, w) + d)
                    == real(l) * lower_rate(g, K, w) + real(l) * d
                ) = ring
                r2: -real(l) * lower_rate(g, K, w) == -(real(l) * lower_rate(g, K, w)) = ring
                if g(l, w) + -real(l) * lower_rate(g, K, w) <= real(l) * d:
                    i1: g(l, w) <= real(l) * (
                        lower_rate(g, K, w) + d
                    ) = linarith(r, r2, g(l, w) + -real(l) * lower_rate(g, K, w) <= real(l) * d)
                if g(l, w) <= real(l) * (lower_rate(g, K, w) + d):
                    i2: g(l, w) + -real(l) * lower_rate(g, K, w) <= real(l) * d = linarith(
                        r, r2, g(l, w) <= real(l) * (lower_rate(g, K, w) + d)
                    )
                iff: (~(g(l, w) + -real(l) * lower_rate(g, K, w) <= real(l) * d)) == fails(
                    l, w
                ) = by(auto, i1, i2, inside)
            same = collect_cong(iff)
            ev: {w for w in a if fails(l, w)} in M = by(same, s4)
        else:
            for w in a:
                iff: True == fails(l, w) = auto
            same = collect_cong(iff)
            yes: {w for w in a if True} in M = L.event_const(L.prob_space_sigma(prob))
            ev: {w for w in a if fails(l, w)} in M = by(same, yes)
    every: {
        w for w in a if all(fails(l, w) for l in nat)
    } in M = L.event_all(L.prob_space_sigma(prob), ev)
    for w in a:
        iff: all(fails(l, w) for l in nat) == no_block(g, K, d, N, w) = L.no_block_def
    same = collect_cong(iff)
    return by(same, every)


@theorem(theory="ergodic")
def no_block_vanish(M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], K: real, d: real):
    """Long enough, a good block starts almost everywhere."""
    prob, ev, pos, high, d0 = given(
        prob_space(M, P),
        all({w for w in a if no_block(g, K, d, N, w)} in M for N in nat),
        0 <= K,
        all(all(g(n, w) <= real(n) * K for w in a) for n in nat),
        0 < d,
    )
    show(seq_lim(lambda N: P({w for w in a if no_block(g, K, d, N, w)}), 0))
    for N in nat:
        for w in a:
            if no_block(g, K, d, Suc(N), w):
                hb0: no_block(g, K, d, Suc(N), w)
                hb = L.no_block_def(hb0)
                for l in nat:
                    if 1 <= l and l <= N:
                        l1: 1 <= l = auto
                        l2: l <= N = auto
                        l3: l <= Suc(N) = auto
                        l4: 1 <= l and l <= Suc(N) = auto
                        nb: ~(g(l, w) <= real(l) * (lower_rate(g, K, w) + d)) = by(hb, l4)
                dec: no_block(g, K, d, N, w) = L.no_block_def(nb)
    for w in a:
        l, block = choose(lower_rate_block(pos, high, d0, w=w))
        if no_block(g, K, d, l, w):
            hb0: no_block(g, K, d, l, w)
            hb = L.no_block_def(hb0)
            l1: 1 <= l = L.conjD1(block)
            l2: l <= l = L.less_eq_refl
            l4: 1 <= l and l <= l = auto
            n0: ~(g(l, w) <= real(l) * (lower_rate(g, K, w) + d)) = by(hb, l4)
            _: False = by(auto, n0, block)
        nb: ~no_block(g, K, d, l, w) = auto
        _: any(~no_block(g, K, d, N, w) for N in nat) = by(nb, witness=l)
    gone: all(any(~no_block(g, K, d, N, w) for N in nat) for w in a)
    return prob_vanish(prob, ev, dec, gone)


@theorem(theory="ergodic")
def cover_rate(T: Fn[a, a], g: Fn[nat, a, real], K: real, d: real, N: nat, n: nat, w: a):
    """The value of g n against the lower rate along the orbit, with a penalty where no block
    of length at most N + 1 starts."""
    coc, pos, high, d0 = given(
        subadditive_cocycle(T, g),
        0 <= K,
        all(all(g(n, w) <= real(n) * K for w in a) for n in nat),
        0 < d,
    )

    def F(v: a):
        return lower_rate(g, K, v) + d + 2 * K * (1 if no_block(g, K, d, Suc(N), v) else 0)

    show(g(n, w) <= orbit_sum(T, lambda v: F(v), n, w) + 2 * real(Suc(N)) * K)
    for v in a:
        up: lower_rate(g, K, v) <= lower_rate(g, K, T(v)) = lower_rate_mono(pos, high, coc)
    for v in a:
        gb: -K <= lower_rate(g, K, v) and lower_rate(g, K, v) <= K = lower_rate_bounds(pos, high)
        G_low: -K <= lower_rate(g, K, v) = L.conjD1(gb)
    for v in a:
        if no_block(g, K, d, Suc(N), v):
            F_ge: lower_rate(g, K, v) + d <= F(v) = by(L.if_P, linarith)
        else:
            F_ge: lower_rate(g, K, v) + d <= F(v) = by(L.if_not_P, linarith)
    for v in a:
        F_low: -K <= F(v) = linarith(G_low(v), F_ge(v), d0)
    for v in a:
        if no_block(g, K, d, Suc(N), v):
            big0: lower_rate(g, K, v) + d + 2 * K * 1 <= F(v) = by(L.if_P, L.real_le_refl)
            big: K <= F(v) = linarith(big0, G_low(v), d0)
            one: iterate(T, 0, v) == v = L.iterate_def_1
            o1: Suc(0) == 1 = auto
            z = orbit_sum_0(T=T, f=lambda v: F(v), w=v)
            s: (
                orbit_sum(T, lambda v: F(v), Suc(0), v)
                == orbit_sum(T, lambda v: F(v), 0, v) + F(iterate(T, 0, v))
                == orbit_sum(T, lambda v: F(v), 0, v) + F(v)
            ) = by(orbit_sum_Suc, one)
            u: real(nat(1)) == 1 = L.real_one_def
            g1: g(1, v) <= real(nat(1)) * K = high
            g1b: real(nat(1)) * K == 1 * K == K = by(u, L.real_mul_lid)
            fin0: g(1, v) <= orbit_sum(T, lambda v: F(v), Suc(0), v) = linarith(s, z, g1, g1b, big)
            fin: g(1, v) <= orbit_sum(T, lambda v: F(v), 1, v) = by(o1, fin0)
            l1: 1 <= 1 = L.less_eq_refl
            l2: 1 <= Suc(N) = auto
            all3: 1 <= 1 and 1 <= Suc(N) and g(1, v) <= orbit_sum(T, lambda v: F(v), 1, v) = auto
            start: any(
                1 <= l and l <= Suc(N) and g(l, v) <= orbit_sum(T, lambda v: F(v), l, v)
                for l in nat
            ) = by(all3, witness=1)
        else:
            if ~any(
                1 <= l and l <= Suc(N) and g(l, v) <= real(l) * (lower_rate(g, K, v) + d)
                for l in nat
            ):
                none: ~any(
                    1 <= l and l <= Suc(N) and g(l, v) <= real(l) * (lower_rate(g, K, v) + d)
                    for l in nat
                )
                for l in nat:
                    if 1 <= l and l <= Suc(N):
                        rng: 1 <= l and l <= Suc(N)
                        if g(l, v) <= real(l) * (lower_rate(g, K, v) + d):
                            here: (
                                1 <= l
                                and l <= Suc(N)
                                and g(l, v) <= real(l) * (lower_rate(g, K, v) + d)
                            ) = auto
                            ex: any(
                                1 <= l
                                and l <= Suc(N)
                                and g(l, v) <= real(l) * (lower_rate(g, K, v) + d)
                                for l in nat
                            ) = by(here, witness=l)
                            _: False = by(auto, none, ex)
                        nb: ~(g(l, v) <= real(l) * (lower_rate(g, K, v) + d)) = auto
                nob: no_block(g, K, d, Suc(N), v) = L.no_block_def(nb)
                _: False = auto
            some: any(
                1 <= l and l <= Suc(N) and g(l, v) <= real(l) * (lower_rate(g, K, v) + d)
                for l in nat
            ) = auto
            l, parts = choose(some)
            p1: 1 <= l = by(auto, parts)
            p2: l <= Suc(N) = by(auto, parts)
            p3: g(l, v) <= real(l) * (lower_rate(g, K, v) + d) = by(auto, parts)
            for i in nat:
                if i < l:
                    m1: lower_rate(g, K, v) <= lower_rate(g, K, iterate(T, i, v)) = orbit_mono(up)
                    m2 = F_ge(iterate(T, i, v))
                    m3: lower_rate(g, K, v) + d <= F(iterate(T, i, v)) = linarith(m1, m2)
            sm: real(l) * (lower_rate(g, K, v) + d) <= orbit_sum(
                T, lambda v: F(v), l, v
            ) = orbit_sum_ge
            p4: g(l, v) <= orbit_sum(T, lambda v: F(v), l, v) = linarith(p3, sm)
            all3: 1 <= l and l <= Suc(N) and g(l, v) <= orbit_sum(T, lambda v: F(v), l, v) = auto
            start: any(
                1 <= l and l <= Suc(N) and g(l, v) <= orbit_sum(T, lambda v: F(v), l, v)
                for l in nat
            ) = by(all3, witness=l)
    return cover(pos, coc, high, F_low, start)


@theorem(theory="ergodic")
def cocycle_lower(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    T: Fn[a, a],
    g: Fn[nat, a, real],
    e: Fn[nat, real],
    K: real,
    c: real,
    m: real,
):
    """The heart of Kingman's theorem: E(g n) >= c n gives the lower limit of g n / n
    expectation at least c."""
    prob, pres, coc, pos, high, ex, rate, lim = given(
        prob_space(M, P),
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        0 <= K,
        all(all(g(n, w) <= real(n) * K for w in a) for n in nat),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
        has_expect(M, P, lower_rate(g, K), m),
    )
    show(c <= m)
    rvG: random_var(M, lower_rate(g, K)) = L.expect_rv(lim)
    for n in nat:
        rvg: random_var(M, g(n)) = L.expect_rv(ex(n))
    for d in real:
        if 0 < d:
            d0: 0 < d

            def miss(N: nat):
                return P({w for w in a if no_block(g, K, d, N, w)})

            for N in nat:
                ev: {w for w in a if no_block(g, K, d, N, w)} in M = no_block_event(prob, rvg, rvG)
            small: seq_lim(lambda N: miss(N), 0) = no_block_vanish(prob, ev, pos, high, d0)
            for N in nat:

                def F(v: a):
                    return (
                        lower_rate(g, K, v) + d + 2 * K * (1 if no_block(g, K, d, Suc(N), v) else 0)
                    )

                q = m + d + 2 * K * miss(Suc(N))
                f1: has_expect(M, P, lambda w: d, d) = L.expect_const(prob)
                f2: has_expect(M, P, lambda w: lower_rate(g, K, w) + d, m + d) = L.expect_add(
                    lim, f1
                )
                f3: has_expect(
                    M,
                    P,
                    lambda w: real(1) if w in {w for w in a if no_block(g, K, d, Suc(N), w)} else 0,
                    miss(Suc(N)),
                ) = L.expect_indicator(prob, ev(Suc(N)))
                for w in a:
                    mem: (w in {w for w in a if no_block(g, K, d, Suc(N), w)}) == no_block(
                        g, K, d, Suc(N), w
                    ) = L.member_collect
                    ind: (
                        (real(1) if w in {w for w in a if no_block(g, K, d, Suc(N), w)} else 0)
                        == (real(1) if no_block(g, K, d, Suc(N), w) else 0)
                        == (1 if no_block(g, K, d, Suc(N), w) else 0)
                    ) = by(mem, auto)
                f3b: has_expect(
                    M, P, lambda w: real(1) if no_block(g, K, d, Suc(N), w) else 0, miss(Suc(N))
                ) = expect_cong(f3, ind)
                f4: has_expect(
                    M,
                    P,
                    lambda w: 2 * K * (1 if no_block(g, K, d, Suc(N), w) else 0),
                    2 * K * miss(Suc(N)),
                ) = L.expect_scale(f3b)
                eF: has_expect(M, P, lambda w: F(w), q) = L.expect_add(f2, f4)
                b = 2 * real(Suc(N)) * K
                cb: has_expect(M, P, lambda w: b, b) = L.expect_const(prob)
                for n in nat:
                    so: has_expect(M, P, orbit_sum(T, lambda w: F(w), n), real(n) * q) = (
                        orbit_sum_expect(prob, pres, eF)
                    )
                    so2: has_expect(
                        M, P, lambda w: orbit_sum(T, lambda w: F(w), n, w) + b, real(n) * q + b
                    ) = L.expect_add(so, cb)
                    for w in a:
                        pt: g(n, w) <= orbit_sum(T, lambda w: F(w), n, w) + b = cover_rate(
                            coc, pos, high, d0
                        )
                    le1: e(n) <= real(n) * q + b = L.expect_mono(ex(n), so2, pt)
                    r: real(n) * (c - q) == real(n) * c - real(n) * q = ring
                    le2: real(n) * (c - q) <= b = linarith(r, le1, rate(n))
                neg: c - q <= 0 = multiples_bounded(le2)
                each: c <= m + d + 2 * K * miss(Suc(N)) = linarith(neg)
            for t in real:
                if 0 < t:
                    k1: 0 < 2 * K + 1 = linarith
                    t1: 0 < t / (2 * K + 1) = L.real_lt_div(0 < t, k1)
                    near = L.seq_lim_def(small)
                    N, close = choose(near(t1))
                    N1: N <= Suc(N) = auto
                    cl: abs(miss(Suc(N)) - 0) < t / (2 * K + 1) = by(close, N1)
                    cl2: miss(Suc(N)) <= t / (2 * K + 1) = linarith(cl)
                    k2: 0 <= 2 * K = linarith
                    cl3: 2 * K * miss(Suc(N)) <= 2 * K * (t / (2 * K + 1)) = L.real_le_lmul(k2, cl2)
                    if 2 * K + 1 == 0:
                        _: False = linarith
                    k3: ~(2 * K + 1 == 0) = auto
                    cl4: t / (2 * K + 1) * (2 * K + 1) == t = L.real_div_rmul(k3)
                    cl5: t / (2 * K + 1) * (2 * K + 1) == 2 * K * (t / (2 * K + 1)) + t / (
                        2 * K + 1
                    ) = ring
                    _: c <= m + d + t = linarith(each(N), cl3, cl4, cl5, t1)
            fine: c <= m + d = eps_le
    return eps_le


# --- the upper rate has at most the expected growth ----------------------------------------------


@theorem(theory="ergodic")
def psum_ge(u: Fn[nat, real], c: real, n: nat):
    low = given(all(implies(i < n, c <= u(i)) for i in nat))
    show(real(n) * c <= psum(u, n))
    match n:
        case 0:
            z: psum(u, 0) == 0 = L.psum_def_1
            z1: real(nat(0)) == 0 = L.real_zero_def
            z0: real(nat(0)) * c == 0 * c == 0 = by(z1, L.real_mul_lzero)
            _: real(nat(0)) * c <= psum(u, 0) = linarith(z, z0)
        case Suc(k):
            for i in nat:
                if i < k:
                    lt: i < Suc(k) = linarith
                    _: c <= u(i) = low
            ih: real(k) * c <= psum(u, k) = psum_ge(u, c, k)
            lt: k < Suc(k) = linarith
            last: c <= u(k) = low
            s: psum(u, Suc(k)) == psum(u, k) + u(k) = L.psum_def_2
            r1: real(Suc(k)) == real(k) + 1 = real_Suc
            r: real(Suc(k)) * c == (real(k) + 1) * c == real(k) * c + c = by(r1, ring)
            _: real(Suc(k)) * c <= psum(u, Suc(k)) = linarith(ih, last, s, r)


@theorem(theory="ergodic")
def psum_shift(u: Fn[nat, real], m: nat, k: nat):
    show(psum(lambda j: u(Suc(m) + j), k) == psum(lambda j: u(m + j), k) + u(m + k) - u(m))
    match k:
        case 0:
            x: psum(lambda j: u(Suc(m) + j), 0) == 0 = L.psum_def_1
            y: psum(lambda j: u(m + j), 0) == 0 = L.psum_def_1
            z: m + 0 == m = auto
            zz: u(m + 0) == u(m) == u(m) = by(z, auto)
            _: psum(lambda j: u(Suc(m) + j), 0) == psum(lambda j: u(m + j), 0) + u(m + 0) - u(
                m
            ) = linarith(x, y, zz)
        case Suc(i):
            ih = psum_shift(u, m, i)
            x: psum(lambda j: u(Suc(m) + j), Suc(i)) == psum(lambda j: u(Suc(m) + j), i) + u(
                Suc(m) + i
            ) = L.psum_def_2
            y: psum(lambda j: u(m + j), Suc(i)) == psum(lambda j: u(m + j), i) + u(
                m + i
            ) = L.psum_def_2
            z: Suc(m) + i == m + Suc(i) = auto
            zz: u(Suc(m) + i) == u(m + Suc(i)) == u(m + Suc(i)) = by(z, auto)
            _: psum(lambda j: u(Suc(m) + j), Suc(i)) == psum(lambda j: u(m + j), Suc(i)) + u(
                m + Suc(i)
            ) - u(m) = linarith(ih, x, y, zz)


@theorem(theory="ergodic")
def average_windows(T: Fn[a, a], g: Fn[nat, a, real], k: nat, m: nat, w: a):
    """The windows of length ``k`` along an orbit, bounded by the sum of ``g k``."""
    coc, neg = given(subadditive_cocycle(T, g), all(all(g(n, w) <= 0 for w in a) for n in nat))
    show(psum(lambda j: g(m + j, w), k) <= orbit_sum(T, g(k), m, w))
    match m:
        case 0:
            for j in nat:
                le: g(0 + j, w) <= 0 = neg
            for j in nat:
                z: 0 <= -g(0 + j, w) = linarith(le(j))
            for j in nat:
                z1: g(0 + j, w) <= (lambda j: real(0))(j) = by(auto, le)
            t: psum(lambda j: g(0 + j, w), k) <= psum(lambda j: real(0), k) = L.psum_mono(z1)
            for i in nat:
                rf: real(0) == 0 = L.eq_refl
            t0: psum(lambda j: real(0), k) == 0 = L.psum_zero(rf)
            o: orbit_sum(T, g(k), 0, w) == 0 = orbit_sum_0
            _: psum(lambda j: g(0 + j, w), k) <= orbit_sum(T, g(k), 0, w) = linarith(t, t0, o)
        case Suc(i):
            ih = average_windows(T, g, k, i, w)
            sh: psum(lambda j: g(Suc(i) + j, w), k) == psum(lambda j: g(i + j, w), k) + g(
                i + k, w
            ) - g(i, w) = psum_shift(u=lambda n: g(n, w))
            sp: g(i + k, w) <= g(i, w) + g(k, iterate(T, i, w)) = cocycle_split(coc)
            o: orbit_sum(T, g(k), Suc(i), w) == orbit_sum(T, g(k), i, w) + g(
                k, iterate(T, i, w)
            ) = orbit_sum_Suc
            _: psum(lambda j: g(Suc(i) + j, w), k) <= orbit_sum(
                T, g(k), Suc(i), w
            ) = linarith(ih, sh, sp, o)


@theorem(theory="ergodic")
def average_bound(T: Fn[a, a], g: Fn[nat, a, real], k: nat, m: nat, w: a):
    """The averages of ``g`` over long times are at most those of ``g k / k``."""
    coc, neg = given(subadditive_cocycle(T, g), all(all(g(n, w) <= 0 for w in a) for n in nat))
    show(real(k) * g(m + k, w) <= orbit_sum(T, g(k), m, w))
    for j in nat:
        if j < k:
            split: m + k == (m + j) + (k - j) = linarith
            sp: g((m + j) + (k - j), w) <= g(m + j, w) + g(
                k - j, iterate(T, m + j, w)
            ) = cocycle_split(coc)
            n0: g(k - j, iterate(T, m + j, w)) <= 0 = neg
            s2: g(m + k, w) == g((m + j) + (k - j), w) == g((m + j) + (k - j), w) = by(split, auto)
            low: g(m + k, w) <= g(m + j, w) = linarith(sp, n0, s2)
    ge: real(k) * g(m + k, w) <= psum(lambda j: g(m + j, w), k) = psum_ge
    av: psum(lambda j: g(m + j, w), k) <= orbit_sum(T, g(k), m, w) = average_windows(coc, neg)
    return linarith(ge, av)


@theorem(theory="ergodic")
def cut_rate_exact(g: Fn[nat, a, real], K: real, n: nat, w: a):
    h, low = given(1 <= n, -(real(n) * K) <= g(n, w))
    show(real(n) * cut_rate(g, K, n, w) <= g(n, w))
    p: 0 < real(n) = real_pos_nat(h)
    if real(n) == 0:
        _: False = linarith(p, real(n) == 0)
    nz: ~(real(n) == 0) = auto
    y = g(n, w) / real(n)
    val: y * real(n) == g(n, w) = L.real_div_rmul(nz)
    l1: -K * real(n) <= g(n, w) = linarith(low)
    l2: -K <= y = L.real_le_rdiv_eq(p, l1)
    l3: g(n, w) <= real(n) * y = linarith(val)
    c: cut_rate(g, K, n, w) <= y = cut_rate_le(h, l2, l3)
    p0: 0 <= real(n) = linarith(p)
    m: real(n) * cut_rate(g, K, n, w) <= real(n) * y = L.real_le_lmul(p0, c)
    return linarith(m, val)


@theorem(theory="ergodic")
def orbit_sum_scale(T: Fn[a, a], c: real, f: Fn[a, real], n: nat, w: a):
    show(orbit_sum(T, lambda v: c * f(v), n, w) == c * orbit_sum(T, f, n, w))
    match n:
        case 0:
            x: orbit_sum(T, lambda v: c * f(v), 0, w) == 0 = orbit_sum_0
            y: orbit_sum(T, f, 0, w) == 0 = orbit_sum_0
            z: c * orbit_sum(T, f, 0, w) == c * 0 == 0 = by(y, L.real_mul_rzero)
            _: orbit_sum(T, lambda v: c * f(v), 0, w) == c * orbit_sum(T, f, 0, w) = linarith(x, z)
        case Suc(k):
            ih = orbit_sum_scale(T, c, f, k, w)
            x: orbit_sum(T, lambda v: c * f(v), Suc(k), w) == orbit_sum(
                T, lambda v: c * f(v), k, w
            ) + c * f(iterate(T, k, w)) = orbit_sum_Suc
            y: orbit_sum(T, f, Suc(k), w) == orbit_sum(T, f, k, w) + f(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            z: (
                c * orbit_sum(T, f, Suc(k), w)
                == c * (orbit_sum(T, f, k, w) + f(iterate(T, k, w)))
                == c * orbit_sum(T, f, k, w) + c * f(iterate(T, k, w))
            ) = by(y, ring)
            _: orbit_sum(T, lambda v: c * f(v), Suc(k), w) == c * orbit_sum(
                T, f, Suc(k), w
            ) = linarith(ih, x, z)


@theorem(theory="ergodic")
def nat_mul_nonneg(K: real, n: nat):
    pos = given(0 <= K)
    show(0 <= real(n) * K)
    z1: real(nat(0)) == 0 = L.real_zero_def
    z: real(nat(0)) * K == 0 * K == 0 = by(z1, L.real_mul_lzero)
    le: 0 <= n = L.le_0
    m: real(nat(0)) * K <= real(n) * K = nat_mul_mono(pos, le)
    return linarith(z, m)


@theorem(theory="ergodic")
def orbit_sum_le(T: Fn[a, a], f: Fn[a, real], h: Fn[a, real], n: nat, w: a):
    le = given(all(f(v) <= h(v) for v in a))
    show(orbit_sum(T, f, n, w) <= orbit_sum(T, h, n, w))
    match n:
        case 0:
            x: orbit_sum(T, f, 0, w) == 0 = orbit_sum_0
            y: orbit_sum(T, h, 0, w) == 0 = orbit_sum_0
            _: orbit_sum(T, f, 0, w) <= orbit_sum(T, h, 0, w) = linarith(x, y)
        case Suc(k):
            ih = orbit_sum_le(T, f, h, k, w)
            x: orbit_sum(T, f, Suc(k), w) == orbit_sum(T, f, k, w) + f(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            y: orbit_sum(T, h, Suc(k), w) == orbit_sum(T, h, k, w) + h(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            _: orbit_sum(T, f, Suc(k), w) <= orbit_sum(
                T, h, Suc(k), w
            ) = linarith(ih, x, y, le(iterate(T, k, w)))


@theorem(theory="ergodic")
def orbit_sum_high(T: Fn[a, a], f: Fn[a, real], c: real, n: nat, w: a):
    le = given(all(f(v) <= c for v in a))
    show(orbit_sum(T, f, n, w) <= real(n) * c)
    match n:
        case 0:
            x: orbit_sum(T, f, 0, w) == 0 = orbit_sum_0
            z1: real(nat(0)) == 0 = L.real_zero_def
            z: real(nat(0)) * c == 0 * c == 0 = by(z1, L.real_mul_lzero)
            _: orbit_sum(T, f, 0, w) <= real(nat(0)) * c = linarith(x, z)
        case Suc(k):
            ih = orbit_sum_high(T, f, c, k, w)
            x: orbit_sum(T, f, Suc(k), w) == orbit_sum(T, f, k, w) + f(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            r1: real(Suc(k)) == real(k) + 1 = real_Suc
            r: real(Suc(k)) * c == (real(k) + 1) * c == real(k) * c + c = by(r1, ring)
            _: orbit_sum(T, f, Suc(k), w) <= real(Suc(k)) * c = linarith(
                ih, x, r, le(iterate(T, k, w))
            )


@theorem(theory="ergodic")
def neg_rate_bounds(g: Fn[nat, a, real], K: real, w: a):
    pos, high = given(0 <= K, all(all(g(n, w) <= real(n) * K for w in a) for n in nat))
    show(-K <= lower_neg_rate(g, K, w) and lower_neg_rate(g, K, w) <= K)
    for n in nat:
        h0: cut_rate(g, K, n, w) <= K = cut_rate_high(pos, high)
        l: -K <= -cut_rate(g, K, n, w) = linarith(h0)
    for n in nat:
        l0: -K <= cut_rate(g, K, n, w) = cut_rate_ge
        h: -cut_rate(g, K, n, w) <= K = linarith(l0)
    b = lower_lim_bounds(l, h)
    return L.lower_neg_rate_def(b)


@theorem(theory="ergodic")
def neg_rate_rv(M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], K: real):
    prob, rv, pos, high = given(
        prob_space(M, P),
        all(random_var(M, g(n)) for n in nat),
        0 <= K,
        all(all(g(n, w) <= real(n) * K for w in a) for n in nat),
    )
    show(random_var(M, lower_neg_rate(g, K)))
    for n in nat:
        r0: random_var(M, cut_rate(g, K, n)) = cut_rate_rv(prob, rv(n))
        r1: random_var(M, lambda w: -1 * cut_rate(g, K, n, w)) = L.rv_scale(
            L.prob_space_sigma(prob), r0
        )
        for w in a:
            e: -1 * cut_rate(g, K, n, w) == -cut_rate(g, K, n, w) = ring
        r: random_var(M, lambda w: -cut_rate(g, K, n, w)) = L.rv_same(r1, e)
    for n in nat:
        for w in a:
            h0: cut_rate(g, K, n, w) <= K = cut_rate_high(pos, high)
            l: -K <= -cut_rate(g, K, n, w) = linarith(h0)
    for n in nat:
        for w in a:
            l0: -K <= cut_rate(g, K, n, w) = cut_rate_ge
            h: -cut_rate(g, K, n, w) <= K = linarith(l0)
    lim: random_var(M, lambda w: lower_lim(lambda n: -cut_rate(g, K, n, w))) = lower_lim_rv(
        prob, r, l, h
    )
    for w in a:
        e: lower_lim(lambda n: -cut_rate(g, K, n, w)) == lower_neg_rate(
            g, K, w
        ) = L.lower_neg_rate_def
    return L.rv_same(lim, e)


@theorem(theory="ergodic")
def cut_rate_nonpos(g: Fn[nat, a, real], K: real, n: nat, w: a):
    pos, neg = given(0 <= K, all(all(g(n, w) <= 0 for w in a) for n in nat))
    show(cut_rate(g, K, n, w) <= 0)
    for i in nat:
        for v in a:
            z: g(i, v) <= 0 = neg
            z0: g(i, v) <= real(i) * 0 = linarith(z)
    if 1 <= n:
        l: -K <= 0 = linarith(pos)
        zz: g(n, w) <= real(n) * 0 = z0
        _: cut_rate(g, K, n, w) <= 0 = cut_rate_le(l, zz)
    else:
        n0: n == 0 = linarith
        z1: real(n) == real(nat(0)) == 0 = by(n0, L.real_zero_def)
        q: g(n, w) / real(n) == g(n, w) / 0 == g(n, w) * real_inverse(0) == g(n, w) * 0 == 0 = by(
            z1, L.real_divide_def, L.real_inv_0, L.real_mul_rzero
        )
        q2: g(n, w) / real(n) <= 0 = linarith(q)
        low: -K <= 0 = linarith(pos)
        both: g(n, w) / real(n) <= 0 and -K <= 0 = auto
        m: max(g(n, w) / real(n), -K) <= 0 = L.real_max_le(both)
        _: cut_rate(g, K, n, w) <= 0 = L.cut_rate_def(m)


@theorem(theory="ergodic")
def cancel_left(c: real, x: real, y: real):
    pos, le = given(0 < c, c * x <= c * y)
    show(x <= y)
    if y < x:
        d: 0 < x - y = linarith
        m: 0 < c * (x - y) = L.real_lt_mul(pos, d)
        r: c * (x - y) == c * x - c * y = ring
        _: False = linarith(m, r, le)
    no: ~(y < x) = auto
    return linarith(no)


@theorem(theory="ergodic")
def window_rates(T: Fn[a, a], g: Fn[nat, a, real], K: real, k: nat, w: a):
    """The orbit averages of the cut rate over windows of length k bound the rates of g from
    above."""
    pos, coc, neg, k1 = given(
        0 <= K, subadditive_cocycle(T, g), all(all(g(n, w) <= 0 for w in a) for n in nat), 1 <= k
    )
    show(
        lower_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, w)
        <= lower_neg_rate(g, K, w)
    )

    def S(n: nat, w: a):
        return orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v), n, w)

    for n in nat:
        for v in a:
            g0: g(n, v) <= 0 = neg
            nK: 0 <= real(n) * K = nat_mul_nonneg(pos)
            high: g(n, v) <= real(n) * K = linarith(g0, nK)
    for v in a:
        cl: -K <= cut_rate(g, K, k, v) = cut_rate_ge
        f_high: -1 * cut_rate(g, K, k, v) <= K = linarith(cl)
    for v in a:
        cn: cut_rate(g, K, k, v) <= 0 = cut_rate_nonpos(pos, neg)
        f_low: 0 <= -1 * cut_rate(g, K, k, v) = linarith(cn)
    for n in nat:
        for v in a:
            for i in nat:
                if i < n:
                    _: 0 <= -1 * cut_rate(g, K, k, iterate(T, i, v)) = f_low
            sg: real(n) * 0 <= S(n, v) = orbit_sum_ge
            S_low: 0 <= S(n, v) = linarith(sg)
    for n in nat:
        for v in a:
            for i in nat:
                if i < n:
                    _: -K <= cut_rate(g, K, k, iterate(T, i, v)) = cut_rate_ge
            sg: real(n) * -K <= orbit_sum(T, cut_rate(g, K, k), n, v) = orbit_sum_ge
            sn: S(n, v) == -1 * orbit_sum(T, cut_rate(g, K, k), n, v) = orbit_sum_scale
            rr: real(n) * -K == -(real(n) * K) = ring
            S_high: S(n, v) <= real(n) * K = linarith(sg, sn, rr)
    for n in nat:
        ul: -K <= cut_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, n, w) = cut_rate_ge
    for n in nat:
        uh: cut_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, n, w) <= K = (
            cut_rate_high(pos, S_high)
        )
    for n in nat:
        l0: -K <= cut_rate(g, K, n, w) = cut_rate_ge
        vh: -cut_rate(g, K, n, w) <= K = linarith(l0)
    for d in real:
        for N in nat:
            if 0 < d:
                d0: 0 < d
                N1, big = choose(nat_above(d, real(k) * K))
                for n in nat:
                    if N + N1 + k + 1 <= n:
                        m = n - k
                        n_eq: n == m + k = auto
                        m1: 1 <= m = auto
                        mN: N <= m = auto
                        nN: N1 <= n = auto
                        n1: 1 <= n = linarith
                        d1: 0 <= d = linarith
                        b2: real(N1) * d <= real(n) * d = nat_mul_mono(d1, nN)
                        r = cut_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, m, w)
                        rK: r <= K = uh
                        s0: 0 <= S(m, w) = S_low
                        mK: 0 <= real(m) * K = nat_mul_nonneg(pos)
                        s1: -(real(m) * K) <= S(m, w) = linarith(s0, mK)
                        ex: real(m) * r <= S(m, w) = cut_rate_exact(
                            m1, s1, g=orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v))
                        )
                        av: real(k) * g(m + k, w) <= orbit_sum(
                            T, g(k), m, w
                        ) = average_bound(coc, neg)
                        for v in a:
                            kv: g(k, v) <= real(k) * cut_rate(g, K, k, v) = cut_rate_value(k1)
                        a1: orbit_sum(T, g(k), m, w) <= orbit_sum(
                            T, lambda v: real(k) * cut_rate(g, K, k, v), m, w
                        ) = orbit_sum_le(kv)
                        a2: orbit_sum(T, lambda v: real(k) * cut_rate(g, K, k, v), m, w) == real(
                            k
                        ) * orbit_sum(T, cut_rate(g, K, k), m, w) = orbit_sum_scale
                        a3: S(m, w) == -1 * orbit_sum(T, cut_rate(g, K, k), m, w) = orbit_sum_scale
                        a4: real(k) * g(m + k, w) <= real(k) * orbit_sum(
                            T, cut_rate(g, K, k), m, w
                        ) = linarith(av, a1, a2)
                        kp: 0 < real(k) = real_pos_nat(k1)
                        a5: g(m + k, w) <= orbit_sum(
                            T, cut_rate(g, K, k), m, w
                        ) = cancel_left(kp, a4)
                        a6: g(n, w) == g(m + k, w) == g(m + k, w) = by(n_eq, auto)
                        kp0: 0 <= real(k) = linarith(kp)
                        a7: real(k) * r <= real(k) * K = L.real_le_lmul(kp0, rK)
                        nr: real(n) == real(m + k) == real(m) + real(k) = by(
                            n_eq, L.real_of_nat_add
                        )
                        a8: (
                            real(n) * (-r + d)
                            == (real(m) + real(k)) * (-r + d)
                            == -(real(m) * r) - real(k) * r + (real(m) + real(k)) * d
                            == -(real(m) * r) - real(k) * r + real(n) * d
                        ) = by(nr, ring, nr)
                        a9: g(n, w) <= real(n) * (
                            -r + d
                        ) = linarith(a6, a5, a3, ex, a7, a8, b2, big)
                        b1: -K <= -r + d = linarith(rK, d0)
                        b3: cut_rate(g, K, n, w) <= -r + d = cut_rate_le(n1, b1, a9)
                        b4: r <= -cut_rate(g, K, n, w) + d = linarith(b3)
                        both: N <= m and r <= -cut_rate(g, K, n, w) + d = auto
                        _: any(
                            N <= m
                            and cut_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, m, w)
                            <= -cut_rate(g, K, n, w) + d
                            for m in nat
                        ) = by(both, witness=m)
                _: any(
                    all(
                        implies(
                            N2 <= n,
                            any(
                                N <= m
                                and cut_rate(
                                    orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, m, w
                                )
                                <= -cut_rate(g, K, n, w) + d
                                for m in nat
                            ),
                        )
                        for n in nat
                    )
                    for N2 in nat
                ) = by(witness=N + N1 + k + 1)
    le: lower_lim(
        lambda n: cut_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, n, w)
    ) <= lower_lim(lambda n: -cut_rate(g, K, n, w)) = lower_lim_mono
    x1: lower_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, w) == lower_lim(
        lambda n: cut_rate(orbit_sum(T, lambda v: -1 * cut_rate(g, K, k, v)), K, n, w)
    ) = L.lower_rate_def
    x2: lower_neg_rate(g, K, w) == lower_lim(lambda n: -cut_rate(g, K, n, w)) = L.lower_neg_rate_def
    return linarith(le, x1, x2)


@theorem(theory="ergodic")
def lower_neg_rate_ge(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    T: Fn[a, a],
    g: Fn[nat, a, real],
    K: real,
    k: nat,
    p: real,
    q: real,
):
    """The upper limit of the averages is at most the average of ``g k``, in expectation."""
    prob, pres, coc, neg, pos, k1, hp, hq = given(
        prob_space(M, P),
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(all(g(n, w) <= 0 for w in a) for n in nat),
        0 <= K,
        1 <= k,
        has_expect(M, P, cut_rate(g, K, k), p),
        has_expect(M, P, lower_neg_rate(g, K), q),
    )
    show(-1 * p <= q)

    def f(v: a):
        return -1 * cut_rate(g, K, k, v)

    ef: has_expect(M, P, lambda v: f(v), -1 * p) = L.expect_scale(hp)
    for n in nat:
        es: has_expect(M, P, orbit_sum(T, lambda v: f(v), n), real(n) * (-1 * p)) = (
            orbit_sum_expect(prob, pres, ef)
        )
    for n in nat:
        rs: random_var(M, orbit_sum(T, lambda v: f(v), n)) = L.expect_rv(es(n))
    for v in a:
        cl: -K <= cut_rate(g, K, k, v) = cut_rate_ge
        f_high: f(v) <= K = linarith(cl)
    for n in nat:
        for v in a:
            high: orbit_sum(T, lambda v: f(v), n, v) <= real(n) * K = orbit_sum_high(f_high)
    rl: random_var(M, lower_rate(orbit_sum(T, lambda v: f(v)), K)) = lower_rate_rv(
        prob, rs, pos, high
    )
    for w in a:
        b: (
            -K <= lower_rate(orbit_sum(T, lambda v: f(v)), K, w)
            and lower_rate(orbit_sum(T, lambda v: f(v)), K, w) <= K
        ) = lower_rate_bounds(pos, high)
        b1 = L.conjD1(b)
    for w in a:
        b: (
            -K <= lower_rate(orbit_sum(T, lambda v: f(v)), K, w)
            and lower_rate(orbit_sum(T, lambda v: f(v)), K, w) <= K
        ) = lower_rate_bounds(pos, high)
        b2 = L.conjD2(b)
    m, em = choose(L.expect_bounded(prob, rl, b1, b2))
    coc2: subadditive_cocycle(T, orbit_sum(T, lambda v: f(v))) = orbit_sum_cocycle
    for n in nat:
        same: real(n) * (-1 * p) <= real(n) * (-1 * p) = L.real_le_refl
    le1: -1 * p <= m = cocycle_lower(prob, pres, coc2, pos, high, es, same, em)
    for w in a:
        le2: lower_rate(orbit_sum(T, lambda v: f(v)), K, w) <= lower_neg_rate(
            g, K, w
        ) = window_rates(pos, coc, neg, k1)
    le3: m <= q = L.expect_mono(em, hq, le2)
    return linarith(le1, le3)


# --- removing the cut-off ------------------------------------------------------------------------


@theorem(theory="ergodic")
def cut_gap(u: Fn[nat, real], v: Fn[nat, real], J: real, K: real):
    low, high, pos, eq = given(
        all(-J <= u(n) for n in nat),
        all(u(n) <= J for n in nat),
        0 <= K,
        all(v(n) == max(u(n), -K) for n in nat),
    )
    show(lower_lim(u) + lower_lim(lambda n: -u(n)) <= lower_lim(v) + lower_lim(lambda n: -v(n)))
    U = lower_lim(u)
    V = lower_lim(lambda n: -u(n))
    for n in nat:
        nl: -J <= -u(n) = linarith(high(n))
    for n in nat:
        nh: -u(n) <= J = linarith(low(n))
    s0: U + V <= 0 = lower_lim_neg(low, high)
    for n in nat:
        vh: v(n) <= max(J, 0) = linarith(eq(n), high(n), pos)
    for n in nat:
        nvh: -v(n) <= K = linarith(eq(n))
    for d in real:
        if 0 < d:
            b1: U - d < U = linarith
            b2: V - d < V = linarith
            N1, late1 = choose(lower_lim_late(low, high, b1))
            N2, late2 = choose(lower_lim_late(nl, nh, b2))
            for n in nat:
                if N1 <= n:
                    c1: max(U - d, -K) <= v(n) = linarith(late1(n), eq(n))
            for n in nat:
                if N2 <= n:
                    c2: -max(d - V, -K) <= -v(n) = linarith(late2(n), eq(n))
            g1: max(U - d, -K) <= lower_lim(v) = lower_lim_ge(vh, c1)
            g2: -max(d - V, -K) <= lower_lim(lambda n: -v(n)) = lower_lim_ge(nvh, c2)
            _: U + V <= lower_lim(v) + lower_lim(lambda n: -v(n)) + 2 * d = linarith(
                g1, g2, s0, 0 < d
            )
    fine: all(
        implies(0 < d, U + V <= lower_lim(v) + lower_lim(lambda n: -v(n)) + 2 * d) for d in real
    )
    for d in real:
        if 0 < d:
            h: 0 < d / 2 = linarith
            x: U + V <= lower_lim(v) + lower_lim(lambda n: -v(n)) + 2 * (d / 2) = by(fine, h)
            y: U + V <= lower_lim(v) + lower_lim(lambda n: -v(n)) + d = linarith(x)
    return eps_le(y)


@theorem(theory="ergodic")
def rate_gap(g: Fn[nat, a, real], J: real, K: real, w: a):
    """The gap between the upper and the lower rate grows with the cut-off."""
    pos, le, neg = given(0 <= K, K <= J, all(all(g(n, w) <= 0 for w in a) for n in nat))
    show(
        lower_rate(g, J, w) + lower_neg_rate(g, J, w)
        <= lower_rate(g, K, w) + lower_neg_rate(g, K, w)
        and lower_rate(g, K, w) + lower_neg_rate(g, K, w) <= 0
        and lower_rate(g, J, w) <= lower_rate(g, K, w)
    )
    posJ: 0 <= J = linarith(pos, le)
    for n in nat:
        jl: -J <= cut_rate(g, J, n, w) = cut_rate_ge
    for n in nat:
        jn: cut_rate(g, J, n, w) <= 0 = cut_rate_nonpos(posJ, neg)
        jh: cut_rate(g, J, n, w) <= J = linarith(jn, posJ)
    for n in nat:
        kl: -K <= cut_rate(g, K, n, w) = cut_rate_ge
    for n in nat:
        kn: cut_rate(g, K, n, w) <= 0 = cut_rate_nonpos(pos, neg)
        kh: cut_rate(g, K, n, w) <= K = linarith(kn, pos)
    for n in nat:
        d1: cut_rate(g, J, n, w) == max(g(n, w) / real(n), -J) = L.cut_rate_def
        d2: cut_rate(g, K, n, w) == max(g(n, w) / real(n), -K) = L.cut_rate_def
        eq: cut_rate(g, K, n, w) == max(cut_rate(g, J, n, w), -K) = linarith(d1, d2, le)
    gap = cut_gap(jl, jh, pos, eq)
    r1: lower_rate(g, J, w) == lower_lim(lambda n: cut_rate(g, J, n, w)) = L.lower_rate_def
    r2: lower_neg_rate(g, J, w) == lower_lim(lambda n: -cut_rate(g, J, n, w)) = L.lower_neg_rate_def
    r3: lower_rate(g, K, w) == lower_lim(lambda n: cut_rate(g, K, n, w)) = L.lower_rate_def
    r4: lower_neg_rate(g, K, w) == lower_lim(lambda n: -cut_rate(g, K, n, w)) = L.lower_neg_rate_def
    g1: lower_rate(g, J, w) + lower_neg_rate(g, J, w) <= lower_rate(g, K, w) + lower_neg_rate(
        g, K, w
    ) = linarith(gap, r1, r2, r3, r4)
    s0 = lower_lim_neg(kl, kh)
    g2: lower_rate(g, K, w) + lower_neg_rate(g, K, w) <= 0 = linarith(s0, r3, r4)
    for n in nat:
        kj: cut_rate(g, K, n, w) <= J = linarith(kh(n), le)
    for d in real:
        for N in nat:
            if 0 < d:
                for n in nat:
                    if N <= n:
                        b: cut_rate(g, J, n, w) <= cut_rate(g, K, n, w) + d = linarith(eq(n), 0 < d)
                        both: N <= n and cut_rate(g, J, n, w) <= cut_rate(g, K, n, w) + d = auto
                        _: any(
                            N <= m and cut_rate(g, J, m, w) <= cut_rate(g, K, n, w) + d for m in nat
                        ) = by(both, witness=n)
                _: any(
                    all(
                        implies(
                            N1 <= n,
                            any(
                                N <= m and cut_rate(g, J, m, w) <= cut_rate(g, K, n, w) + d
                                for m in nat
                            ),
                        )
                        for n in nat
                    )
                    for N1 in nat
                ) = by(witness=N)
    mono: lower_lim(lambda n: cut_rate(g, J, n, w)) <= lower_lim(
        lambda n: cut_rate(g, K, n, w)
    ) = lower_lim_mono(jl, jh, kj)
    g3: lower_rate(g, J, w) <= lower_rate(g, K, w) = linarith(mono, r1, r3)
    return auto


@theorem(theory="ergodic")
def seq_lim_scale_back(u: Fn[nat, real], l: real):
    h = given(seq_lim(lambda n: -1 * u(n), -1 * l))
    show(seq_lim(u, l))
    for e in real:
        if 0 < e:
            pos: 0 < e
            N, near = choose(L.seq_lim_near(h, pos))
            for n in nat:
                if N <= n:
                    x: abs(-1 * u(n) - -1 * l) < e = near
                    _: abs(u(n) - l) < e = linarith(x)
            _: any(all(implies(N <= n, abs(u(n) - l) < e) for n in nat) for N in nat) = by(
                witness=N
            )
    return L.seq_lim_def


@theorem(theory="ergodic")
def cut_rate_scaled(g: Fn[nat, a, real], K: real, n: nat, w: a):
    show(cut_rate(g, K, n, w) == max(real_inverse(real(n)) * g(n, w), -K))
    q: real_inverse(real(n)) * g(n, w) == g(n, w) * real_inverse(real(n)) == g(n, w) / real(n) = by(
        ring, L.real_divide_def
    )
    d: cut_rate(g, K, n, w) == max(g(n, w) / real(n), -K) = L.cut_rate_def
    return linarith(d, q)


@theorem(theory="ergodic")
def cut_expect_lim(
    M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], k: nat, e: real, p: Fn[nat, real]
):
    """The expectations of the cut averages tend to that of the average."""
    hg, hp = given(
        has_expect(M, P, g(k), e), all(has_expect(M, P, cut_rate(g, real(j), k), p(j)) for j in nat)
    )
    show(seq_lim(p, real_inverse(real(k)) * e))
    y1: has_expect(M, P, lambda w: real_inverse(real(k)) * g(k, w), real_inverse(real(k)) * e) = (
        L.expect_scale(hg)
    )
    y2: has_expect(
        M, P, lambda w: -1 * (real_inverse(real(k)) * g(k, w)), -1 * (real_inverse(real(k)) * e)
    ) = L.expect_scale(y1)
    for j in nat:
        x: has_expect(M, P, lambda w: -1 * cut_rate(g, real(j), k, w), -1 * p(j)) = L.expect_scale(
            hp(j)
        )
    for j in nat:
        for w in a:
            c1: cut_rate(g, real(j), k, w) == max(
                real_inverse(real(k)) * g(k, w), -real(j)
            ) = cut_rate_scaled
            c2: cut_rate(g, real(Suc(j)), k, w) == max(
                real_inverse(real(k)) * g(k, w), -real(Suc(j))
            ) = cut_rate_scaled
            r: real(Suc(j)) == real(j) + 1 = real_Suc
            up: -1 * cut_rate(g, real(j), k, w) <= -1 * cut_rate(
                g, real(Suc(j)), k, w
            ) = linarith(c1, c2, r)
    for w in a:
        for d in real:
            if 0 < d:
                N, big = choose(L.real_arch_simple(x=-(real_inverse(real(k)) * g(k, w))))
                for j in nat:
                    if N <= j:
                        le = L.real_of_nat_le(N <= j)
                        c1: cut_rate(g, real(j), k, w) == max(
                            real_inverse(real(k)) * g(k, w), -real(j)
                        ) = cut_rate_scaled
                        _: (
                            abs(
                                -1 * cut_rate(g, real(j), k, w)
                                - -1 * (real_inverse(real(k)) * g(k, w))
                            )
                            < d
                        ) = linarith(c1, le, big, 0 < d)
                _: any(
                    all(
                        implies(
                            N <= j,
                            abs(
                                -1 * cut_rate(g, real(j), k, w)
                                - -1 * (real_inverse(real(k)) * g(k, w))
                            )
                            < d,
                        )
                        for j in nat
                    )
                    for N in nat
                ) = by(witness=N)
        lim: seq_lim(
            lambda j: -1 * cut_rate(g, real(j), k, w), -1 * (real_inverse(real(k)) * g(k, w))
        ) = L.seq_lim_def
    m: seq_lim(lambda j: -1 * p(j), -1 * (real_inverse(real(k)) * e)) = expect_increasing_lim(
        x, up, lim, y2
    )
    return seq_lim_scale_back(m)


@theorem(theory="ergodic")
def rate_expects(M: Set[Set[a]], P: Fn[Set[a], real], g: Fn[nat, a, real], K: real):
    """The lower and the upper rate have expectations."""
    prob, rv, neg, pos = given(
        prob_space(M, P),
        all(random_var(M, g(n)) for n in nat),
        all(all(g(n, w) <= 0 for w in a) for n in nat),
        0 <= K,
    )
    show(
        any(has_expect(M, P, lower_rate(g, K), l) for l in real)
        and any(has_expect(M, P, lower_neg_rate(g, K), q) for q in real)
        and all(any(has_expect(M, P, cut_rate(g, K, k), p) for p in real) for k in nat)
    )
    for n in nat:
        for v in a:
            g0: g(n, v) <= 0 = neg
            nK: 0 <= real(n) * K = nat_mul_nonneg(pos)
            high: g(n, v) <= real(n) * K = linarith(g0, nK)
    r1 = lower_rate_rv(prob, rv, pos, high)
    r2 = neg_rate_rv(prob, rv, pos, high)
    for w in a:
        b = lower_rate_bounds(pos, high, w=w)
        b1 = L.conjD1(b)
    for w in a:
        b = lower_rate_bounds(pos, high, w=w)
        b2 = L.conjD2(b)
    for w in a:
        b = neg_rate_bounds(pos, high, w=w)
        b3 = L.conjD1(b)
    for w in a:
        b = neg_rate_bounds(pos, high, w=w)
        b4 = L.conjD2(b)
    x1 = L.expect_bounded(prob, r1, b1, b2)
    x2 = L.expect_bounded(prob, r2, b3, b4)
    for k in nat:
        r3: random_var(M, cut_rate(g, K, k)) = cut_rate_rv(prob, rv(k))
        for w in a:
            b5: -K <= cut_rate(g, K, k, w) = cut_rate_ge
        for w in a:
            b6: cut_rate(g, K, k, w) <= K = cut_rate_high(pos, high)
        x3 = L.expect_bounded(prob, r3, b5, b6)
    return L.conjI(x1, L.conjI(x2, x3))


@theorem(theory="ergodic")
def neg_rate_far(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    T: Fn[a, a],
    g: Fn[nat, a, real],
    e: Fn[nat, real],
    c: real,
    t: real,
):
    """For large cut-offs the expectation of the upper rate is close to the limit of the
    averages."""
    prob, pres, coc, neg, ex, near, t0 = given(
        prob_space(M, P),
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(all(g(n, w) <= 0 for w in a) for n in nat),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(implies(0 < t, any(1 <= k and e(k) <= real(k) * (c + t) for k in nat)) for t in real),
        0 < t,
    )
    show(
        any(
            all(
                all(
                    implies(
                        J <= j,
                        implies(has_expect(M, P, lower_neg_rate(g, real(j)), q), -(c + t) <= q),
                    )
                    for q in real
                )
                for j in nat
            )
            for J in nat
        )
    )
    h0: 0 < t / 2 = linarith(t0)
    k, kk = choose(near(h0))
    k1 = L.conjD1(kk)
    ek = L.conjD2(kk)
    kp: 0 < real(k) = real_pos_nat(k1)
    if real(k) == 0:
        _: False = linarith(kp, real(k) == 0)
    nz: ~(real(k) == 0) = auto
    ip: 0 < real_inverse(real(k)) = L.real_lt_inv(kp)
    ip0: 0 <= real_inverse(real(k)) = linarith(ip)
    i1: real_inverse(real(k)) * e(k) <= real_inverse(real(k)) * (
        real(k) * (c + t / 2)
    ) = L.real_le_lmul(ip0, ek)
    i3: real_inverse(real(k)) * real(k) == 1 = L.real_mul_linv(nz)
    i2: (
        real_inverse(real(k)) * (real(k) * (c + t / 2))
        == (real_inverse(real(k)) * real(k)) * (c + t / 2)
        == 1 * (c + t / 2)
        == c + t / 2
    ) = by(ring, i3, L.real_mul_lid)
    for n in nat:
        rv: random_var(M, g(n)) = L.expect_rv(ex(n))
    for j in nat:
        j0: 0 <= real(j) = L.real_pos
        all3 = rate_expects(prob, rv, neg, j0)
        x3 = L.conjD2(L.conjD2(all3))
        some_p: any(has_expect(M, P, cut_rate(g, real(j), k), p) for p in real) = x3
    fun: any(
        all(has_expect(M, P, cut_rate(g, real(j), k), p(j)) for j in nat) for p in sequences
    ) = L.skolem_thm(some_p)
    p, hp = choose(fun)
    lim = cut_expect_lim(ex(k), hp)
    J, close = choose(L.seq_lim_near(lim, h0))
    for j in nat:
        for q in real:
            if J <= j:
                if has_expect(M, P, lower_neg_rate(g, real(j)), q):
                    hq: has_expect(M, P, lower_neg_rate(g, real(j)), q)
                    j0: 0 <= real(j) = L.real_pos
                    cl: abs(p(j) - real_inverse(real(k)) * e(k)) < t / 2 = close
                    b: -1 * p(j) <= q = lower_neg_rate_ge(prob, pres, coc, neg, j0, k1, hp(j), hq)
                    _: -(c + t) <= q = linarith(b, cl, i1, i2)
    return by(witness=J)


@theorem(theory="ergodic")
def rates_meet(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    T: Fn[a, a],
    g: Fn[nat, a, real],
    e: Fn[nat, real],
    c: real,
    K: real,
):
    """At every cut-off the upper and the lower rate are equal almost surely."""
    prob, pres, coc, neg, ex, rate, near, pos = given(
        prob_space(M, P),
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(all(g(n, w) <= 0 for w in a) for n in nat),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
        all(implies(0 < t, any(1 <= k and e(k) <= real(k) * (c + t) for k in nat)) for t in real),
        0 <= K,
    )
    show(almost_surely(M, P, lambda w: -1 * (lower_rate(g, K, w) + lower_neg_rate(g, K, w)) == 0))
    for n in nat:
        rv: random_var(M, g(n)) = L.expect_rv(ex(n))
    all3 = rate_expects(prob, rv, neg, pos)
    l, hl = choose(L.conjD1(all3))
    q, hq = choose(L.conjD1(L.conjD2(all3)))
    s: has_expect(M, P, lambda w: lower_rate(g, K, w) + lower_neg_rate(g, K, w), l + q) = (
        L.expect_add(hl, hq)
    )
    s2: has_expect(
        M, P, lambda w: -1 * (lower_rate(g, K, w) + lower_neg_rate(g, K, w)), -1 * (l + q)
    ) = L.expect_scale(s)
    for w in a:
        r0: K <= K = L.real_le_refl
        gap0 = rate_gap(pos, r0, neg, w=w)
        gap1: lower_rate(g, K, w) + lower_neg_rate(g, K, w) <= 0 = by(auto, gap0)
        nonneg: 0 <= -1 * (lower_rate(g, K, w) + lower_neg_rate(g, K, w)) = linarith(gap1)
    zero: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(prob)
    up: 0 <= -1 * (l + q) = L.expect_mono(zero, s2, nonneg)
    for t in real:
        if 0 < t:
            t0: 0 < t
            J, far = choose(neg_rate_far(prob, pres, coc, neg, ex, near, t0))
            N, big = choose(L.real_arch_simple(x=K))
            j = J + N
            jJ: J <= j = auto
            jN: N <= j = auto
            jr = L.real_of_nat_le(jN)
            jK: K <= real(j) = linarith(big, jr)
            j0: 0 <= real(j) = linarith(jK, pos)
            jall = rate_expects(prob, rv, neg, j0)
            l2, hl2 = choose(L.conjD1(jall))
            q2, hq2 = choose(L.conjD1(L.conjD2(jall)))
            a1: -(c + t) <= q2 = by(far, jJ, hq2)
            for n in nat:
                for v in a:
                    g0: g(n, v) <= 0 = neg
                    nK: 0 <= real(n) * real(j) = nat_mul_nonneg(j0)
                    high: g(n, v) <= real(n) * real(j) = linarith(g0, nK)
            a2: c <= l2 = cocycle_lower(prob, pres, coc, j0, high, ex, rate, hl2)
            sj: has_expect(
                M, P, lambda w: lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w), l2 + q2
            ) = L.expect_add(hl2, hq2)
            for w in a:
                gapj = rate_gap(pos, jK, neg, w=w)
                gj: lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w) <= lower_rate(
                    g, K, w
                ) + lower_neg_rate(g, K, w) = by(auto, gapj)
            a3: l2 + q2 <= l + q = L.expect_mono(sj, s, gj)
            _: -1 * (l + q) <= 0 + t = linarith(a1, a2, a3)
    down: -1 * (l + q) <= 0 = eps_le
    z: -1 * (l + q) == 0 = linarith(up, down)
    s3: has_expect(M, P, lambda w: -1 * (lower_rate(g, K, w) + lower_neg_rate(g, K, w)), 0) = by(
        z, s2
    )
    return as_zero(s3, nonneg)


@theorem(theory="ergodic")
def limit_point(g: Fn[nat, a, real], w: a, y: real):
    """Where the rates agree at every cut-off, the averages converge."""
    neg, meet, lim = given(
        all(all(g(n, w) <= 0 for w in a) for n in nat),
        all(-1 * (lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w)) == 0 for j in nat),
        seq_lim(lambda j: -1 * lower_rate(g, real(j), w), y),
    )
    show(seq_lim(lambda n: g(n, w) / real(n), -1 * y))
    for d in real:
        if 0 < d:
            h: 0 < d / 2 = linarith
            N1, near = choose(L.seq_lim_near(lim, h))
            N2, big = choose(L.real_arch_simple(x=y + 2 * d))
            j = N1 + N2
            j1: N1 <= j = auto
            j2: N2 <= j = auto
            jr = L.real_of_nat_le(j2)
            j0: 0 <= real(j) = L.real_pos
            cl: abs(-1 * lower_rate(g, real(j), w) - y) < d / 2 = near
            for n in nat:
                kl: -real(j) <= cut_rate(g, real(j), n, w) = cut_rate_ge
            for n in nat:
                kn: cut_rate(g, real(j), n, w) <= 0 = cut_rate_nonpos(j0, neg)
                kh: cut_rate(g, real(j), n, w) <= real(j) = linarith(kn, j0)
            r3: lower_rate(g, real(j), w) == lower_lim(
                lambda n: cut_rate(g, real(j), n, w)
            ) = L.lower_rate_def
            r4: lower_neg_rate(g, real(j), w) == lower_lim(
                lambda n: -cut_rate(g, real(j), n, w)
            ) = L.lower_neg_rate_def
            z: 0 <= lower_lim(lambda n: cut_rate(g, real(j), n, w)) + lower_lim(
                lambda n: -cut_rate(g, real(j), n, w)
            ) = linarith(meet(j), r3, r4)
            conv = lower_lim_seq_lim(kl, kh, z)
            N, close = choose(L.seq_lim_near(conv, h))
            for n in nat:
                if N <= n:
                    c1: (
                        abs(
                            cut_rate(g, real(j), n, w)
                            - lower_lim(lambda n: cut_rate(g, real(j), n, w))
                        )
                        < d / 2
                    ) = close
                    d1: cut_rate(g, real(j), n, w) == max(
                        g(n, w) / real(n), -real(j)
                    ) = L.cut_rate_def
                    x1: -real(j) < cut_rate(g, real(j), n, w) = linarith(c1, r3, cl, big, jr, 0 < d)
                    x2: g(n, w) / real(n) == cut_rate(g, real(j), n, w) = linarith(x1, d1)
                    _: abs(g(n, w) / real(n) - -1 * y) < d = linarith(x2, c1, cl, r3)
            _: any(
                all(implies(N <= n, abs(g(n, w) / real(n) - -1 * y) < d) for n in nat) for N in nat
            ) = by(witness=N)
    return L.seq_lim_def


@theorem(theory="ergodic")
def kingman_nonpos(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real], c: real
):
    """Kingman's theorem for a cocycle that is nowhere positive."""
    prob, pres, coc, neg, ex, rate, near = given(
        prob_space(M, P),
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(all(g(n, w) <= 0 for w in a) for n in nat),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
        all(implies(0 < t, any(1 <= k and e(k) <= real(k) * (c + t) for k in nat)) for t in real),
    )
    show(
        any(
            has_expect(M, P, G, c)
            and almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w)))
            for G in variables
        )
    )
    for n in nat:
        rv: random_var(M, g(n)) = L.expect_rv(ex(n))
    for j in nat:
        j0: 0 <= real(j) = L.real_pos
        all3 = rate_expects(prob, rv, neg, j0)
        some_l = L.conjD1(all3)
    fun: any(
        all(has_expect(M, P, lower_rate(g, real(j)), l(j)) for j in nat) for l in sequences
    ) = L.skolem_thm(some_l)
    l, hl = choose(fun)
    for j in nat:
        x: has_expect(M, P, lambda w: -1 * lower_rate(g, real(j), w), -1 * l(j)) = L.expect_scale(
            hl(j)
        )
    for j in nat:
        for w in a:
            j0: 0 <= real(j) = L.real_pos
            r: real(Suc(j)) == real(j) + 1 = real_Suc
            le: real(j) <= real(Suc(j)) = linarith(r)
            gap0 = rate_gap(j0, le, neg, w=w)
            m1: lower_rate(g, real(Suc(j)), w) <= lower_rate(g, real(j), w) = by(auto, gap0)
            up: -1 * lower_rate(g, real(j), w) <= -1 * lower_rate(g, real(Suc(j)), w) = linarith(m1)
    for t in real:
        if 0 < t:
            t0: 0 < t
            h0: 0 < t / 2 = linarith
            J, far = choose(neg_rate_far(prob, pres, coc, neg, ex, near, h0))
            for j in nat:
                if J <= j:
                    j0: 0 <= real(j) = L.real_pos
                    all3 = rate_expects(prob, rv, neg, j0)
                    q, hq = choose(L.conjD1(L.conjD2(all3)))
                    a1: -(c + t / 2) <= q = by(far, J <= j, hq)
                    for n in nat:
                        for v in a:
                            g0: g(n, v) <= 0 = neg
                            nK: 0 <= real(n) * real(j) = nat_mul_nonneg(j0)
                            high: g(n, v) <= real(n) * real(j) = linarith(g0, nK)
                    a2: c <= l(j) = cocycle_lower(prob, pres, coc, j0, high, ex, rate, hl(j))
                    s: has_expect(
                        M,
                        P,
                        lambda w: lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w),
                        l(j) + q,
                    ) = L.expect_add(hl(j), hq)
                    for w in a:
                        r0: real(j) <= real(j) = L.real_le_refl
                        gap0 = rate_gap(j0, r0, neg, w=w)
                        gap1: lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w) <= 0 = by(
                            auto, gap0
                        )
                    zero: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(prob)
                    a3: l(j) + q <= 0 = L.expect_mono(s, zero, gap1)
                    _: abs(-1 * l(j) - -1 * c) < t = linarith(a1, a2, a3, t0)
            _: any(all(implies(N <= j, abs(-1 * l(j) - -1 * c) < t) for j in nat) for N in nat) = (
                by(witness=J)
            )
    lim: seq_lim(lambda j: -1 * l(j), -1 * c) = L.seq_lim_def
    Y, hY = choose(beppo_levi_as(x, up, lim))
    eY = L.conjD1(hY)
    asY = L.conjD2(hY)
    for j in nat:
        j0: 0 <= real(j) = L.real_pos
        mt: almost_surely(
            M, P, lambda w: -1 * (lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w)) == 0
        ) = rates_meet(prob, pres, coc, neg, ex, rate, near, j0)
    mts: almost_surely(
        M,
        P,
        lambda w: all(
            -1 * (lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w)) == 0 for j in nat
        ),
    ) = as_all(prob, mt)
    joint = as_and(prob, mts, asY)
    eG0: has_expect(M, P, lambda w: -1 * Y(w), -1 * (-1 * c)) = L.expect_scale(eY)
    cc: -1 * (-1 * c) == c = ring
    eG: has_expect(M, P, lambda w: -1 * Y(w), c) = by(cc, eG0)
    for n in nat:
        rq0: random_var(M, lambda w: real_inverse(real(n)) * g(n, w)) = L.rv_scale(
            L.prob_space_sigma(prob), rv(n)
        )
        for w in a:
            qq: (
                real_inverse(real(n)) * g(n, w)
                == g(n, w) * real_inverse(real(n))
                == g(n, w) / real(n)
            ) = by(ring, L.real_divide_def)
        rq: random_var(M, lambda w: g(n, w) / real(n)) = L.rv_same(rq0, qq)
    rG = L.expect_rv(eG)
    evt: {
        w for w in a if seq_lim(lambda n: g(n, w) / real(n), -1 * Y(w))
    } in M = lim_event(prob, rq, rG)
    for w in a:
        if all(
            -1 * (lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w)) == 0 for j in nat
        ) and seq_lim(lambda j: -1 * lower_rate(g, real(j), w), Y(w)):
            m1: all(
                -1 * (lower_rate(g, real(j), w) + lower_neg_rate(g, real(j), w)) == 0 for j in nat
            ) = auto
            m2: seq_lim(lambda j: -1 * lower_rate(g, real(j), w), Y(w)) = auto
            pt: seq_lim(lambda n: g(n, w) / real(n), -1 * Y(w)) = limit_point(neg, m1, m2)
    fin: almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), -1 * Y(w))) = as_mono(
        prob, joint, evt, pt
    )
    res = L.conjI(eG, fin)
    return by(res, witness=lambda w: -1 * Y(w))


# --- Fekete's lemma for the expectations ---------------------------------------------------------


@theorem(theory="ergodic")
def seq_lim_ofI(u: Fn[nat, real], v: Fn[nat, real], l: real, m: real, N0: nat):
    """Terms that are eventually equal have the same limit."""
    h, eq, lm = given(seq_lim(u, l), all(implies(N0 <= n, u(n) == v(n)) for n in nat), l == m)
    show(seq_lim(v, m))
    for e in real:
        if 0 < e:
            pos: 0 < e
            N, near = choose(L.seq_lim_near(h, pos))
            for n in nat:
                if N + N0 <= n:
                    n1: N <= n = auto
                    n2: N0 <= n = auto
                    x: abs(u(n) - l) < e = near
                    y: u(n) == v(n) = eq
                    _: abs(v(n) - m) < e = linarith(x, y, lm)
            _: any(all(implies(N <= n, abs(v(n) - m) < e) for n in nat) for N in nat) = by(
                witness=N + N0
            )
    return L.seq_lim_def


@theorem(theory="ergodic")
def subadditive_multiple(u: Fn[nat, real], n: nat, k: nat):
    """A subadditive sequence at a multiple of ``n``."""
    sub = given(subadditive(u))
    show(u(Suc(k) * n) <= real(Suc(k)) * u(n))
    match k:
        case 0:
            one: Suc(0) * n == n = auto
            r1: real(Suc(0)) == real(nat(0)) + 1 = real_Suc
            z1: real(nat(0)) == 0 = L.real_zero_def
            r2: real(Suc(0)) == 1 = linarith(r1, z1)
            e1: u(Suc(0) * n) == u(n) == u(n) = by(one, auto)
            e2: real(Suc(0)) * u(n) == 1 * u(n) == u(n) = by(r2, L.real_mul_lid)
            _: u(Suc(0) * n) <= real(Suc(0)) * u(n) = linarith(e1, e2)
        case Suc(j):
            ih = subadditive_multiple(u, n, j)
            every: all(all(u(m + n) <= u(m) + u(n) for n in nat) for m in nat) = L.subadditive_def(
                sub
            )
            st: u(Suc(j) * n + n) <= u(Suc(j) * n) + u(n) = every
            sp: Suc(Suc(j)) * n == Suc(j) * n + n = auto
            e1: u(Suc(Suc(j)) * n) == u(Suc(j) * n + n) == u(Suc(j) * n + n) = by(sp, auto)
            r1: real(Suc(Suc(j))) == real(Suc(j)) + 1 = real_Suc
            e2: (
                real(Suc(Suc(j))) * u(n) == (real(Suc(j)) + 1) * u(n) == real(Suc(j)) * u(n) + u(n)
            ) = by(r1, ring)
            _: u(Suc(Suc(j)) * n) <= real(Suc(Suc(j))) * u(n) = linarith(ih, st, e1, e2)


@theorem(theory="ergodic")
def multiple_ge(n: nat, k: nat):
    h = given(1 <= n)
    show(k <= Suc(k) * n)
    match k:
        case 0:
            return L.le_0
        case Suc(j):
            ih = multiple_ge(n, j)
            sp: Suc(Suc(j)) * n == Suc(j) * n + n = auto
            _: Suc(j) <= Suc(Suc(j)) * n = linarith(ih, sp, h)


@theorem(theory="ergodic")
def fekete_below(u: Fn[nat, real], l: real, n: nat):
    """The limit of u n / n is a lower bound of every u n / n."""
    sub, lim = given(subadditive(u), seq_lim(lambda n: u(n) / real(n), l))
    show(real(n) * l <= u(n))
    if n == 0:
        every: all(all(u(m + n) <= u(m) + u(n) for n in nat) for m in nat) = L.subadditive_def(sub)
        z: u(0 + 0) <= u(0) + u(0) = every
        z0: 0 + 0 == nat(0) = auto
        z2: u(0 + 0) == u(0) == u(0) = by(z0, auto)
        z3: 0 <= u(0) = linarith(z, z2)
        n0: n == 0
        z4: real(n) == real(nat(0)) == 0 = by(n0, L.real_zero_def)
        z5: real(n) * l == 0 * l == 0 = by(z4, L.real_mul_lzero)
        z6: u(n) == u(0) == u(0) = by(n0, auto)
        _: real(n) * l <= u(n) = linarith(z3, z5, z6)
    else:
        n1: 1 <= n = auto
        np: 0 < real(n) = real_pos_nat(n1)
        for d in real:
            if 0 < d:
                pos: 0 < d
                dn: 0 < d / real(n) = L.real_lt_div(pos, np)
                N, near = choose(L.seq_lim_near(lim, dn))
                m = Suc(N) * n
                mN: N <= m = multiple_ge(n1)
                x: abs(u(m) / real(m) - l) < d / real(n) = near
                mult: u(m) <= real(Suc(N)) * u(n) = subadditive_multiple(sub)
                one: 1 <= Suc(N) = auto
                sp: 0 < real(Suc(N)) = real_pos_nat(one)
                mr: real(m) == real(Suc(N)) * real(n) = L.real_of_nat_mul
                mp: 0 < real(Suc(N)) * real(n) = L.real_lt_mul(sp, np)
                mp2: 0 < real(m) = linarith(mr, mp)
                y1: l - d / real(n) <= u(m) / real(m) = linarith(x)
                y2: (l - d / real(n)) * real(m) <= u(m) = L.real_le_rdiv_eq(mp2, y1)
                if real(n) == 0:
                    _: False = linarith(np, real(n) == 0)
                nz: ~(real(n) == 0) = auto
                dd: d / real(n) * real(n) == d = L.real_div_rmul(nz)
                y3: (
                    (l - d / real(n)) * real(m)
                    == (l - d / real(n)) * (real(Suc(N)) * real(n))
                    == real(Suc(N)) * (real(n) * l - d / real(n) * real(n))
                    == real(Suc(N)) * (real(n) * l - d)
                ) = by(mr, ring, dd)
                y4: real(Suc(N)) * (real(n) * l - d) <= real(Suc(N)) * u(n) = linarith(y2, y3, mult)
                y5: real(n) * l - d <= u(n) = cancel_left(sp, y4)
                _: real(n) * l <= u(n) + d = linarith(y5)
        _: real(n) * l <= u(n) = eps_le


@theorem(theory="ergodic")
def fekete_near(u: Fn[nat, real], l: real, t: real):
    """Averages close to the limit occur."""
    lim, t0 = given(seq_lim(lambda n: u(n) / real(n), l), 0 < t)
    show(any(1 <= k and u(k) <= real(k) * (l + t) for k in nat))
    N, near = choose(L.seq_lim_near(lim, t0))
    k = Suc(N)
    k1: 1 <= k = auto
    kN: N <= k = auto
    x: abs(u(k) / real(k) - l) < t = near
    kp: 0 < real(k) = real_pos_nat(k1)
    y: u(k) / real(k) <= l + t = linarith(x)
    z: u(k) <= (l + t) * real(k) = L.real_le_ldiv_eq(kp, y)
    z2: u(k) <= real(k) * (l + t) = linarith(z)
    both: 1 <= k and u(k) <= real(k) * (l + t) = auto
    return by(both, witness=k)


@theorem(theory="ergodic")
def cocycle_expect_subadditive(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real]
):
    pres, coc, ex = given(
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
    )
    show(subadditive(e))
    for m in nat:
        for n in nat:
            x: has_expect(M, P, lambda w: g(n, iterate(T, m, w)), e(n)) = iterate_expect(
                pres, ex(n)
            )
            s: has_expect(M, P, lambda w: g(m, w) + g(n, iterate(T, m, w)), e(m) + e(n)) = (
                L.expect_add(ex(m), x)
            )
            for w in a:
                le: g(m + n, w) <= g(m, w) + g(n, iterate(T, m, w)) = cocycle_split(coc)
            _: e(m + n) <= e(m) + e(n) = L.expect_mono(ex(m + n), s, le)
    return L.subadditive_def


@theorem(theory="ergodic")
def cocycle_expect_lim(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real], c: real
):
    """The averages of the expectations converge (Fekete's lemma)."""
    pres, coc, ex, low = given(
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
    )
    show(any(seq_lim(lambda n: e(n) / real(n), l) for l in real))
    sub = cocycle_expect_subadditive(pres, coc, ex)
    for n in nat:
        if n == 0:
            n0: n == 0
            z: real(n) == real(nat(0)) == 0 = by(n0, L.real_zero_def)
            q: e(n) / real(n) == e(n) / 0 == e(n) * real_inverse(0) == e(n) * 0 == 0 = by(
                z, L.real_divide_def, L.real_inv_0, L.real_mul_rzero
            )
            _: min(c, 0) <= e(n) / real(n) = linarith(q)
        else:
            n1: 1 <= n = auto
            np: 0 < real(n) = real_pos_nat(n1)
            y: c * real(n) <= e(n) = linarith(low(n))
            y2: c <= e(n) / real(n) = L.real_le_rdiv_eq(np, y)
            _: min(c, 0) <= e(n) / real(n) = linarith(y2)
    bd: any(all(b <= e(n) / real(n) for n in nat) for b in real) = by(witness=min(c, 0))
    return L.fekete(sub, bd)


# --- Birkhoff's theorem and general cocycles -----------------------------------------------------


@theorem(theory="ergodic")
def orbit_sum_plus(T: Fn[a, a], f: Fn[a, real], h: Fn[a, real], n: nat, w: a):
    show(orbit_sum(T, lambda v: f(v) + h(v), n, w) == orbit_sum(T, f, n, w) + orbit_sum(T, h, n, w))
    match n:
        case 0:
            x: orbit_sum(T, lambda v: f(v) + h(v), 0, w) == 0 = orbit_sum_0
            y: orbit_sum(T, f, 0, w) == 0 = orbit_sum_0
            z: orbit_sum(T, h, 0, w) == 0 = orbit_sum_0
            _: orbit_sum(T, lambda v: f(v) + h(v), 0, w) == orbit_sum(T, f, 0, w) + orbit_sum(
                T, h, 0, w
            ) = linarith(x, y, z)
        case Suc(k):
            ih = orbit_sum_plus(T, f, h, k, w)
            x: orbit_sum(T, lambda v: f(v) + h(v), Suc(k), w) == orbit_sum(
                T, lambda v: f(v) + h(v), k, w
            ) + (f(iterate(T, k, w)) + h(iterate(T, k, w))) = orbit_sum_Suc
            y: orbit_sum(T, f, Suc(k), w) == orbit_sum(T, f, k, w) + f(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            z: orbit_sum(T, h, Suc(k), w) == orbit_sum(T, h, k, w) + h(
                iterate(T, k, w)
            ) = orbit_sum_Suc
            _: orbit_sum(T, lambda v: f(v) + h(v), Suc(k), w) == orbit_sum(
                T, f, Suc(k), w
            ) + orbit_sum(T, h, Suc(k), w) = linarith(ih, x, y, z)


@theorem(theory="ergodic")
def rate_rv(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], n: nat):
    prob, rv = given(prob_space(M, P), random_var(M, X))
    show(random_var(M, lambda w: X(w) / real(n)))
    rq0: random_var(M, lambda w: real_inverse(real(n)) * X(w)) = L.rv_scale(
        L.prob_space_sigma(prob), rv
    )
    for w in a:
        qq: real_inverse(real(n)) * X(w) == X(w) * real_inverse(real(n)) == X(w) / real(n) = by(
            ring, L.real_divide_def
        )
    return L.rv_same(rq0, qq)


@theorem(theory="ergodic")
def limit_event(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    g: Fn[nat, a, real],
    e: Fn[nat, real],
    G: Fn[a, real],
    c: real,
):
    """That the averages tend to a given random variable is an event."""
    ex, eG = given(all(has_expect(M, P, g(n), e(n)) for n in nat), has_expect(M, P, G, c))
    show({w for w in a if seq_lim(lambda n: g(n, w) / real(n), G(w))} in M)
    prob = L.expect_space(eG)
    rG = L.expect_rv(eG)
    for n in nat:
        rv: random_var(M, g(n)) = L.expect_rv(ex(n))
        rq: random_var(M, lambda w: g(n, w) / real(n)) = rate_rv(prob, rv)
    return lim_event(prob, rq, rG)


@theorem(theory="ergodic")
def birkhoff_nonpos(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], f: Fn[a, real], p: real):
    """Birkhoff's theorem for a function that is nowhere positive."""
    pres, neg, ex = given(
        measure_preserving(M, P, T), all(f(w) <= 0 for w in a), has_expect(M, P, f, p)
    )
    show(
        any(
            has_expect(M, P, G, p)
            and almost_surely(
                M, P, lambda w: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), G(w))
            )
            for G in variables
        )
    )
    prob = L.expect_space(ex)
    coc: subadditive_cocycle(T, orbit_sum(T, f)) = orbit_sum_cocycle
    for n in nat:
        es: has_expect(M, P, orbit_sum(T, f, n), real(n) * p) = orbit_sum_expect(prob, pres, ex)
    for n in nat:
        for w in a:
            o: orbit_sum(T, f, n, w) <= real(n) * 0 = orbit_sum_high(neg)
            ng: orbit_sum(T, f, n, w) <= 0 = linarith(o)
    for n in nat:
        low: real(n) * p <= real(n) * p = L.real_le_refl
    for t in real:
        if 0 < t:
            t0: 0 < t
            u1: real(nat(1)) == 1 = L.real_one_def
            u2: real(nat(1)) * p == 1 * p == p = by(u1, L.real_mul_lid)
            u3: real(nat(1)) * (p + t) == 1 * (p + t) == p + t = by(u1, L.real_mul_lid)
            le: real(nat(1)) * p <= real(nat(1)) * (p + t) = linarith(u2, u3, t0)
            l1: 1 <= nat(1) = L.less_eq_refl
            both: 1 <= nat(1) and real(nat(1)) * p <= real(nat(1)) * (p + t) = auto
            near: any(1 <= k and real(k) * p <= real(k) * (p + t) for k in nat) = by(
                both, witness=1
            )
    return kingman_nonpos(prob, pres, coc, ng, es, low, near)


@theorem(theory="ergodic")
def orbit_sum_ext(T: Fn[a, a], f: Fn[a, real], h: Fn[a, real], n: nat, w: a):
    eq = given(all(f(v) == h(v) for v in a))
    show(orbit_sum(T, f, n, w) == orbit_sum(T, h, n, w))
    for v in a:
        _: f(v) == h(v) = eq
    same: f == h
    _: orbit_sum(T, f, n, w) == orbit_sum(T, h, n, w) == orbit_sum(T, h, n, w) = by(same, auto)


@theorem(theory="ergodic")
def birkhoff_limit(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], f: Fn[a, real], p: real):
    """Birkhoff's theorem without the invariance of the limit."""
    pres, ex = given(measure_preserving(M, P, T), has_expect(M, P, f, p))
    show(
        any(
            has_expect(M, P, G, p)
            and almost_surely(
                M, P, lambda w: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), G(w))
            )
            for G in variables
        )
    )
    prob = L.expect_space(ex)
    p1, ex1 = choose(expect_split(ex))
    q1, split = choose(ex1)
    r1: random_var(M, lambda w: max(f(w), 0)) = by(auto, split)
    r2: random_var(M, lambda w: max(-1 * f(w), 0)) = by(auto, split)
    up: expect_pos(M, P, lambda w: max(f(w), 0), p1) = by(auto, split)
    down: expect_pos(M, P, lambda w: max(-1 * f(w), 0), q1) = by(auto, split)
    diff: p == p1 - q1 = by(auto, split)
    for w in a:
        s1: 0 <= max(f(w), 0) = linarith
    for w in a:
        s2: 0 <= max(-1 * f(w), 0) = linarith
    e1 = L.expect_of_pos(prob, r1, s1, up)
    e2 = L.expect_of_pos(prob, r2, s2, down)
    f1 = lambda w: -1 * max(f(w), 0)
    f2 = lambda w: -1 * max(-1 * f(w), 0)
    x1: has_expect(M, P, lambda w: f1(w), -1 * p1) = L.expect_scale(e1)
    x2: has_expect(M, P, lambda w: f2(w), -1 * q1) = L.expect_scale(e2)
    for w in a:
        n1: f1(w) <= 0 = linarith(s1(w))
    for w in a:
        n2: f2(w) <= 0 = linarith(s2(w))
    G1, h1 = choose(birkhoff_nonpos(pres, n1, x1))
    G2, h2 = choose(birkhoff_nonpos(pres, n2, x2))
    a1 = L.conjD2(h1)
    a2 = L.conjD2(h2)
    m1: has_expect(M, P, lambda w: -1 * G1(w), -1 * (-1 * p1)) = L.expect_scale(L.conjD1(h1))
    m2: has_expect(M, P, lambda w: -1 * G1(w) + G2(w), -1 * (-1 * p1) + -1 * q1) = L.expect_add(
        m1, L.conjD1(h2)
    )
    pe: -1 * (-1 * p1) + -1 * q1 == p = linarith(diff)
    eG: has_expect(M, P, lambda w: -1 * G1(w) + G2(w), p) = by(pe, m2)
    for n in nat:
        es: has_expect(M, P, orbit_sum(T, f, n), real(n) * p) = orbit_sum_expect(prob, pres, ex)
    evt: {
        w for w in a if seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), -1 * G1(w) + G2(w))
    } in M = limit_event(es, eG)
    joint = as_and(prob, a1, a2)
    for w in a:
        if seq_lim(lambda n: orbit_sum(T, lambda w: f1(w), n, w) / real(n), G1(w)) and seq_lim(
            lambda n: orbit_sum(T, lambda w: f2(w), n, w) / real(n), G2(w)
        ):
            l1: seq_lim(lambda n: orbit_sum(T, lambda w: f1(w), n, w) / real(n), G1(w)) = auto
            l2: seq_lim(lambda n: orbit_sum(T, lambda w: f2(w), n, w) / real(n), G2(w)) = auto
            l3: seq_lim(
                lambda n: -1 * (orbit_sum(T, lambda w: f1(w), n, w) / real(n)), -1 * G1(w)
            ) = L.seq_lim_scale(l1)
            l4: seq_lim(
                lambda n: (
                    -1 * (orbit_sum(T, lambda w: f1(w), n, w) / real(n))
                    + orbit_sum(T, lambda w: f2(w), n, w) / real(n)
                ),
                -1 * G1(w) + G2(w),
            ) = L.seq_lim_add(l3, l2)
            for n in nat:
                for v in a:
                    sp: f(v) == max(f(v), 0) + f2(v) = linarith
                fe: f == (lambda v: max(f(v), 0) + f2(v))
                o1: (
                    orbit_sum(T, f, n, w)
                    == orbit_sum(T, lambda v: max(f(v), 0) + f2(v), n, w)
                    == orbit_sum(T, lambda v: max(f(v), 0), n, w)
                    + orbit_sum(T, lambda v: f2(v), n, w)
                ) = by(orbit_sum_ext(sp), orbit_sum_plus)
                o2: orbit_sum(T, lambda v: f1(v), n, w) == -1 * orbit_sum(
                    T, lambda v: max(f(v), 0), n, w
                ) = orbit_sum_scale
                o3: orbit_sum(T, f, n, w) == -1 * orbit_sum(T, lambda v: f1(v), n, w) + orbit_sum(
                    T, lambda v: f2(v), n, w
                ) = linarith(o1, o2)
                if 0 <= n:
                    i = real_inverse(real(n))
                    d1: (
                        orbit_sum(T, lambda v: f1(v), n, w) / real(n)
                        == orbit_sum(T, lambda v: f1(v), n, w) * i
                    ) = L.real_divide_def
                    d2: (
                        orbit_sum(T, lambda v: f2(v), n, w) / real(n)
                        == orbit_sum(T, lambda v: f2(v), n, w) * i
                    ) = L.real_divide_def
                    d3: (
                        orbit_sum(T, f, n, w) / real(n)
                        == orbit_sum(T, f, n, w) * i
                        == (
                            -1 * orbit_sum(T, lambda v: f1(v), n, w)
                            + orbit_sum(T, lambda v: f2(v), n, w)
                        )
                        * i
                        == -1 * (orbit_sum(T, lambda v: f1(v), n, w) * i)
                        + orbit_sum(T, lambda v: f2(v), n, w) * i
                    ) = by(L.real_divide_def, o3, ring)
                    same: -1 * (orbit_sum(T, lambda w: f1(w), n, w) / real(n)) + orbit_sum(
                        T, lambda w: f2(w), n, w
                    ) / real(n) == orbit_sum(T, f, n, w) / real(n) = linarith(d1, d2, d3)
            rf: -1 * G1(w) + G2(w) == -1 * G1(w) + G2(w) = L.eq_refl
            pt: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), -1 * G1(w) + G2(w)) = (
                seq_lim_ofI(l4, same, rf)
            )
    fin: almost_surely(
        M, P, lambda w: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), -1 * G1(w) + G2(w))
    ) = as_mono(prob, joint, evt, pt)
    res = L.conjI(eG, fin)
    return by(res, witness=lambda w: -1 * G1(w) + G2(w))


@theorem(theory="ergodic")
def cocycle_below_sum(T: Fn[a, a], g: Fn[nat, a, real], n: nat, w: a):
    """A subadditive cocycle is at most the sum of its first term along the orbit."""
    coc = given(subadditive_cocycle(T, g))
    show(g(Suc(n), w) <= orbit_sum(T, g(1), Suc(n), w))
    match n:
        case 0:
            x: (
                orbit_sum(T, g(1), Suc(0), w)
                == orbit_sum(T, g(1), 0, w) + g(1, iterate(T, 0, w))
                == orbit_sum(T, g(1), 0, w) + g(1, w)
            ) = by(orbit_sum_Suc, L.iterate_def_1)
            y: orbit_sum(T, g(1), 0, w) == 0 = orbit_sum_0
            o: Suc(0) == 1 = auto
            z: g(Suc(0), w) == g(1, w) == g(1, w) = by(o, auto)
            _: g(Suc(0), w) <= orbit_sum(T, g(1), Suc(0), w) = linarith(x, y, z)
        case Suc(k):
            ih: g(Suc(k), w) <= orbit_sum(T, g(1), Suc(k), w) = cocycle_below_sum(T, g, k, w)
            x: orbit_sum(T, g(1), Suc(Suc(k)), w) == orbit_sum(T, g(1), Suc(k), w) + g(
                1, iterate(T, Suc(k), w)
            ) = orbit_sum_Suc
            c: g(Suc(k) + 1, w) <= g(Suc(k), w) + g(1, iterate(T, Suc(k), w)) = cocycle_split(coc)
            o: Suc(Suc(k)) == Suc(k) + 1 = auto
            z: g(Suc(Suc(k)), w) == g(Suc(k) + 1, w) == g(Suc(k) + 1, w) = by(o, auto)
            _: g(Suc(Suc(k)), w) <= orbit_sum(T, g(1), Suc(Suc(k)), w) = linarith(ih, x, c, z)


@theorem(theory="ergodic")
def drift_0(T: Fn[a, a], g: Fn[nat, a, real], w: a):
    show(drift(T, g, 0, w) == 0)
    z: nat(0) == 0 = L.eq_refl
    _: drift(T, g, 0, w) == (0 if nat(0) == 0 else g(0, w) - orbit_sum(T, g(1), 0, w)) == 0 = by(
        L.drift_def, L.if_P
    )


@theorem(theory="ergodic")
def drift_pos(T: Fn[a, a], g: Fn[nat, a, real], n: nat, w: a):
    h = given(1 <= n)
    show(drift(T, g, n, w) == g(n, w) - orbit_sum(T, g(1), n, w))
    if n == 0:
        _: False = linarith(h, n == 0)
    nz: ~(n == 0) = auto
    _: (
        drift(T, g, n, w)
        == (0 if n == 0 else g(n, w) - orbit_sum(T, g(1), n, w))
        == g(n, w) - orbit_sum(T, g(1), n, w)
    ) = by(L.drift_def, L.if_not_P)


@theorem(theory="ergodic")
def drift_nonpos(T: Fn[a, a], g: Fn[nat, a, real], n: nat, w: a):
    coc = given(subadditive_cocycle(T, g))
    show(drift(T, g, n, w) <= 0)
    match n:
        case 0:
            z = drift_0(T=T, g=g, w=w)
            _: drift(T, g, 0, w) <= 0 = linarith(z)
        case Suc(k):
            h: 1 <= Suc(k) = auto
            d: drift(T, g, Suc(k), w) == g(Suc(k), w) - orbit_sum(T, g(1), Suc(k), w) = drift_pos(h)
            b: g(Suc(k), w) <= orbit_sum(T, g(1), Suc(k), w) = cocycle_below_sum(coc)
            _: drift(T, g, Suc(k), w) <= 0 = linarith(d, b)


@theorem(theory="ergodic")
def drift_cocycle(T: Fn[a, a], g: Fn[nat, a, real]):
    """What is left after subtracting the sum of the first term is a subadditive cocycle."""
    coc = given(subadditive_cocycle(T, g))
    show(subadditive_cocycle(T, drift(T, g)))
    for m in nat:
        for n in nat:
            for w in a:
                z1 = drift_0(T=T, g=g, w=w)
                z2 = drift_0(T=T, g=g, w=iterate(T, m, w))
                if m == 0:
                    m0: m == 0
                    s: m + n == n = linarith(m0)
                    e1: drift(T, g, m + n, w) == drift(T, g, n, w) == drift(T, g, n, w) = by(
                        s, auto
                    )
                    e2: drift(T, g, m, w) == drift(T, g, 0, w) == drift(T, g, 0, w) = by(m0, auto)
                    e3: (
                        drift(T, g, n, iterate(T, m, w))
                        == drift(T, g, n, iterate(T, 0, w))
                        == drift(T, g, n, w)
                    ) = by(m0, L.iterate_def_1)
                    _: drift(T, g, m + n, w) <= drift(T, g, m, w) + drift(
                        T, g, n, iterate(T, m, w)
                    ) = linarith(z1, e1, e2, e3)
                else:
                    m1: 1 <= m = auto
                    if n == 0:
                        n0: n == 0
                        s: m + n == m = linarith(n0)
                        e1: drift(T, g, m + n, w) == drift(T, g, m, w) == drift(T, g, m, w) = by(
                            s, auto
                        )
                        e3: (
                            drift(T, g, n, iterate(T, m, w))
                            == drift(T, g, 0, iterate(T, m, w))
                            == drift(T, g, 0, iterate(T, m, w))
                        ) = by(n0, auto)
                        _: drift(T, g, m + n, w) <= drift(T, g, m, w) + drift(
                            T, g, n, iterate(T, m, w)
                        ) = linarith(z2, e1, e3)
                    else:
                        n1: 1 <= n = auto
                        mn: 1 <= m + n = linarith(m1)
                        d1: drift(T, g, m + n, w) == g(m + n, w) - orbit_sum(
                            T, g(1), m + n, w
                        ) = drift_pos(mn)
                        d2: drift(T, g, m, w) == g(m, w) - orbit_sum(T, g(1), m, w) = drift_pos(m1)
                        d3: drift(T, g, n, iterate(T, m, w)) == g(n, iterate(T, m, w)) - orbit_sum(
                            T, g(1), n, iterate(T, m, w)
                        ) = drift_pos(n1)
                        o: orbit_sum(T, g(1), m + n, w) == orbit_sum(T, g(1), m, w) + orbit_sum(
                            T, g(1), n, iterate(T, m, w)
                        ) = orbit_sum_add
                        c: g(m + n, w) <= g(m, w) + g(n, iterate(T, m, w)) = cocycle_split(coc)
                        _: drift(T, g, m + n, w) <= drift(T, g, m, w) + drift(
                            T, g, n, iterate(T, m, w)
                        ) = linarith(d1, d2, d3, o, c)
    return L.subadditive_cocycle_def


@theorem(theory="ergodic")
def drift_expect(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real], n: nat
):
    pres, ex = given(measure_preserving(M, P, T), all(has_expect(M, P, g(n), e(n)) for n in nat))
    show(has_expect(M, P, drift(T, g, n), 0 if n == 0 else e(n) - real(n) * e(1)))
    prob = L.expect_space(ex(n))
    if n == 0:
        n0: n == 0
        z: has_expect(M, P, lambda w: real(0), 0) = L.expect_const(prob)
        for w in a:
            z1 = drift_0(T=T, g=g, w=w)
            z2: drift(T, g, n, w) == drift(T, g, 0, w) == drift(T, g, 0, w) = by(n0, auto)
            z3: real(0) == drift(T, g, n, w) = linarith(z1, z2)
        x: has_expect(M, P, drift(T, g, n), 0) = expect_cong(z, z3)
        v: (0 if n == 0 else e(n) - real(n) * e(1)) == 0 = L.if_P(n0)
        _: has_expect(M, P, drift(T, g, n), 0 if n == 0 else e(n) - real(n) * e(1)) = by(v, x)
    else:
        n1: 1 <= n = auto
        s: has_expect(M, P, orbit_sum(T, g(1), n), real(n) * e(1)) = orbit_sum_expect(
            prob, pres, ex(1)
        )
        s2: has_expect(M, P, lambda w: -1 * orbit_sum(T, g(1), n, w), -1 * (real(n) * e(1))) = (
            L.expect_scale(s)
        )
        s3: has_expect(
            M, P, lambda w: g(n, w) + -1 * orbit_sum(T, g(1), n, w), e(n) + -1 * (real(n) * e(1))
        ) = L.expect_add(ex(n), s2)
        for w in a:
            d: drift(T, g, n, w) == g(n, w) - orbit_sum(T, g(1), n, w) = drift_pos(n1)
            d2: g(n, w) + -1 * orbit_sum(T, g(1), n, w) == drift(T, g, n, w) = linarith(d)
        x: has_expect(M, P, drift(T, g, n), e(n) + -1 * (real(n) * e(1))) = expect_cong(s3, d2)
        nz: ~(n == 0)
        v: (0 if n == 0 else e(n) - real(n) * e(1)) == e(n) - real(n) * e(1) = L.if_not_P(nz)
        v2: e(n) + -1 * (real(n) * e(1)) == (0 if n == 0 else e(n) - real(n) * e(1)) = linarith(v)
        _: has_expect(M, P, drift(T, g, n), 0 if n == 0 else e(n) - real(n) * e(1)) = by(v2, x)


@theorem(theory="ergodic")
def kingman_limit(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real], l: real
):
    """Kingman's theorem without the invariance of the limit."""
    pres, coc, ex, lim = given(
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        seq_lim(lambda n: e(n) / real(n), l),
    )
    show(
        any(
            has_expect(M, P, G, l)
            and almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w)))
            for G in variables
        )
    )
    prob = L.expect_space(ex(0))
    sub = cocycle_expect_subadditive(pres, coc, ex)
    c = l - e(1)

    def d(n: nat):
        return 0 if n == 0 else e(n) - real(n) * e(1)

    for n in nat:
        exd: has_expect(M, P, drift(T, g, n), d(n)) = drift_expect(pres, ex)
    cocd = drift_cocycle(coc)
    for n in nat:
        for w in a:
            neg: drift(T, g, n, w) <= 0 = drift_nonpos(coc)
    for n in nat:
        if n == 0:
            n0: n == 0
            v: d(n) == 0 = L.if_P(n0)
            z: real(n) == real(nat(0)) == 0 = by(n0, L.real_zero_def)
            z2: real(n) * c == 0 * c == 0 = by(z, L.real_mul_lzero)
            low: real(n) * c <= d(n) = linarith(v, z2)
        else:
            nz: ~(n == 0)
            v: d(n) == e(n) - real(n) * e(1) = L.if_not_P(nz)
            b: real(n) * l <= e(n) = fekete_below(sub, lim)
            r: real(n) * c == real(n) * l - real(n) * e(1) = ring
            low: real(n) * c <= d(n) = linarith(v, b, r)
    for t in real:
        if 0 < t:
            t0: 0 < t
            k, kk = choose(fekete_near(lim, t0))
            k1 = L.conjD1(kk)
            k2 = L.conjD2(kk)
            if k == 0:
                _: False = linarith(k1, k == 0)
            kz: ~(k == 0) = auto
            v: d(k) == e(k) - real(k) * e(1) = L.if_not_P(kz)
            r: real(k) * (c + t) == real(k) * (l + t) - real(k) * e(1) = ring
            up: d(k) <= real(k) * (c + t) = linarith(v, k2, r)
            both: 1 <= k and d(k) <= real(k) * (c + t) = auto
            near: any(1 <= k and d(k) <= real(k) * (c + t) for k in nat) = by(both, witness=k)
    nears: all(implies(0 < t, any(1 <= k and d(k) <= real(k) * (c + t) for k in nat)) for t in real)
    G1, h1 = choose(kingman_nonpos(prob, pres, cocd, neg, exd, low, nears))
    G2, h2 = choose(birkhoff_limit(pres, ex(1)))
    m1: has_expect(M, P, lambda w: G1(w) + G2(w), c + e(1)) = L.expect_add(
        L.conjD1(h1), L.conjD1(h2)
    )
    ce: c + e(1) == l = ring
    eG: has_expect(M, P, lambda w: G1(w) + G2(w), l) = by(ce, m1)
    evt: {
        w for w in a if seq_lim(lambda n: g(n, w) / real(n), G1(w) + G2(w))
    } in M = limit_event(ex, eG)
    joint = as_and(prob, L.conjD2(h1), L.conjD2(h2))
    for w in a:
        if seq_lim(lambda n: drift(T, g, n, w) / real(n), G1(w)) and seq_lim(
            lambda n: orbit_sum(T, g(1), n, w) / real(n), G2(w)
        ):
            l1: seq_lim(lambda n: drift(T, g, n, w) / real(n), G1(w)) = auto
            l2: seq_lim(lambda n: orbit_sum(T, g(1), n, w) / real(n), G2(w)) = auto
            l3 = L.seq_lim_add(l1, l2)
            for n in nat:
                if 1 <= n:
                    dp: drift(T, g, n, w) == g(n, w) - orbit_sum(T, g(1), n, w) = drift_pos(1 <= n)
                    gs: g(n, w) == drift(T, g, n, w) + orbit_sum(T, g(1), n, w) = linarith(dp)
                    i = real_inverse(real(n))
                    d1: drift(T, g, n, w) / real(n) == drift(T, g, n, w) * i = L.real_divide_def
                    d2: orbit_sum(T, g(1), n, w) / real(n) == orbit_sum(T, g(1), n, w) * i = (
                        L.real_divide_def
                    )
                    d3: (
                        g(n, w) / real(n)
                        == g(n, w) * i
                        == (drift(T, g, n, w) + orbit_sum(T, g(1), n, w)) * i
                        == drift(T, g, n, w) * i + orbit_sum(T, g(1), n, w) * i
                    ) = by(L.real_divide_def, gs, ring)
                    same: drift(T, g, n, w) / real(n) + orbit_sum(T, g(1), n, w) / real(n) == g(
                        n, w
                    ) / real(n) = linarith(d1, d2, d3)
            rf: G1(w) + G2(w) == G1(w) + G2(w) = L.eq_refl
            pt: seq_lim(lambda n: g(n, w) / real(n), G1(w) + G2(w)) = seq_lim_ofI(l3, same, rf)
    fin: almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G1(w) + G2(w))) = (
        as_mono(prob, joint, evt, pt)
    )
    res = L.conjI(eG, fin)
    return by(res, witness=lambda w: G1(w) + G2(w))


# --- the limit is invariant ----------------------------------------------------------------------


@theorem(theory="ergodic")
def limit_shift_le(T: Fn[a, a], g: Fn[nat, a, real], w: a, x: real, y: real):
    """The limit of the averages does not decrease along an orbit."""
    coc, lx, ly = given(
        subadditive_cocycle(T, g),
        seq_lim(lambda n: g(n, w) / real(n), x),
        seq_lim(lambda n: g(n, T(w)) / real(n), y),
    )
    show(x <= y)
    if y < x:
        d = (x - y) / 4
        d0: 0 < d = linarith
        N1, near1 = choose(L.seq_lim_near(lx, d0))
        N2, near2 = choose(L.seq_lim_near(ly, d0))
        N3, big = choose(nat_above(2 * d, g(1, w) - x + d + 1))
        dd: 0 < 2 * d = linarith(d0)
        n = N1 + N2 + N3 + 1
        n1: 1 <= n = auto
        n2: N2 <= n = auto
        n3: N1 <= n + 1 = auto
        n4: N3 <= n = auto
        n5: 1 <= n + 1 = auto
        a1: abs(g(n + 1, w) / real(n + 1) - x) < d = near1
        a2: abs(g(n, T(w)) / real(n) - y) < d = near2
        p1: 0 < real(n) = real_pos_nat(n1)
        p2: 0 < real(n + 1) = real_pos_nat(n5)
        b1: x - d <= g(n + 1, w) / real(n + 1) = linarith(a1)
        b2: (x - d) * real(n + 1) <= g(n + 1, w) = L.real_le_rdiv_eq(p2, b1)
        b3: g(n, T(w)) / real(n) <= y + d = linarith(a2)
        b4: g(n, T(w)) <= (y + d) * real(n) = L.real_le_ldiv_eq(p1, b3)
        one: iterate(T, 1, w) == T(w) = iterate_one
        comm: n + 1 == 1 + n = auto
        c: (
            g(n + 1, w) == g(1 + n, w) <= g(1, w) + g(n, iterate(T, 1, w)) == g(1, w) + g(n, T(w))
        ) = by(comm, cocycle_split(coc), one)
        r1: (x - d) * real(n + 1) == (x - d) * (real(n) + 1) == real(n) * (x - d) + x - d = by(
            real_add1, ring
        )
        r2: real(n) * (x - d) - (y + d) * real(n) == real(n) * (2 * d) = ring
        d2: 0 <= 2 * d = linarith(d0)
        mono: real(N3) * (2 * d) <= real(n) * (2 * d) = nat_mul_mono(d2, n4)
        _: False = linarith(b2, b4, c, r1, r2, mono, big)
    no: ~(y < x) = auto
    return linarith(no)


@theorem(theory="ergodic")
def as_map(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    f: Fn[a, b],
    R: Pred[b],
):
    """What holds almost surely on the image holds almost surely after the map."""
    pres, h = given(measure_map(M, P, N, Q, f), almost_surely(N, Q, R))
    show(almost_surely(M, P, lambda w: R(f(w))))
    parts = L.almost_surely_def(h)
    ev = L.conjD1(parts)
    one = L.conjD2(parts)
    both = map_event(pres, ev)
    for w in a:
        iff: (f(w) in {x for x in b if R(x)}) == R(f(w)) = L.member_collect
    same: {w for w in a if f(w) in {x for x in b if R(x)}} == {
        w for w in a if R(f(w))
    } = collect_cong(iff)
    ev0 = L.conjD1(both)
    ev2: {w for w in a if R(f(w))} in M = by(same, ev0)
    p0 = L.conjD2(both)
    p2: (
        P({w for w in a if R(f(w))})
        == P({w for w in a if f(w) in {x for x in b if R(x)}})
        == Q({x for x in b if R(x)})
        == 1
    ) = by(same, p0, one)
    res = L.conjI(ev2, p2)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def as_ge_equal(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[a, real], Y: Fn[a, real], m: real):
    """X <= Y almost surely with the same expectation gives X = Y almost surely."""
    hx, hy, le = given(
        has_expect(M, P, X, m), has_expect(M, P, Y, m), almost_surely(M, P, lambda w: X(w) <= Y(w))
    )
    show(almost_surely(M, P, lambda w: Y(w) == X(w)))
    prob = L.expect_space(hx)
    rx = L.expect_rv(hx)
    ry = L.expect_rv(hy)
    n1: has_expect(M, P, lambda w: -1 * X(w), -1 * m) = L.expect_scale(hx)
    d0: has_expect(M, P, lambda w: Y(w) + -1 * X(w), m + -1 * m) = L.expect_add(hy, n1)
    z: m + -1 * m == 0 = ring
    d1: has_expect(M, P, lambda w: Y(w) + -1 * X(w), 0) = by(z, d0)
    rd = L.expect_rv(d1)
    rm: random_var(M, lambda w: max(Y(w) + -1 * X(w), 0)) = rv_max_const(prob, rd)
    e1 = rv_eq_event(prob, rd, rm)
    for w in a:
        if X(w) <= Y(w):
            p1: Y(w) + -1 * X(w) == max(Y(w) + -1 * X(w), 0) = linarith
    q1 = as_mono(prob, le, e1, p1)
    d2 = expect_as(d1, rm, q1)
    for w in a:
        nn: 0 <= max(Y(w) + -1 * X(w), 0) = linarith
    q2 = as_zero(d2, nn)
    q3 = as_and(prob, q1, q2)
    e2 = rv_eq_event(prob, ry, rx)
    for w in a:
        if Y(w) + -1 * X(w) == max(Y(w) + -1 * X(w), 0) and max(Y(w) + -1 * X(w), 0) == 0:
            h1: Y(w) + -1 * X(w) == max(Y(w) + -1 * X(w), 0) = auto
            h2: max(Y(w) + -1 * X(w), 0) == 0 = auto
            p2: Y(w) == X(w) = linarith(h1, h2)
    return as_mono(prob, q3, e2, p2)


@theorem(theory="ergodic")
def limit_invariant(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], G: Fn[a, real], l: real
):
    """The limit of the averages is invariant almost surely."""
    pres, coc, eG, conv = given(
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        has_expect(M, P, G, l),
        almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w))),
    )
    show(almost_surely(M, P, lambda w: G(T(w)) == G(w)))
    prob = L.expect_space(eG)
    rG = L.expect_rv(eG)
    eT = preserving_expect(pres, eG)
    rT = L.expect_rv(eT)
    mp = L.measure_preserving_def(pres)
    conv2 = as_map(mp, conv, R=lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w)))
    joint = as_and(prob, conv, conv2)
    for w in a:
        if seq_lim(lambda n: g(n, w) / real(n), G(w)) and seq_lim(
            lambda n: g(n, T(w)) / real(n), G(T(w))
        ):
            h1: seq_lim(lambda n: g(n, w) / real(n), G(w)) = auto
            h2: seq_lim(lambda n: g(n, T(w)) / real(n), G(T(w))) = auto
            pt: G(w) <= G(T(w)) = limit_shift_le(coc, h1, h2)
    nT: random_var(M, lambda w: -1 * G(T(w))) = L.rv_scale(L.prob_space_sigma(prob), rT)
    df: random_var(M, lambda w: G(w) + -1 * G(T(w))) = L.rv_add(L.prob_space_sigma(prob), rG, nT)
    ev0: {w for w in a if G(w) + -1 * G(T(w)) <= 0} in M = L.rv_le(df)
    for w in a:
        if G(w) + -1 * G(T(w)) <= 0:
            one: G(w) <= G(T(w)) = linarith
        if G(w) <= G(T(w)):
            two: G(w) + -1 * G(T(w)) <= 0 = linarith
        iff: (G(w) + -1 * G(T(w)) <= 0) == (G(w) <= G(T(w))) = by(auto, one, two)
    same = collect_cong(iff)
    ev: {w for w in a if G(w) <= G(T(w))} in M = by(same, ev0)
    le = as_mono(prob, joint, ev, pt)
    return as_ge_equal(eG, eT, le)


# --- ergodic maps --------------------------------------------------------------------------------


@theorem(theory="ergodic")
def as_cong(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a], R: Pred[a]):
    """Equivalent properties hold almost surely together."""
    h, eq = given(almost_surely(M, P, Q), all(Q(w) == R(w) for w in a))
    show(almost_surely(M, P, R))
    parts = L.almost_surely_def(h)
    e1 = L.conjD1(parts)
    p1 = L.conjD2(parts)
    same: {w for w in a if Q(w)} == {w for w in a if R(w)} = collect_cong(eq)
    e2: {w for w in a if R(w)} in M = by(same, e1)
    p2: P({w for w in a if R(w)}) == P({w for w in a if Q(w)}) == 1 = by(same, p1)
    res = L.conjI(e2, p2)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def as_step(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], R: Pred[a]):
    """What holds almost surely holds almost surely after one step."""
    pres, h = given(measure_preserving(M, P, T), almost_surely(M, P, R))
    show(almost_surely(M, P, lambda w: R(T(w))))
    mp = L.measure_preserving_def(pres)
    return as_map(mp, h)


@theorem(theory="ergodic")
def as_iterate(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], R: Pred[a], n: nat):
    """What holds almost surely holds almost surely after n steps."""
    pres, h = given(measure_preserving(M, P, T), almost_surely(M, P, R))
    show(almost_surely(M, P, lambda w: R(iterate(T, n, w))))
    match n:
        case 0:
            for w in a:
                z: R(w) == R(iterate(T, 0, w)) == R(iterate(T, 0, w)) = by(L.iterate_def_1, auto)
            _: almost_surely(M, P, lambda w: R(iterate(T, 0, w))) = as_cong(h, z)
        case Suc(k):
            ih: almost_surely(M, P, lambda w: R(iterate(T, k, w))) = as_iterate(M, P, T, R, k)

            def later(v: a):
                return R(iterate(T, k, v))

            s: almost_surely(M, P, lambda w: R(iterate(T, k, T(w)))) = as_step(pres, ih, R=later)
            for w in a:
                o: Suc(k) == k + 1 = auto
                i: iterate(T, Suc(k), w) == iterate(T, k + 1, w) == iterate(T, k, T(w)) = by(
                    o, iterate_inside
                )
                z: (
                    R(iterate(T, k, T(w))) == R(iterate(T, Suc(k), w)) == R(iterate(T, Suc(k), w))
                ) = by(i, auto)
            _: almost_surely(M, P, lambda w: R(iterate(T, Suc(k), w))) = as_cong(s, z)


@theorem(theory="ergodic")
def settle_shift(T: Fn[a, a], G: Fn[a, real], c: real, w: a):
    """Whether G stays below c along an orbit from some time on does not change when the orbit
    starts one step later."""
    show(
        any(all(G(iterate(T, N + n, T(w))) <= c for n in nat) for N in nat)
        == any(all(G(iterate(T, N + n, w)) <= c for n in nat) for N in nat)
    )
    if any(all(G(iterate(T, N + n, T(w))) <= c for n in nat) for N in nat):
        N, low = choose(any(all(G(iterate(T, N + n, T(w))) <= c for n in nat) for N in nat))
        for n in nat:
            o: N + 1 + n == N + n + 1 = linarith
            i: iterate(T, N + 1 + n, w) == iterate(T, N + n + 1, w) == iterate(T, N + n, T(w)) = by(
                o, iterate_inside
            )
            l0: G(iterate(T, N + n, T(w))) <= c = low
            l1: G(iterate(T, N + 1 + n, w)) <= c = by(i, l0)
        one: any(all(G(iterate(T, N + n, w)) <= c for n in nat) for N in nat) = by(
            l1, witness=N + 1
        )
    if any(all(G(iterate(T, N + n, w)) <= c for n in nat) for N in nat):
        N, low = choose(any(all(G(iterate(T, N + n, w)) <= c for n in nat) for N in nat))
        for n in nat:
            o: N + (n + 1) == N + n + 1 = linarith
            i: iterate(T, N + (n + 1), w) == iterate(T, N + n + 1, w) == iterate(T, N + n, T(w)) = (
                by(o, iterate_inside)
            )
            l0: G(iterate(T, N + (n + 1), w)) <= c = low
            l1: G(iterate(T, N + n, T(w))) <= c = by(i, l0)
        two: any(all(G(iterate(T, N + n, T(w))) <= c for n in nat) for N in nat) = by(l1, witness=N)
    return by(auto, one, two)


@theorem(theory="ergodic")
def orbit_const(T: Fn[a, a], G: Fn[a, real], w: a, n: nat):
    """A function that does not change along an orbit keeps its first value."""
    h = given(all(G(iterate(T, n, T(w))) == G(iterate(T, n, w)) for n in nat))
    show(G(iterate(T, n, w)) == G(w))
    match n:
        case 0:
            _: G(iterate(T, 0, w)) == G(w) == G(w) = by(L.iterate_def_1, auto)
        case Suc(k):
            ih: G(iterate(T, k, w)) == G(w) = orbit_const(T, G, w, k)
            s: G(iterate(T, k, T(w))) == G(iterate(T, k, w)) = h
            o: Suc(k) == k + 1 = auto
            i: iterate(T, Suc(k), w) == iterate(T, k + 1, w) == iterate(T, k, T(w)) = by(
                o, iterate_inside
            )
            _: G(iterate(T, Suc(k), w)) == G(iterate(T, k, T(w))) == G(iterate(T, k, w)) == G(w) = (
                by(i, s, ih)
            )


@theorem(theory="ergodic")
def ergodic_const(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], G: Fn[a, real], l: real):
    """For an ergodic map, an integrable function that is invariant almost surely equals its
    expectation almost surely."""
    er, hG, inv = given(
        ergodic(M, P, T), has_expect(M, P, G, l), almost_surely(M, P, lambda w: G(T(w)) == G(w))
    )
    show(almost_surely(M, P, lambda w: G(w) == l))
    ed = L.ergodic_def(er)
    pres = L.conjD1(ed)
    zo = L.conjD2(ed)
    prob = L.expect_space(hG)
    sig = L.prob_space_sigma(prob)
    for N in nat:
        for n in nat:
            eg: has_expect(M, P, lambda w: G(iterate(T, N + n, w)), l) = iterate_expect(pres, hG)
            lv: {w for w in a if G(iterate(T, N + n, w)) <= l} in M = L.rv_le(L.expect_rv(eg))
        al: {
            w for w in a if all(G(iterate(T, N + n, w)) <= l for n in nat)
        } in M = L.event_all(sig, lv)
    ev: {
        w for w in a if any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat)
    } in M = L.event_ex(sig, al)
    S = {w for w in a if any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat)}
    for w in a:
        m1: (T(w) in S) == any(
            all(G(iterate(T, N + n, T(w))) <= l for n in nat) for N in nat
        ) = L.member_collect
        m2: (w in S) == any(
            all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat
        ) = L.member_collect
        sh = settle_shift(T=T, G=G, c=l, w=w)
        iff: (T(w) in S) == any(
            all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat
        ) = by(auto, m1, sh)
    same: {w for w in a if T(w) in S} == S = collect_cong(iff)
    zero_one: P(S) == 0 or P(S) == 1 = by(zo, ev, same)
    for n in nat:
        st: almost_surely(M, P, lambda w: G(T(iterate(T, n, w))) == G(iterate(T, n, w))) = (
            as_iterate(pres, inv, R=lambda w: G(T(w)) == G(w))
        )
    orb: almost_surely(
        M, P, lambda w: all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat)
    ) = as_all(prob, st)
    k = L.expect_const(prob, c=l)
    rG = L.expect_rv(hG)
    rk = L.expect_rv(k)
    lowev: {w for w in a if G(w) <= l} in M = L.rv_le(rG)
    upev: {w for w in a if l <= G(w)} in M = L.rv_ge(sig, rG)
    for w in a:
        if all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat):
            step: all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat)
            for n in nat:
                t1: iterate(T, n, T(w)) == iterate(T, n + 1, w) == iterate(T, n + 1, w) = by(
                    iterate_inside, auto
                )
                o: n + 1 == Suc(n) = auto
                t2: iterate(T, n + 1, w) == iterate(T, Suc(n), w) == T(iterate(T, n, w)) = by(
                    o, L.iterate_def_2
                )
                t3: G(T(iterate(T, n, w))) == G(iterate(T, n, w)) = step
                t5: iterate(T, n, T(w)) == iterate(T, n + 1, w) == T(iterate(T, n, w)) = by(t1, t2)
                t4: G(iterate(T, n, T(w))) == G(T(iterate(T, n, w))) == G(iterate(T, n, w)) = by(
                    t5, t3
                )
            for n in nat:
                con: G(iterate(T, n, w)) == G(w) = orbit_const(t4)
        keep: implies(
            all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat),
            all(G(iterate(T, n, w)) == G(w) for n in nat),
        )
    if P(S) == 1:
        full: P(S) == 1
        hS: almost_surely(
            M, P, lambda w: any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat)
        ) = L.almost_surely_def(L.conjI(ev, full))
        j = as_and(prob, orb, hS)
        for w in a:
            if all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat) and any(
                all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat
            ):
                h1: all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat) = auto
                h2: any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat) = auto
                con: all(G(iterate(T, n, w)) == G(w) for n in nat) = by(keep, h1)
                N, low = choose(h2)
                c1: G(iterate(T, N + 0, w)) == G(w) = con
                c2: G(iterate(T, N + 0, w)) <= l = low
                pt: G(w) <= l = linarith(c1, c2)
        le = as_mono(prob, j, lowev, pt)
        q = as_ge_equal(hG, k, le)
        qe = rv_eq_event(prob, rG, rk)
        for w in a:
            if l == G(w):
                sy: G(w) == l = auto
        _: almost_surely(M, P, lambda w: G(w) == l) = as_mono(prob, q, qe, sy)
    else:
        nf: ~(P(S) == 1)
        nil: P(S) == 0 = by(auto, zero_one, nf)
        cev = L.event_not(sig, ev)
        for w in a:
            nn: (~~any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat)) == any(
                all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat
            ) = auto
        nsame: {
            w for w in a if ~~any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat)
        } == S = collect_cong(nn)
        nz: (
            P({w for w in a if ~~any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat)})
            == P(S)
            == 0
        ) = by(nsame, nil)
        hS = as_of_null(prob, cev, nz)
        j = as_and(prob, orb, hS)
        for w in a:
            if all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat) and ~any(
                all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat
            ):
                h1: all(G(T(iterate(T, n, w))) == G(iterate(T, n, w)) for n in nat) = auto
                h2: ~any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat) = auto
                con: all(G(iterate(T, n, w)) == G(w) for n in nat) = by(keep, h1)
                if G(w) <= l:
                    gl: G(w) <= l
                    for n in nat:
                        c1: G(iterate(T, 0 + n, w)) == G(w) = con
                        c2: G(iterate(T, 0 + n, w)) <= l = linarith(c1, gl)
                    ex: any(all(G(iterate(T, N + n, w)) <= l for n in nat) for N in nat) = by(
                        c2, witness=0
                    )
                    _: False = by(auto, h2, ex)
                ng: ~(G(w) <= l) = auto
                pt: l <= G(w) = linarith(ng)
        le = as_mono(prob, j, upev, pt)
        _: almost_surely(M, P, lambda w: G(w) == l) = as_ge_equal(k, hG, le)


# --- the main theorems for a measure-preserving map ----------------------------------------------


@theorem(theory="ergodic")
def kingman(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real], c: real
):
    """Kingman's subadditive ergodic theorem."""
    pres, coc, ex, low = given(
        measure_preserving(M, P, T),
        subadditive_cocycle(T, g),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
    )
    show(
        any(
            any(
                seq_lim(lambda n: e(n) / real(n), l)
                and has_expect(M, P, G, l)
                and almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w)))
                and almost_surely(M, P, lambda w: G(T(w)) == G(w))
                for G in variables
            )
            for l in real
        )
    )
    l, lim = choose(cocycle_expect_lim(pres, coc, ex, low))
    G, hG = choose(kingman_limit(pres, coc, ex, lim))
    h1 = L.conjD1(hG)
    h2 = L.conjD2(hG)
    h3 = limit_invariant(pres, coc, h1, h2)
    every: (
        seq_lim(lambda n: e(n) / real(n), l)
        and has_expect(M, P, G, l)
        and almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w)))
        and almost_surely(M, P, lambda w: G(T(w)) == G(w))
    ) = auto
    some: any(
        seq_lim(lambda n: e(n) / real(n), l)
        and has_expect(M, P, G, l)
        and almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w)))
        and almost_surely(M, P, lambda w: G(T(w)) == G(w))
        for G in variables
    ) = by(every, witness=G)
    return by(some, witness=l)


@theorem(theory="ergodic")
def as_limit_const(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    g: Fn[nat, a, real],
    e: Fn[nat, real],
    G: Fn[a, real],
    l: real,
):
    """Replace an almost sure limit by the constant that it equals almost surely."""
    ex, conv, con = given(
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), G(w))),
        almost_surely(M, P, lambda w: G(w) == l),
    )
    show(almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), l)))
    prob = L.expect_space(ex(0))
    k = L.expect_const(prob, c=l)
    evt: {w for w in a if seq_lim(lambda n: g(n, w) / real(n), l)} in M = limit_event(ex, k)
    j = as_and(prob, conv, con)
    for w in a:
        if seq_lim(lambda n: g(n, w) / real(n), G(w)) and G(w) == l:
            h1: seq_lim(lambda n: g(n, w) / real(n), G(w)) = auto
            h2: G(w) == l = auto
            pt: seq_lim(lambda n: g(n, w) / real(n), l) = L.seq_lim_value(h1, h2)
    return as_mono(prob, j, evt, pt)


@theorem(theory="ergodic")
def kingman_ergodic(
    M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], g: Fn[nat, a, real], e: Fn[nat, real], c: real
):
    """Kingman's theorem for an ergodic map: the averages tend almost surely to a constant."""
    er, coc, ex, low = given(
        ergodic(M, P, T),
        subadditive_cocycle(T, g),
        all(has_expect(M, P, g(n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
    )
    show(
        any(
            seq_lim(lambda n: e(n) / real(n), l)
            and almost_surely(M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), l))
            for l in real
        )
    )
    pres = L.conjD1(L.ergodic_def(er))
    l, lim = choose(cocycle_expect_lim(pres, coc, ex, low))
    G, hG = choose(kingman_limit(pres, coc, ex, lim))
    h1 = L.conjD1(hG)
    h2 = L.conjD2(hG)
    h3 = limit_invariant(pres, coc, h1, h2)
    con = ergodic_const(er, h1, h3)
    fin = as_limit_const(ex, h2, con)
    both: seq_lim(lambda n: e(n) / real(n), l) and almost_surely(
        M, P, lambda w: seq_lim(lambda n: g(n, w) / real(n), l)
    ) = auto
    return by(both, witness=l)


@theorem(theory="ergodic")
def birkhoff(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], f: Fn[a, real], m: real):
    """Birkhoff's ergodic theorem."""
    pres, ex = given(measure_preserving(M, P, T), has_expect(M, P, f, m))
    show(
        any(
            has_expect(M, P, G, m)
            and almost_surely(
                M, P, lambda w: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), G(w))
            )
            and almost_surely(M, P, lambda w: G(T(w)) == G(w))
            for G in variables
        )
    )
    G, hG = choose(birkhoff_limit(pres, ex))
    h1 = L.conjD1(hG)
    h2 = L.conjD2(hG)
    coc: subadditive_cocycle(T, orbit_sum(T, f)) = orbit_sum_cocycle
    h3 = limit_invariant(pres, coc, h1, h2)
    every: (
        has_expect(M, P, G, m)
        and almost_surely(M, P, lambda w: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), G(w)))
        and almost_surely(M, P, lambda w: G(T(w)) == G(w))
    ) = auto
    return by(every, witness=G)


@theorem(theory="ergodic")
def birkhoff_ergodic(M: Set[Set[a]], P: Fn[Set[a], real], T: Fn[a, a], f: Fn[a, real], m: real):
    """Birkhoff's theorem for an ergodic map: time averages tend almost surely to the
    expectation."""
    er, ex = given(ergodic(M, P, T), has_expect(M, P, f, m))
    show(almost_surely(M, P, lambda w: seq_lim(lambda n: orbit_sum(T, f, n, w) / real(n), m)))
    pres = L.conjD1(L.ergodic_def(er))
    prob = L.expect_space(ex)
    G, hG = choose(birkhoff_limit(pres, ex))
    h1 = L.conjD1(hG)
    h2 = L.conjD2(hG)
    coc: subadditive_cocycle(T, orbit_sum(T, f)) = orbit_sum_cocycle
    h3 = limit_invariant(pres, coc, h1, h2)
    con = ergodic_const(er, h1, h3)
    for n in nat:
        es: has_expect(M, P, orbit_sum(T, f, n), real(n) * m) = orbit_sum_expect(prob, pres, ex)
    return as_limit_const(es, h2, con)


# --- generated sigma-algebras and image probabilities --------------------------------------------


@theorem(theory="ergodic")
def generated_member(G: Set[Set[a]], A: Set[a]):
    """The generated family contains the generators."""
    h = given(A in G)
    show(A in generated(G))
    for F in families:
        if sigma_algebra(F) and all(implies(B in G, B in F) for B in events):
            sub: all(implies(B in G, B in F) for B in events) = auto
            x: A in F = sub
    m: (
        A
        in {
            S
            for S in events
            if all(
                implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), S in F)
                for F in families
            )
        }
    ) == all(
        implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), A in F)
        for F in families
    ) = L.member_collect
    y: A in {
        S
        for S in events
        if all(
            implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), S in F)
            for F in families
        )
    } = by(auto, m, x)
    return by(L.generated_def, y)


@theorem(theory="ergodic")
def generated_least(G: Set[Set[a]], F: Set[Set[a]], A: Set[a]):
    """The generated family is in every sigma-algebra that contains the generators."""
    sig, sub, h = given(
        sigma_algebra(F), all(implies(B in G, B in F) for B in events), A in generated(G)
    )
    show(A in F)
    y: A in {
        S
        for S in events
        if all(
            implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), S in F)
            for F in families
        )
    } = by(L.generated_def, h)
    m: (
        A
        in {
            S
            for S in events
            if all(
                implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), S in F)
                for F in families
            )
        }
    ) == all(
        implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), A in F)
        for F in families
    ) = L.member_collect
    every: all(
        implies(sigma_algebra(F) and all(implies(B in G, B in F) for B in events), A in F)
        for F in families
    ) = by(auto, m, y)
    both = L.conjI(sig, sub)
    return by(every, both)


@theorem(theory="ergodic")
def sigma_intro(M: Set[Set[a]]):
    """The closure rules of a sigma-algebra, written with set comprehensions."""
    u, c, n = given(
        {w for w in a if True} in M,
        all(implies(A in M, {w for w in a if ~(w in A)} in M) for A in events),
        all(
            implies(all(A(n) in M for n in nat), {w for w in a if any(w in A(n) for n in nat)} in M)
            for A in event_seqs
        ),
    )
    show(sigma_algebra(M))
    for w in a:
        m1: member(w, univ) = L.member_univ
        m2: (w in {w for w in a if True}) == True = L.member_collect
        i: (w in {w for w in a if True}) == member(w, univ) = by(auto, m1, m2)
    u1 = L.event_eq(u, i)
    for A in events:
        if A in M:
            x: {w for w in a if ~(w in A)} in M = c
            for w in a:
                m1: member(w, univ) = L.member_univ
                m2: (w in {w for w in a if ~(w in A)}) == (~(w in A)) = L.member_collect
                m3: (w in diff(univ, A)) == (member(w, univ) and ~(w in A)) = L.member_diff
                i: (w in {w for w in a if ~(w in A)}) == (w in diff(univ, A)) = by(auto, m1, m2, m3)
            s2: {w for w in a if ~(w in A)} == diff(univ, A) = L.set_equal_iff(i)
            c1: diff(univ, A) in M = by(s2, x)
    return by(L.sigma_algebra_def, u1, c1, n)


@theorem(theory="ergodic")
def generated_sigma(G: Set[Set[a]]):
    """The generated family is a sigma-algebra."""
    show(sigma_algebra(generated(G)))

    def below(F: Set[Set[a]]):
        return sigma_algebra(F) and all(implies(B in G, B in F) for B in events)

    def every(S: Set[a]):
        return all(implies(below(F), S in F) for F in families)

    for F in families:
        if below(F):
            sig: sigma_algebra(F) = auto
            t: True = auto
            x: {w for w in a if True} in F = L.event_const(sig)
    u0: {w for w in a if True} in {S for S in events if every(S)} = L.member_collect(x)
    u: {w for w in a if True} in generated(G) = by(L.generated_def, u0)
    for A in events:
        if A in generated(G):
            ag: A in generated(G)
            for F in families:
                if below(F):
                    sig: sigma_algebra(F) = auto
                    sub: all(implies(B in G, B in F) for B in events) = auto
                    af: A in F = generated_least(sig, sub, ag)
                    af2 = L.event_member(af)
                    x: {w for w in a if ~(w in A)} in F = L.event_not(sig, af2)
            c0: {w for w in a if ~(w in A)} in {S for S in events if every(S)} = L.member_collect(x)
            c: {w for w in a if ~(w in A)} in generated(G) = by(L.generated_def, c0)
    for A in event_seqs:
        if all(A(n) in generated(G) for n in nat):
            ag: all(A(n) in generated(G) for n in nat)
            for F in families:
                if below(F):
                    sig: sigma_algebra(F) = auto
                    sub: all(implies(B in G, B in F) for B in events) = auto
                    for n in nat:
                        an: A(n) in generated(G) = ag
                        af: A(n) in F = generated_least(sig, sub, an)
                        af2: {w for w in a if w in A(n)} in F = L.event_member(af)
                    x: {w for w in a if any(w in A(n) for n in nat)} in F = L.event_ex(sig, af2)
            n0: {w for w in a if any(w in A(n) for n in nat)} in {
                S for S in events if every(S)
            } = L.member_collect(x)
            nn: {w for w in a if any(w in A(n) for n in nat)} in generated(
                G
            ) = by(L.generated_def, n0)
    return sigma_intro(u, c, nn)


@theorem(theory="ergodic")
def preimage_sigma(M: Set[Set[a]], f: Fn[a, b]):
    """The sets whose preimages are events form a sigma-algebra."""
    sig = given(sigma_algebra(M))
    show(sigma_algebra({S for S in events_b if {w for w in a if f(w) in S} in M}))
    N = {S for S in events_b if {w for w in a if f(w) in S} in M}
    for w in a:
        m1: (f(w) in {x for x in b if True}) == True = L.member_collect
        i: True == (f(w) in {x for x in b if True}) = by(auto, m1)
    u0: {w for w in a if True} in M = L.event_const(sig)
    u1: {w for w in a if f(w) in {x for x in b if True}} in M = L.event_same(u0, i)
    u: {x for x in b if True} in N = L.member_collect(u1)
    for A in events_b:
        if A in N:
            m0: (A in {S for S in events_b if {w for w in a if f(w) in S} in M}) == (
                {w for w in a if f(w) in A} in M
            ) = L.member_collect
            x: {w for w in a if f(w) in A} in M = by(auto, m0, A in N)
            y: {w for w in a if ~(f(w) in A)} in M = L.event_not(sig, x)
            for w in a:
                m2: (f(w) in {x for x in b if ~(x in A)}) == (~(f(w) in A)) = L.member_collect
                i: (~(f(w) in A)) == (f(w) in {x for x in b if ~(x in A)}) = by(auto, m2)
            z: {w for w in a if f(w) in {x for x in b if ~(x in A)}} in M = L.event_same(y, i)
            c: {x for x in b if ~(x in A)} in N = L.member_collect(z)
    for A in event_seqs_b:
        if all(A(n) in N for n in nat):
            each: all(A(n) in N for n in nat)
            for n in nat:
                an: A(n) in N = each
                m0: (A(n) in {S for S in events_b if {w for w in a if f(w) in S} in M}) == (
                    {w for w in a if f(w) in A(n)} in M
                ) = L.member_collect
                x: {w for w in a if f(w) in A(n)} in M = by(auto, m0, an)
            y: {w for w in a if any(f(w) in A(n) for n in nat)} in M = L.event_ex(sig, x)
            for w in a:
                m3: (f(w) in {x for x in b if any(x in A(n) for n in nat)}) == any(
                    f(w) in A(n) for n in nat
                ) = L.member_collect
                i: any(f(w) in A(n) for n in nat) == (
                    f(w) in {x for x in b if any(x in A(n) for n in nat)}
                ) = by(auto, m3)
            z: {
                w for w in a if f(w) in {x for x in b if any(x in A(n) for n in nat)}
            } in M = L.event_same(y, i)
            nn: {x for x in b if any(x in A(n) for n in nat)} in N = L.member_collect(z)
    return sigma_intro(u, c, nn)


@theorem(theory="ergodic")
def generated_preimage(M: Set[Set[a]], G: Set[Set[b]], f: Fn[a, b], S: Set[b]):
    """A map is measurable for the generated sigma-algebra if the preimages of the generators
    are events."""
    sig, gen, h = given(
        sigma_algebra(M),
        all(implies(A in G, {w for w in a if f(w) in A} in M) for A in events_b),
        S in generated(G),
    )
    show({w for w in a if f(w) in S} in M)
    big = preimage_sigma(sig, f=f)
    for A in events_b:
        if A in G:
            x: {w for w in a if f(w) in A} in M = gen
            sub: A in {
                S for S in events_b if {w for w in a if f(w) in S} in M
            } = L.member_collect(x)
    y: S in {S for S in events_b if {w for w in a if f(w) in S} in M} = generated_least(big, sub, h)
    m: (S in {S for S in events_b if {w for w in a if f(w) in S} in M}) == (
        {w for w in a if f(w) in S} in M
    ) = L.member_collect
    return by(auto, m, y)


@theorem(theory="ergodic")
def image_prob(
    M: Set[Set[a]], P: Fn[Set[a], real], N: Set[Set[b]], Q: Fn[Set[b], real], f: Fn[a, b]
):
    """The image of a probability is a probability."""
    prob, sig, pres = given(prob_space(M, P), sigma_algebra(N), measure_map(M, P, N, Q, f))
    show(prob_space(N, Q))
    s0 = L.sigma_algebra_def(sig)
    u = L.conjD1(s0)
    s1 = L.conjD2(s0)
    c = L.conjD1(s1)
    n = L.conjD2(s1)
    for A in events_b:
        if A in N:
            both = map_event(pres, A in N)
            e = L.conjD1(both)
            q = L.conjD2(both)
            p0: 0 <= P({w for w in a if f(w) in A}) = L.prob_nonneg(prob, e)
            pos: 0 <= Q(A) = linarith(q, p0)
    ub = map_event(pres, u)
    for w in a:
        m1: (w in {w for w in a if member(f(w), univ)}) == member(f(w), univ) = L.member_collect
        m2: member(f(w), univ) = L.member_univ
        al: w in {w for w in a if member(f(w), univ)} = by(auto, m1, m2)
    o1: P({w for w in a if member(f(w), univ)}) == 1 = L.prob_all(prob, al)
    o2: P({w for w in a if member(f(w), univ)}) == Q(univ) = L.conjD2(ub)
    one: Q(univ) == 1 = linarith(o1, o2)
    for A in event_seqs_b:
        if all(A(n) in N for n in nat):
            each: all(A(n) in N for n in nat)
            un: {x for x in b if any(x in A(n) for n in nat)} in N = n
            ue = map_event(pres, un)
            if all(all(implies(~(m == n), inter(A(m), A(n)) == set()) for n in nat) for m in nat):
                dis: all(
                    all(implies(~(m == n), inter(A(m), A(n)) == set()) for n in nat) for m in nat
                )
                for i in nat:
                    ai: A(i) in N = each
                    be = map_event(pres, ai)
                    ev: {w for w in a if f(w) in A(i)} in M = L.conjD1(be)
                for i in nat:
                    ai: A(i) in N = each
                    be = map_event(pres, ai)
                    qe: P({w for w in a if f(w) in A(i)}) == Q(A(i)) = L.conjD2(be)
                for m in nat:
                    for k in nat:
                        for w in a:
                            if w in {w for w in a if f(w) in A(m)}:
                                c1: (w in {w for w in a if f(w) in A(m)}) == (
                                    f(w) in A(m)
                                ) = L.member_collect
                                w1: f(w) in A(m) = by(auto, c1, w in {w for w in a if f(w) in A(m)})
                                if w in {w for w in a if f(w) in A(k)}:
                                    c2: (w in {w for w in a if f(w) in A(k)}) == (
                                        f(w) in A(k)
                                    ) = L.member_collect
                                    w2: f(w) in A(
                                        k
                                    ) = by(auto, c2, w in {w for w in a if f(w) in A(k)})
                                    if ~(m == k):
                                        em: inter(A(m), A(k)) == set() = dis
                                        i0: (f(w) in inter(A(m), A(k))) == (
                                            f(w) in A(m) and f(w) in A(k)
                                        ) = L.member_inter_iff
                                        i1: f(w) in inter(A(m), A(k)) = by(auto, i0, w1, w2)
                                        i2: ~(f(w) in inter(A(m), A(k))) = by(em, L.member_empty)
                                        _: False = by(auto, i1, i2)
                                    d1: m == k = auto
                                d2: implies(w in {w for w in a if f(w) in A(k)}, m == k)
                            dj: implies(
                                w in {w for w in a if f(w) in A(m)},
                                implies(w in {w for w in a if f(w) in A(k)}, m == k),
                            )
                for w in a:
                    m3: (
                        w in {w for w in a if f(w) in {x for x in b if any(x in A(n) for n in nat)}}
                    ) == (f(w) in {x for x in b if any(x in A(n) for n in nat)}) = L.member_collect
                    m4: (f(w) in {x for x in b if any(x in A(n) for n in nat)}) == any(
                        f(w) in A(n) for n in nat
                    ) = L.member_collect
                    if any(f(w) in A(n) for n in nat):
                        i, fi = choose(any(f(w) in A(n) for n in nat))
                        m5: (w in {w for w in a if f(w) in A(i)}) == (
                            f(w) in A(i)
                        ) = L.member_collect
                        wi: w in {w for w in a if f(w) in A(i)} = by(auto, m5, fi)
                        t1: any(w in {w for w in a if f(w) in A(n)} for n in nat) = by(
                            wi, witness=i
                        )
                    if any(w in {w for w in a if f(w) in A(n)} for n in nat):
                        i, wi = choose(any(w in {w for w in a if f(w) in A(n)} for n in nat))
                        m5: (w in {w for w in a if f(w) in A(i)}) == (
                            f(w) in A(i)
                        ) = L.member_collect
                        fi: f(w) in A(i) = by(auto, m5, wi)
                        t2: any(f(w) in A(n) for n in nat) = by(fi, witness=i)
                    m6: any(f(w) in A(n) for n in nat) == any(
                        w in {w for w in a if f(w) in A(n)} for n in nat
                    ) = by(auto, t1, t2)
                    iff: (
                        w in {w for w in a if f(w) in {x for x in b if any(x in A(n) for n in nat)}}
                    ) == any(
                        w in {w for w in a if f(w) in A(n)} for n in nat
                    ) = by(auto, m3, m4, m6)
                lim: seq_lim(
                    psum(lambda i: P({w for w in a if f(w) in A(i)})),
                    P({w for w in a if f(w) in {x for x in b if any(x in A(n) for n in nat)}}),
                ) = L.prob_countable(prob, ev, dj, iff)
                for k in nat:
                    pc: psum(lambda i: P({w for w in a if f(w) in A(i)}), k) == psum(
                        lambda i: Q(A(i)), k
                    ) = L.psum_cong
                l2 = L.seq_lim_same(lim, pc)
                v: P({w for w in a if f(w) in {x for x in b if any(x in A(n) for n in nat)}}) == Q(
                    {x for x in b if any(x in A(n) for n in nat)}
                ) = L.conjD2(ue)
                a0: seq_lim(
                    psum(lambda n: Q(A(n))), Q({x for x in b if any(x in A(n) for n in nat)})
                ) = L.seq_lim_value(l2, v)
            add: implies(
                all(all(implies(~(m == n), inter(A(m), A(n)) == set()) for n in nat) for m in nat),
                seq_lim(psum(lambda n: Q(A(n))), Q({x for x in b if any(x in A(n) for n in nat)})),
            )
    return by(L.prob_space_def, u, c, n, pos, one, add)


# --- the space of double sequences ---------------------------------------------------------------


@theorem(theory="ergodic")
def path_sigma():
    show(sigma_algebra(path_events))
    s = generated_sigma(
        G={
            A
            for A in path_sets
            if any(
                any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                for m in nat
            )
        }
    )
    return by(L.path_events_def, s)


@theorem(theory="ergodic")
def path_rv(m: nat, n: nat):
    """The coordinates are random variables."""
    show(random_var(path_events, lambda x: x(m, n)))
    for c in real:
        r: {x for x in paths if x(m, n) <= c} == {x for x in paths if x(m, n) <= c} = L.eq_refl
        e1: any(
            {x for x in paths if x(m, n) <= c} == {x for x in paths if x(m, n) <= d} for d in real
        ) = by(r, witness=c)
        e2: any(
            any(
                {x for x in paths if x(m, n) <= c} == {x for x in paths if x(m, k) <= d}
                for d in real
            )
            for k in nat
        ) = by(e1, witness=n)
        e3: any(
            any(
                any(
                    {x for x in paths if x(m, n) <= c} == {x for x in paths if x(j, k) <= d}
                    for d in real
                )
                for k in nat
            )
            for j in nat
        ) = by(e2, witness=m)
        g: {x for x in paths if x(m, n) <= c} in {
            A
            for A in path_sets
            if any(
                any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                for m in nat
            )
        } = L.member_collect(e3)
        p: {
            x for x in paths if x(m, n) <= c
        } in path_events = by(L.path_events_def, generated_member(g))
    return L.random_var_def(p)


@theorem(theory="ergodic")
def path_measurable(M: Set[Set[a]], X: Fn[nat, nat, a, real], S: Set[Fn[nat, nat, real]]):
    """A double sequence of random variables is a measurable map to the space of double
    sequences."""
    sig, rv, h = given(
        sigma_algebra(M),
        all(all(random_var(M, X(m, n)) for n in nat) for m in nat),
        S in path_events,
    )
    show({w for w in a if (lambda m, n: X(m, n, w)) in S} in M)
    h2: S in generated(
        {
            A
            for A in path_sets
            if any(
                any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                for m in nat
            )
        }
    ) = by(L.path_events_def, h)
    for A in path_sets:
        if A in {
            A
            for A in path_sets
            if any(
                any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                for m in nat
            )
        }:
            m0: (
                A
                in {
                    A
                    for A in path_sets
                    if any(
                        any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                        for m in nat
                    )
                }
            ) == any(
                any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                for m in nat
            ) = L.member_collect
            e3: any(
                any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                for m in nat
            ) = by(
                auto,
                m0,
                A
                in {
                    A
                    for A in path_sets
                    if any(
                        any(any(A == {x for x in paths if x(m, n) <= c} for c in real) for n in nat)
                        for m in nat
                    )
                },
            )
            m, e2 = choose(e3)
            n, e1 = choose(e2)
            c, eq = choose(e1)
            lv: {w for w in a if X(m, n, w) <= c} in M = L.rv_le
            for w in a:
                m1: ((lambda m, n: X(m, n, w)) in {x for x in paths if x(m, n) <= c}) == (
                    X(m, n, w) <= c
                ) = L.member_collect
                i: (X(m, n, w) <= c) == ((lambda m, n: X(m, n, w)) in A) = by(auto, m1, eq)
            g: {w for w in a if (lambda m, n: X(m, n, w)) in A} in M = L.event_same(lv, i)
    return generated_preimage(sig, g, h2, f=lambda w: lambda m, n: X(m, n, w))


@theorem(theory="ergodic")
def path_measure_map(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, nat, a, real]):
    """A double sequence of random variables maps its probability to its law."""
    prob, rv = given(prob_space(M, P), all(all(random_var(M, X(m, n)) for n in nat) for m in nat))
    show(measure_map(M, P, path_events, path_law(P, X), lambda w: lambda m, n: X(m, n, w)))
    sig = L.prob_space_sigma(prob)
    for S in path_sets:
        if S in path_events:
            e: {w for w in a if (lambda m, n: X(m, n, w)) in S} in M = path_measurable(sig, rv)
            p: path_law(P, X, S) == P(
                {w for w in a if (lambda m, n: X(m, n, w)) in S}
            ) = L.path_law_def
            q: P({w for w in a if (lambda m, n: X(m, n, w)) in S}) == path_law(P, X, S) = auto
            both = L.conjI(e, q)
    return by(L.measure_map_def, both)


@theorem(theory="ergodic")
def path_prob(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, nat, a, real]):
    """The law of a double sequence of random variables is a probability."""
    prob, rv = given(prob_space(M, P), all(all(random_var(M, X(m, n)) for n in nat) for m in nat))
    show(prob_space(path_events, path_law(P, X)))
    pm = path_measure_map(prob, rv)
    ps = path_sigma()
    return image_prob(prob, ps, pm)


@theorem(theory="ergodic")
def shift_event(S: Set[Fn[nat, nat, real]]):
    """The shift is measurable."""
    h = given(S in path_events)
    show({x for x in paths if path_shift(x) in S} in path_events)
    ps = path_sigma()
    for m in nat:
        for n in nat:
            r: random_var(path_events, lambda x: x(Suc(m), Suc(n))) = path_rv

    def later(m: nat, n: nat, x: Fn[nat, nat, real]):
        return x(Suc(m), Suc(n))

    e: {
        x for x in paths if (lambda m, n: x(Suc(m), Suc(n))) in S
    } in path_events = path_measurable(ps, r, h, X=later)
    for x in paths:
        for m in nat:
            for n in nat:
                d: x(Suc(m), Suc(n)) == path_shift(x, m, n) = L.path_shift_def
            f1: (lambda n: x(Suc(m), Suc(n))) == path_shift(x, m)
        fe: (lambda m, n: x(Suc(m), Suc(n))) == path_shift(x)
        i: ((lambda m, n: x(Suc(m), Suc(n))) in S) == (path_shift(x) in S) = by(fe, auto)
    return L.event_same(e, i)


@theorem(theory="ergodic")
def shift_law(P: Fn[Set[a], real], X: Fn[nat, nat, a, real], S: Set[Fn[nat, nat, real]]):
    show(
        path_law(P, X, {x for x in paths if path_shift(x) in S})
        == P({w for w in a if (lambda m, n: X(Suc(m), Suc(n), w)) in S})
    )
    e3: path_law(P, X, {x for x in paths if path_shift(x) in S}) == P(
        {w for w in a if (lambda m, n: X(m, n, w)) in {x for x in paths if path_shift(x) in S}}
    ) = L.path_law_def
    for w in a:
        m1: ((lambda m, n: X(m, n, w)) in {x for x in paths if path_shift(x) in S}) == (
            path_shift(lambda m, n: X(m, n, w)) in S
        ) = L.member_collect
        for m in nat:
            for n in nat:
                d: path_shift(lambda m, n: X(m, n, w), m, n) == X(
                    Suc(m), Suc(n), w
                ) = L.path_shift_def
            f1: path_shift(lambda m, n: X(m, n, w), m) == (lambda n: X(Suc(m), Suc(n), w))
        fe: path_shift(lambda m, n: X(m, n, w)) == (lambda m, n: X(Suc(m), Suc(n), w))
        m2: (path_shift(lambda m, n: X(m, n, w)) in S) == (
            (lambda m, n: X(Suc(m), Suc(n), w)) in S
        ) = by(fe, auto)
        i: ((lambda m, n: X(m, n, w)) in {x for x in paths if path_shift(x) in S}) == (
            (lambda m, n: X(Suc(m), Suc(n), w)) in S
        ) = by(auto, m1, m2)
    same = collect_cong(i)
    _: (
        path_law(P, X, {x for x in paths if path_shift(x) in S})
        == P(
            {w for w in a if (lambda m, n: X(m, n, w)) in {x for x in paths if path_shift(x) in S}}
        )
        == P({w for w in a if (lambda m, n: X(Suc(m), Suc(n), w)) in S})
    ) = by(e3, same)


@theorem(theory="ergodic")
def shift_preserving(P: Fn[Set[a], real], X: Fn[nat, nat, a, real]):
    """The shift preserves the law of a double sequence that is stationary in law."""
    st = given(stationary_law(P, X))
    show(measure_preserving(path_events, path_law(P, X), path_shift))
    sd = L.stationary_law_def(st)
    for S in path_sets:
        if S in path_events:
            sh: {x for x in paths if path_shift(x) in S} in path_events = shift_event
            e1: path_law(P, lambda m, n: X(Suc(m), Suc(n)), S) == path_law(P, X, S) = sd
            e2: path_law(P, lambda m, n: X(Suc(m), Suc(n)), S) == P(
                {w for w in a if (lambda m, n: X(Suc(m), Suc(n), w)) in S}
            ) = L.path_law_def
            e4: path_law(P, X, {x for x in paths if path_shift(x) in S}) == P(
                {w for w in a if (lambda m, n: X(Suc(m), Suc(n), w)) in S}
            ) = shift_law
            q: path_law(P, X, {x for x in paths if path_shift(x) in S}) == path_law(
                P, X, S
            ) = linarith(e1, e2, e4)
            both = L.conjI(sh, q)
    mp: measure_map(path_events, path_law(P, X), path_events, path_law(P, X), path_shift) = (
        L.measure_map_def(both)
    )
    return L.measure_preserving_def(mp)


@theorem(theory="ergodic")
def path_subadditive_event():
    """The subadditive double sequences are an event."""
    show({x for x in paths if subadditive_path(x)} in path_events)
    ps = path_sigma()
    for i in nat:
        for j in nat:
            for k in nat:
                r1: random_var(path_events, lambda x: x(i, j) + x(j, k)) = L.rv_add(
                    ps, path_rv(i, j), path_rv(j, k)
                )
                e0: {
                    x for x in paths if x(i, k) <= x(i, j) + x(j, k)
                } in path_events = L.event_rv_le(ps, path_rv(i, k), r1)
                if i <= j and j <= k:
                    yes: i <= j and j <= k
                    for x in paths:
                        q: (x(i, k) <= x(i, j) + x(j, k)) == implies(
                            i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k)
                        ) = by(auto, yes)
                    e1: {
                        x for x in paths if implies(i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k))
                    } in path_events = L.event_same(e0, q)
                else:
                    no: ~(i <= j and j <= k)
                    t: {x for x in paths if True} in path_events = L.event_const(ps)
                    for x in paths:
                        q: True == implies(
                            i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k)
                        ) = by(auto, no)
                    e1: {
                        x for x in paths if implies(i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k))
                    } in path_events = L.event_same(t, q)
            a1: {
                x
                for x in paths
                if all(implies(i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k)) for k in nat)
            } in path_events = L.event_all(ps, e1)
        a2: {
            x
            for x in paths
            if all(
                all(implies(i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k)) for k in nat)
                for j in nat
            )
        } in path_events = L.event_all(ps, a1)
    a3: {
        x
        for x in paths
        if all(
            all(
                all(implies(i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k)) for k in nat)
                for j in nat
            )
            for i in nat
        )
    } in path_events = L.event_all(ps, a2)
    for x in paths:
        d: all(
            all(
                all(implies(i <= j and j <= k, x(i, k) <= x(i, j) + x(j, k)) for k in nat)
                for j in nat
            )
            for i in nat
        ) == subadditive_path(x) = L.subadditive_path_def
    return L.event_same(a3, d)


@theorem(theory="ergodic")
def map_expect_pos_back(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    p: real,
):
    """A nonnegative function on the image has the expectation of its composition with the map."""
    prob, probQ, pres, rv, hx, pos = given(
        prob_space(M, P),
        prob_space(N, Q),
        measure_map(M, P, N, Q, T),
        random_var(N, X),
        expect_pos(M, P, lambda w: X(T(w)), p),
        all(0 <= X(w) for w in b),
    )
    show(expect_pos(N, Q, X, p))
    each: all(implies(lower_sum(M, P, lambda w: X(T(w)), s), s <= p) for s in real) and all(
        implies(all(implies(lower_sum(M, P, lambda w: X(T(w)), s), s <= c) for s in real), p <= c)
        for c in real
    ) = L.expect_pos_def(hx)
    up = L.conjD1(each)
    for Z in functions_b:
        for s in real:
            if simple_var(N, Q, Z, s) and all(Z(w) <= X(w) for w in b):
                sv: simple_var(N, Q, Z, s) = auto
                le: all(Z(w) <= X(w) for w in b) = auto
                low: lower_sum(N, Q, X, s) = L.lower_sum_simple(sv, le)
                lowM: lower_sum(M, P, lambda w: X(T(w)), s) = map_lower_sum(pres, low)
                bd: s <= p = by(up, lowM)
    q, hq = choose(L.expect_pos_exists(probQ, pos, bd))
    hM: expect_pos(M, P, lambda w: X(T(w)), q) = map_expect_pos(prob, probQ, pres, rv, hq, pos)
    eq: q == p = L.expect_pos_unique(hM, hx)
    return by(eq, hq)


@theorem(theory="ergodic")
def map_expect_back(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    T: Fn[a, b],
    X: Fn[b, real],
    m: real,
):
    """A measurable function on the image has the expectation of its composition with the map."""
    prob, probQ, pres, rX, h = given(
        prob_space(M, P),
        prob_space(N, Q),
        measure_map(M, P, N, Q, T),
        random_var(N, X),
        has_expect(M, P, lambda w: X(T(w)), m),
    )
    show(has_expect(N, Q, X, m))
    p, ex1 = choose(expect_split(h))
    q, split = choose(ex1)
    up: expect_pos(M, P, lambda w: max(X(T(w)), 0), p) = by(auto, split)
    down: expect_pos(M, P, lambda w: max(-1 * X(T(w)), 0), q) = by(auto, split)
    diff: m == p - q = by(auto, split)
    sig = L.prob_space_sigma(probQ)
    r1: random_var(N, lambda w: max(X(w), 0)) = rv_max_const(probQ, rX)
    r0: random_var(N, lambda w: -1 * X(w)) = L.rv_scale(sig, rX)
    r2: random_var(N, lambda w: max(-1 * X(w), 0)) = rv_max_const(probQ, r0)
    for w in b:
        s1: 0 <= max(X(w), 0) = linarith
    for w in b:
        s2: 0 <= max(-1 * X(w), 0) = linarith
    upT = map_expect_pos_back(prob, probQ, pres, r1, up, s1, X=lambda w: max(X(w), 0))
    downT = map_expect_pos_back(prob, probQ, pres, r2, down, s2, X=lambda w: max(-1 * X(w), 0))
    j = expect_join(probQ, rX, r1, r2, upT, downT)
    return by(diff, j)


# --- the shift as a map with a subadditive cocycle -----------------------------------------------


@theorem(theory="ergodic")
def path_step_in(x: Fn[nat, nat, real]):
    h = given(subadditive_path(x))
    show(path_step(x) == path_shift(x))
    _: path_step(x) == (path_shift(x) if subadditive_path(x) else x) == path_shift(x) = by(
        L.path_step_def, L.if_P(h)
    )


@theorem(theory="ergodic")
def path_step_out(x: Fn[nat, nat, real]):
    h = given(~subadditive_path(x))
    show(path_step(x) == x)
    _: path_step(x) == (path_shift(x) if subadditive_path(x) else x) == x = by(
        L.path_step_def, L.if_not_P(h)
    )


@theorem(theory="ergodic")
def path_value_in(x: Fn[nat, nat, real], n: nat):
    h = given(subadditive_path(x))
    show(path_value(n, x) == x(0, n))
    _: path_value(n, x) == (x(0, n) if subadditive_path(x) else 0) == x(0, n) = by(
        L.path_value_def, L.if_P(h)
    )


@theorem(theory="ergodic")
def path_value_out(x: Fn[nat, nat, real], n: nat):
    h = given(~subadditive_path(x))
    show(path_value(n, x) == 0)
    _: path_value(n, x) == (x(0, n) if subadditive_path(x) else 0) == 0 = by(
        L.path_value_def, L.if_not_P(h)
    )


@theorem(theory="ergodic")
def shift_subadditive(x: Fn[nat, nat, real]):
    h = given(subadditive_path(x))
    show(subadditive_path(path_shift(x)))
    d = L.subadditive_path_def(h)
    for i in nat:
        for j in nat:
            for k in nat:
                if i <= j and j <= k:
                    s1: i <= j = auto
                    s2: j <= k = auto
                    t1: Suc(i) <= Suc(j) = auto
                    t2: Suc(j) <= Suc(k) = auto
                    t = L.conjI(t1, t2)
                    c: x(Suc(i), Suc(k)) <= x(Suc(i), Suc(j)) + x(Suc(j), Suc(k)) = by(d, t)
                    e1: path_shift(x, i, k) == x(Suc(i), Suc(k)) = L.path_shift_def
                    e2: path_shift(x, i, j) == x(Suc(i), Suc(j)) = L.path_shift_def
                    e3: path_shift(x, j, k) == x(Suc(j), Suc(k)) = L.path_shift_def
                    r: path_shift(x, i, k) <= path_shift(x, i, j) + path_shift(
                        x, j, k
                    ) = linarith(c, e1, e2, e3)
    return L.subadditive_path_def(r)


@theorem(theory="ergodic")
def step_iterate(x: Fn[nat, nat, real], m: nat):
    """On subadditive double sequences the m-th iterate shifts both indices by m."""
    h = given(subadditive_path(x))
    show(
        subadditive_path(iterate(path_step, m, x))
        and iterate(path_step, m, x) == (lambda i, j: x(m + i, m + j))
    )
    match m:
        case 0:
            z: iterate(path_step, 0, x) == x = L.iterate_def_1
            s: subadditive_path(iterate(path_step, 0, x)) = by(z, h)
            for i in nat:
                for j in nat:
                    o1: 0 + i == i = linarith
                    o2: 0 + j == j = linarith
                    e: x(i, j) == x(0 + i, j) == x(0 + i, 0 + j) = by(o1, o2)
                f1: x(i) == (lambda j: x(0 + i, 0 + j))
            f2: x == (lambda i, j: x(0 + i, 0 + j))
            q: iterate(path_step, 0, x) == x == (lambda i, j: x(0 + i, 0 + j)) = by(z, f2)
            _ = L.conjI(s, q)
        case Suc(k):
            ih: subadditive_path(iterate(path_step, k, x)) and iterate(path_step, k, x) == (
                lambda i, j: x(k + i, k + j)
            ) = step_iterate(x, k)
            i1 = L.conjD1(ih)
            i2 = L.conjD2(ih)
            z: (
                iterate(path_step, Suc(k), x)
                == path_step(iterate(path_step, k, x))
                == path_shift(iterate(path_step, k, x))
            ) = by(L.iterate_def_2, path_step_in(i1))
            s0 = shift_subadditive(i1)
            s: subadditive_path(iterate(path_step, Suc(k), x)) = by(z, s0)
            for i in nat:
                for j in nat:
                    o1: k + Suc(i) == Suc(k) + i = linarith
                    o2: k + Suc(j) == Suc(k) + j = linarith
                    e: (
                        path_shift(lambda i, j: x(k + i, k + j), i, j)
                        == x(k + Suc(i), k + Suc(j))
                        == x(Suc(k) + i, k + Suc(j))
                        == x(Suc(k) + i, Suc(k) + j)
                    ) = by(L.path_shift_def, o1, o2)
                f1: path_shift(lambda i, j: x(k + i, k + j), i) == (
                    lambda j: x(Suc(k) + i, Suc(k) + j)
                )
            f2: path_shift(lambda i, j: x(k + i, k + j)) == (lambda i, j: x(Suc(k) + i, Suc(k) + j))
            q: (
                iterate(path_step, Suc(k), x)
                == path_shift(iterate(path_step, k, x))
                == path_shift(lambda i, j: x(k + i, k + j))
                == (lambda i, j: x(Suc(k) + i, Suc(k) + j))
            ) = by(z, i2, f2)
            _ = L.conjI(s, q)


@theorem(theory="ergodic")
def step_iterate_out(x: Fn[nat, nat, real], m: nat):
    h = given(~subadditive_path(x))
    show(iterate(path_step, m, x) == x)
    match m:
        case 0:
            _: iterate(path_step, 0, x) == x = L.iterate_def_1
        case Suc(k):
            ih: iterate(path_step, k, x) == x = step_iterate_out(x, k)
            _: (
                iterate(path_step, Suc(k), x)
                == path_step(iterate(path_step, k, x))
                == path_step(x)
                == x
            ) = by(L.iterate_def_2, ih, path_step_out(h))


@theorem(theory="ergodic")
def path_cocycle():
    """The entries ``x 0 n`` are a subadditive cocycle of the modified shift."""
    show(subadditive_cocycle(path_step, path_value))
    for m in nat:
        for n in nat:
            for x in paths:
                if subadditive_path(x):
                    yes: subadditive_path(x)
                    d = L.subadditive_path_def(yes)
                    it = step_iterate(x, m, yes)
                    i1 = L.conjD1(it)
                    i2 = L.conjD2(it)
                    l1: 0 <= m = auto
                    l2: m <= m + n = linarith
                    l = L.conjI(l1, l2)
                    s: x(0, m + n) <= x(0, m) + x(m, m + n) = by(d, l)
                    a1: path_value(m + n, x) == x(0, m + n) = path_value_in(yes)
                    a2: path_value(m, x) == x(0, m) = path_value_in(yes)
                    a3: (
                        path_value(n, iterate(path_step, m, x))
                        == path_value(n, lambda i, j: x(m + i, m + j))
                        == path_value(n, lambda i, j: x(m + i, m + j))
                    ) = by(i2, auto)
                    i3: subadditive_path(lambda i, j: x(m + i, m + j)) = by(i2, i1)
                    a4: path_value(n, lambda i, j: x(m + i, m + j)) == x(
                        m + 0, m + n
                    ) = path_value_in(i3)
                    o: m + 0 == m = linarith
                    a5: x(m + 0, m + n) == x(m, m + n) == x(m, m + n) = by(o, auto)
                    _: path_value(m + n, x) <= path_value(m, x) + path_value(
                        n, iterate(path_step, m, x)
                    ) = linarith(s, a1, a2, a3, a4, a5)
                else:
                    no: ~subadditive_path(x)
                    i0 = step_iterate_out(x, m, no)
                    a1: path_value(m + n, x) == 0 = path_value_out(no)
                    a2: path_value(m, x) == 0 = path_value_out(no)
                    a3: path_value(n, iterate(path_step, m, x)) == path_value(n, x) == 0 = by(
                        i0, path_value_out(no)
                    )
                    _: path_value(m + n, x) <= path_value(m, x) + path_value(
                        n, iterate(path_step, m, x)
                    ) = linarith(a1, a2, a3)
    return L.subadditive_cocycle_def


# --- subadditive processes that are stationary in law --------------------------------------------


@theorem(theory="ergodic")
def as_always(M: Set[Set[a]], P: Fn[Set[a], real], Q: Pred[a]):
    """What always holds, holds almost surely."""
    prob, h = given(prob_space(M, P), all(Q(w) for w in a))
    show(almost_surely(M, P, Q))
    t: {w for w in a if True} in M = L.event_const(L.prob_space_sigma(prob))
    for w in a:
        q: Q(w) = h
        i: True == Q(w) = by(auto, q)
        m: w in {w for w in a if Q(w)} = L.member_collect(q)
    ev = L.event_same(t, i)
    one = L.prob_all(prob, m)
    res = L.conjI(ev, one)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def prob_as_le(M: Set[Set[a]], P: Fn[Set[a], real], A: Set[a], B: Set[a]):
    """If ``A`` implies ``B`` almost surely, then ``A`` is at most as probable."""
    prob, ha, hb, h = given(
        prob_space(M, P), A in M, B in M, almost_surely(M, P, lambda w: implies(w in A, w in B))
    )
    show(P(A) <= P(B))
    nu = as_null(prob, h)
    n1 = L.conjD1(nu)
    n2 = L.conjD2(nu)
    for w in a:
        if w in A:
            wa: w in A
            m: (w in {w for w in a if ~implies(w in A, w in B)}) == (
                ~implies(w in A, w in B)
            ) = L.member_collect
            cov: w in B or w in {w for w in a if ~implies(w in A, w in B)} = by(auto, m, wa)
    le: P(A) <= P(B) + P(
        {w for w in a if ~implies(w in A, w in B)}
    ) = L.prob_union_le(prob, hb, n1, ha, cov)
    return linarith(le, n2)


@theorem(theory="ergodic")
def path_value_rv(n: nat):
    show(random_var(path_events, path_value(n)))
    ps = path_sigma()
    su = path_subadditive_event()
    ns: {x for x in paths if ~subadditive_path(x)} in path_events = L.event_not(ps, su)
    for c in real:
        e1: {x for x in paths if x(0, n) <= c} in path_events = L.rv_le(path_rv(0, n))
        e2: {
            x for x in paths if subadditive_path(x) and x(0, n) <= c
        } in path_events = L.event_and(ps, su, e1)
        e3: {x for x in paths if 0 <= c} in path_events = L.event_const(ps)
        e4: {
            x for x in paths if ~subadditive_path(x) and 0 <= c
        } in path_events = L.event_and(ps, ns, e3)
        e5: {
            x
            for x in paths
            if subadditive_path(x) and x(0, n) <= c or ~subadditive_path(x) and 0 <= c
        } in path_events = L.event_or(ps, e2, e4)
        for x in paths:
            if subadditive_path(x):
                yes: subadditive_path(x)
                v: path_value(n, x) == x(0, n) = path_value_in(yes)
                v2: (path_value(n, x) <= c) == (x(0, n) <= c) == (x(0, n) <= c) = by(v, auto)
                i: (subadditive_path(x) and x(0, n) <= c or ~subadditive_path(x) and 0 <= c) == (
                    path_value(n, x) <= c
                ) = by(auto, yes, v2)
            else:
                no: ~subadditive_path(x)
                v: path_value(n, x) == 0 = path_value_out(no)
                v2: (path_value(n, x) <= c) == (real(0) <= c) == (real(0) <= c) = by(v, auto)
                i: (subadditive_path(x) and x(0, n) <= c or ~subadditive_path(x) and 0 <= c) == (
                    path_value(n, x) <= c
                ) = by(auto, no, v2)
        fin: {x for x in paths if path_value(n, x) <= c} in path_events = L.event_same(e5, i)
    return L.random_var_def(fin)


@theorem(theory="ergodic")
def step_preserving(Q: Fn[Set[Fn[nat, nat, real]], real]):
    """The shift that leaves the double sequences outside the subadditive ones alone still
    preserves the measure."""
    prob, pres, good = given(
        prob_space(path_events, Q),
        measure_preserving(path_events, Q, path_shift),
        almost_surely(path_events, Q, subadditive_path),
    )
    show(measure_preserving(path_events, Q, path_step))
    ps = path_sigma()
    su = path_subadditive_event()
    ns: {x for x in paths if ~subadditive_path(x)} in path_events = L.event_not(ps, su)
    for S in path_sets:
        if S in path_events:
            sv: S in path_events
            both = preserving_event(pres, sv)
            s1 = L.conjD1(both)
            s2 = L.conjD2(both)
            e1: {
                x for x in paths if subadditive_path(x) and path_shift(x) in S
            } in path_events = L.event_and(ps, su, s1)
            m0 = L.event_member(sv)
            e2: {
                x for x in paths if ~subadditive_path(x) and x in S
            } in path_events = L.event_and(ps, ns, m0)
            e3: {
                x
                for x in paths
                if subadditive_path(x) and path_shift(x) in S or ~subadditive_path(x) and x in S
            } in path_events = L.event_or(ps, e1, e2)
            for x in paths:
                if subadditive_path(x):
                    yes: subadditive_path(x)
                    v = path_step_in(yes)
                    v2: (path_step(x) in S) == (path_shift(x) in S) == (path_shift(x) in S) = by(
                        v, auto
                    )
                    i: (
                        subadditive_path(x)
                        and path_shift(x) in S
                        or ~subadditive_path(x)
                        and x in S
                    ) == (path_step(x) in S) = by(auto, yes, v2)
                else:
                    no: ~subadditive_path(x)
                    v = path_step_out(no)
                    v2: (path_step(x) in S) == (x in S) == (x in S) = by(v, auto)
                    i: (
                        subadditive_path(x)
                        and path_shift(x) in S
                        or ~subadditive_path(x)
                        and x in S
                    ) == (path_step(x) in S) = by(auto, no, v2)
            ev: {x for x in paths if path_step(x) in S} in path_events = L.event_same(e3, i)
            for x in paths:
                m1: (x in {x for x in paths if path_step(x) in S}) == (
                    path_step(x) in S
                ) = L.member_collect
                m2: (x in {x for x in paths if path_shift(x) in S}) == (
                    path_shift(x) in S
                ) = L.member_collect
                if subadditive_path(x):
                    yes: subadditive_path(x)
                    v = path_step_in(yes)
                    v2: (path_step(x) in S) == (path_shift(x) in S) == (path_shift(x) in S) = by(
                        v, auto
                    )
                    f1: implies(
                        x in {x for x in paths if path_step(x) in S},
                        x in {x for x in paths if path_shift(x) in S},
                    ) = by(auto, m1, m2, v2)
            for x in paths:
                m1: (x in {x for x in paths if path_step(x) in S}) == (
                    path_step(x) in S
                ) = L.member_collect
                m2: (x in {x for x in paths if path_shift(x) in S}) == (
                    path_shift(x) in S
                ) = L.member_collect
                if subadditive_path(x):
                    yes: subadditive_path(x)
                    v = path_step_in(yes)
                    v2: (path_step(x) in S) == (path_shift(x) in S) == (path_shift(x) in S) = by(
                        v, auto
                    )
                    f2: implies(
                        x in {x for x in paths if path_shift(x) in S},
                        x in {x for x in paths if path_step(x) in S},
                    ) = by(auto, m1, m2, v2)
            c1 = L.event_member(ev)
            c2 = L.event_member(s1)
            for x in paths:
                r: (
                    ~(x in {x for x in paths if path_step(x) in S})
                    or x in {x for x in paths if path_shift(x) in S}
                ) == implies(
                    x in {x for x in paths if path_step(x) in S},
                    x in {x for x in paths if path_shift(x) in S},
                ) = auto
            g1: {
                x
                for x in paths
                if implies(
                    x in {x for x in paths if path_step(x) in S},
                    x in {x for x in paths if path_shift(x) in S},
                )
            } in path_events = L.event_same(L.event_or(ps, L.event_not(ps, c1), c2), r)
            for x in paths:
                r: (
                    ~(x in {x for x in paths if path_shift(x) in S})
                    or x in {x for x in paths if path_step(x) in S}
                ) == implies(
                    x in {x for x in paths if path_shift(x) in S},
                    x in {x for x in paths if path_step(x) in S},
                ) = auto
            g2: {
                x
                for x in paths
                if implies(
                    x in {x for x in paths if path_shift(x) in S},
                    x in {x for x in paths if path_step(x) in S},
                )
            } in path_events = L.event_same(L.event_or(ps, L.event_not(ps, c2), c1), r)
            h1 = as_mono(prob, good, g1, f1)
            h2 = as_mono(prob, good, g2, f2)
            le1 = prob_as_le(prob, ev, s1, h1)
            le2 = prob_as_le(prob, s1, ev, h2)
            q: Q({x for x in paths if path_step(x) in S}) == Q(S) = linarith(le1, le2, s2)
            res = L.conjI(ev, q)
    mp: measure_map(path_events, Q, path_events, Q, path_step) = L.measure_map_def(res)
    return L.measure_preserving_def(mp)


@theorem(theory="ergodic")
def as_subadditive(M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, nat, a, real]):
    """Countably many inequalities that hold almost surely hold together almost surely."""
    prob, sub = given(
        prob_space(M, P),
        all(
            all(
                all(
                    implies(
                        i <= j and j <= k,
                        almost_surely(M, P, lambda w: X(i, k, w) <= X(i, j, w) + X(j, k, w)),
                    )
                    for k in nat
                )
                for j in nat
            )
            for i in nat
        ),
    )
    show(almost_surely(M, P, lambda w: subadditive_path(lambda m, n: X(m, n, w))))
    for i in nat:
        for j in nat:
            for k in nat:
                if i <= j and j <= k:
                    yes: i <= j and j <= k
                    s: almost_surely(M, P, lambda w: X(i, k, w) <= X(i, j, w) + X(j, k, w)) = by(
                        sub, yes
                    )
                    for w in a:
                        q: (X(i, k, w) <= X(i, j, w) + X(j, k, w)) == implies(
                            i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)
                        ) = by(auto, yes)
                    a0: almost_surely(
                        M,
                        P,
                        lambda w: implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)),
                    ) = as_cong(s, q)
                else:
                    no: ~(i <= j and j <= k)
                    for w in a:
                        q: implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)) = by(
                            auto, no
                        )
                    a0: almost_surely(
                        M,
                        P,
                        lambda w: implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)),
                    ) = as_always(prob, q)
            a1: almost_surely(
                M,
                P,
                lambda w: all(
                    implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)) for k in nat
                ),
            ) = as_all(prob, a0)
        a2: almost_surely(
            M,
            P,
            lambda w: all(
                all(implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)) for k in nat)
                for j in nat
            ),
        ) = as_all(prob, a1)
    a3: almost_surely(
        M,
        P,
        lambda w: all(
            all(
                all(implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)) for k in nat)
                for j in nat
            )
            for i in nat
        ),
    ) = as_all(prob, a2)
    for w in a:
        d: all(
            all(
                all(implies(i <= j and j <= k, X(i, k, w) <= X(i, j, w) + X(j, k, w)) for k in nat)
                for j in nat
            )
            for i in nat
        ) == subadditive_path(lambda m, n: X(m, n, w)) = L.subadditive_path_def
    return as_cong(a3, d)


@theorem(theory="ergodic")
def as_map_back(
    M: Set[Set[a]],
    P: Fn[Set[a], real],
    N: Set[Set[b]],
    Q: Fn[Set[b], real],
    f: Fn[a, b],
    R: Pred[b],
):
    """What holds almost surely after the map holds almost surely on the image."""
    pres, ev, h = given(
        measure_map(M, P, N, Q, f),
        {x for x in b if R(x)} in N,
        almost_surely(M, P, lambda w: R(f(w))),
    )
    show(almost_surely(N, Q, R))
    one = L.conjD2(L.almost_surely_def(h))
    both = map_event(pres, ev)
    for w in a:
        iff: (f(w) in {x for x in b if R(x)}) == R(f(w)) = L.member_collect
    same: {w for w in a if f(w) in {x for x in b if R(x)}} == {
        w for w in a if R(f(w))
    } = collect_cong(iff)
    p0 = L.conjD2(both)
    p1: P({w for w in a if f(w) in {x for x in b if R(x)}}) == P({w for w in a if R(f(w))}) == 1 = (
        by(same, one)
    )
    q: Q({x for x in b if R(x)}) == 1 = linarith(p0, p1)
    res = L.conjI(ev, q)
    return L.almost_surely_def(res)


@theorem(theory="ergodic")
def stationary_limit(
    M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, nat, a, real], e: Fn[nat, real], c: real
):
    """The limit of a subadditive process that is stationary in law, as a function on the space
    of double sequences."""
    rv, st, sub, ex, low = given(
        all(all(random_var(M, X(m, n)) for n in nat) for m in nat),
        stationary_law(P, X),
        all(
            all(
                all(
                    implies(
                        i <= j and j <= k,
                        almost_surely(M, P, lambda w: X(i, k, w) <= X(i, j, w) + X(j, k, w)),
                    )
                    for k in nat
                )
                for j in nat
            )
            for i in nat
        ),
        all(has_expect(M, P, X(0, n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
    )
    show(
        any(
            any(
                seq_lim(lambda n: e(n) / real(n), l)
                and has_expect(path_events, path_law(P, X), G, l)
                and almost_surely(
                    M,
                    P,
                    lambda w: seq_lim(lambda n: X(0, n, w) / real(n), G(lambda m, n: X(m, n, w))),
                )
                and almost_surely(path_events, path_law(P, X), lambda x: G(path_shift(x)) == G(x))
                for G in path_functions
            )
            for l in real
        )
    )
    prob = L.expect_space(ex(0))
    probQ = path_prob(prob, rv)
    pm = path_measure_map(prob, rv)
    shp = shift_preserving(st)
    good = as_subadditive(prob, sub)
    su = path_subadditive_event()
    goodQ: almost_surely(path_events, path_law(P, X), subadditive_path) = as_map_back(pm, su, good)
    stp = step_preserving(probQ, shp, goodQ)
    for n in nat:
        pv = path_value_rv(n)
        vr: random_var(M, lambda w: path_value(n, lambda m, n: X(m, n, w))) = map_rv(pm, pv)
        for w in a:
            if subadditive_path(lambda m, n: X(m, n, w)):
                yes: subadditive_path(lambda m, n: X(m, n, w))
                v: path_value(n, lambda m, n: X(m, n, w)) == X(0, n, w) = path_value_in(yes)
                sy: X(0, n, w) == path_value(n, lambda m, n: X(m, n, w)) = linarith(v)
        qe = rv_eq_event(prob, L.expect_rv(ex(n)), vr)
        aq = as_mono(prob, good, qe, sy)
        hv: has_expect(M, P, lambda w: path_value(n, lambda m, n: X(m, n, w)), e(n)) = expect_as(
            ex(n), vr, aq
        )
        hq: has_expect(path_events, path_law(P, X), path_value(n), e(n)) = map_expect_back(
            prob, probQ, pm, pv, hv
        )
    coc = path_cocycle()
    l, lim = choose(cocycle_expect_lim(stp, coc, hq, low))
    G, hG = choose(kingman_limit(stp, coc, hq, lim))
    g1 = L.conjD1(hG)
    g2 = L.conjD2(hG)
    g3 = limit_invariant(stp, coc, g1, g2)
    rG = L.expect_rv(g1)
    rS = preserving_rv(shp, rG)
    se = rv_eq_event(probQ, rS, rG)
    j1 = as_and(probQ, goodQ, g3)
    for x in paths:
        if subadditive_path(x) and G(path_step(x)) == G(x):
            yes: subadditive_path(x) = auto
            q: G(path_step(x)) == G(x) = auto
            v = path_step_in(yes)
            fin: G(path_shift(x)) == G(path_step(x)) == G(x) = by(v, q)
    inv = as_mono(probQ, j1, se, fin)

    def conv_at(x: Fn[nat, nat, real]):
        return seq_lim(lambda n: path_value(n, x) / real(n), G(x))

    c1: almost_surely(
        M,
        P,
        lambda w: seq_lim(
            lambda n: path_value(n, lambda m, n: X(m, n, w)) / real(n), G(lambda m, n: X(m, n, w))
        ),
    ) = as_map(pm, g2, R=conv_at)
    gm: has_expect(M, P, lambda w: G(lambda m, n: X(m, n, w)), l) = map_expect(prob, pm, g1)
    evt = limit_event(ex, gm)
    j2 = as_and(prob, good, c1)
    for w in a:
        if subadditive_path(lambda m, n: X(m, n, w)) and seq_lim(
            lambda n: path_value(n, lambda m, n: X(m, n, w)) / real(n), G(lambda m, n: X(m, n, w))
        ):
            yes: subadditive_path(lambda m, n: X(m, n, w)) = auto
            h: seq_lim(
                lambda n: path_value(n, lambda m, n: X(m, n, w)) / real(n),
                G(lambda m, n: X(m, n, w)),
            ) = auto
            for n in nat:
                v: path_value(n, lambda m, n: X(m, n, w)) == X(0, n, w) = path_value_in(yes)
                v2: (
                    path_value(n, lambda m, n: X(m, n, w)) / real(n)
                    == X(0, n, w) / real(n)
                    == X(0, n, w) / real(n)
                ) = by(v, auto)
            pt: seq_lim(lambda n: X(0, n, w) / real(n), G(lambda m, n: X(m, n, w))) = (
                L.seq_lim_same(h, v2)
            )
    conv = as_mono(prob, j2, evt, pt)
    every: (
        seq_lim(lambda n: e(n) / real(n), l)
        and has_expect(path_events, path_law(P, X), G, l)
        and almost_surely(
            M, P, lambda w: seq_lim(lambda n: X(0, n, w) / real(n), G(lambda m, n: X(m, n, w)))
        )
        and almost_surely(path_events, path_law(P, X), lambda x: G(path_shift(x)) == G(x))
    ) = auto
    some: any(
        seq_lim(lambda n: e(n) / real(n), l)
        and has_expect(path_events, path_law(P, X), G, l)
        and almost_surely(
            M, P, lambda w: seq_lim(lambda n: X(0, n, w) / real(n), G(lambda m, n: X(m, n, w)))
        )
        and almost_surely(path_events, path_law(P, X), lambda x: G(path_shift(x)) == G(x))
        for G in path_functions
    ) = by(every, witness=G)
    return by(some, witness=l)


@theorem(theory="ergodic")
def kingman_stationary(
    M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, nat, a, real], e: Fn[nat, real], c: real
):
    """Kingman's theorem for a subadditive process that is stationary in law."""
    rv, st, sub, ex, low = given(
        all(all(random_var(M, X(m, n)) for n in nat) for m in nat),
        stationary_law(P, X),
        all(
            all(
                all(
                    implies(
                        i <= j and j <= k,
                        almost_surely(M, P, lambda w: X(i, k, w) <= X(i, j, w) + X(j, k, w)),
                    )
                    for k in nat
                )
                for j in nat
            )
            for i in nat
        ),
        all(has_expect(M, P, X(0, n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
    )
    show(
        any(
            any(
                seq_lim(lambda n: e(n) / real(n), l)
                and has_expect(M, P, G, l)
                and almost_surely(M, P, lambda w: seq_lim(lambda n: X(0, n, w) / real(n), G(w)))
                for G in variables
            )
            for l in real
        )
    )
    prob = L.expect_space(ex(0))
    pm = path_measure_map(prob, rv)
    l, hl = choose(stationary_limit(rv, st, sub, ex, low))
    G, hG = choose(hl)
    h1 = L.conjD1(hG)
    r1 = L.conjD2(hG)
    h2 = L.conjD1(r1)
    h3 = L.conjD1(L.conjD2(r1))
    gm: has_expect(M, P, lambda w: G(lambda m, n: X(m, n, w)), l) = map_expect(prob, pm, h2)
    every = L.conjI(h1, L.conjI(gm, h3))
    some: any(
        seq_lim(lambda n: e(n) / real(n), l)
        and has_expect(M, P, G, l)
        and almost_surely(M, P, lambda w: seq_lim(lambda n: X(0, n, w) / real(n), G(w)))
        for G in variables
    ) = by(every, witness=lambda w: G(lambda m, n: X(m, n, w)))
    return by(some, witness=l)


@theorem(theory="ergodic")
def preserving_stationary(P: Fn[Set[a], real], X: Fn[nat, nat, a, real]):
    """The shift preserves the law only if the process is stationary in law."""
    pres = given(measure_preserving(path_events, path_law(P, X), path_shift))
    show(stationary_law(P, X))
    for S in path_sets:
        if S in path_events:
            both = preserving_event(pres, S in path_events)
            q: path_law(P, X, {x for x in paths if path_shift(x) in S}) == path_law(
                P, X, S
            ) = L.conjD2(both)
            e2: path_law(P, lambda m, n: X(Suc(m), Suc(n)), S) == P(
                {w for w in a if (lambda m, n: X(Suc(m), Suc(n), w)) in S}
            ) = L.path_law_def
            e4: path_law(P, X, {x for x in paths if path_shift(x) in S}) == P(
                {w for w in a if (lambda m, n: X(Suc(m), Suc(n), w)) in S}
            ) = shift_law
            r: path_law(P, lambda m, n: X(Suc(m), Suc(n)), S) == path_law(
                P, X, S
            ) = linarith(q, e2, e4)
    return L.stationary_law_def(r)


@theorem(theory="ergodic")
def kingman_stationary_ergodic(
    M: Set[Set[a]], P: Fn[Set[a], real], X: Fn[nat, nat, a, real], e: Fn[nat, real], c: real
):
    """If moreover the shift is ergodic for the law of the process, the limit is a constant."""
    rv, er, sub, ex, low = given(
        all(all(random_var(M, X(m, n)) for n in nat) for m in nat),
        ergodic(path_events, path_law(P, X), path_shift),
        all(
            all(
                all(
                    implies(
                        i <= j and j <= k,
                        almost_surely(M, P, lambda w: X(i, k, w) <= X(i, j, w) + X(j, k, w)),
                    )
                    for k in nat
                )
                for j in nat
            )
            for i in nat
        ),
        all(has_expect(M, P, X(0, n), e(n)) for n in nat),
        all(real(n) * c <= e(n) for n in nat),
    )
    show(
        any(
            seq_lim(lambda n: e(n) / real(n), l)
            and almost_surely(M, P, lambda w: seq_lim(lambda n: X(0, n, w) / real(n), l))
            for l in real
        )
    )
    prob = L.expect_space(ex(0))
    pm = path_measure_map(prob, rv)
    st = preserving_stationary(L.conjD1(L.ergodic_def(er)))
    l, hl = choose(stationary_limit(rv, st, sub, ex, low))
    G, hG = choose(hl)
    h1 = L.conjD1(hG)
    r1 = L.conjD2(hG)
    h2 = L.conjD1(r1)
    r2 = L.conjD2(r1)
    h3 = L.conjD1(r2)
    h4 = L.conjD2(r2)
    con = ergodic_const(er, h2, h4)

    def at(x: Fn[nat, nat, real]):
        return G(x) == l

    con2: almost_surely(M, P, lambda w: G(lambda m, n: X(m, n, w)) == l) = as_map(pm, con, R=at)
    fin = as_limit_const(ex, h3, con2)
    both = L.conjI(h1, fin)
    return by(both, witness=l)
