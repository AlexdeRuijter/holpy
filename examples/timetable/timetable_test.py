"""The solver against brute force, and the checker against right and wrong certificates."""

from __future__ import annotations

import copy
import random
from fractions import Fraction
from itertools import permutations
from pathlib import Path

import pytest

from check import check, proof_file
from holpy.pyproof import PyProofError
from network import Connection, Network, read_network
from solve import solve

HERE = Path(__file__).parent

# Two trains on a loop of 7 + 8 minutes, and a shuttle of 5 minutes: the period is 15 / 2.
SMALL = Network(
    ["a", "b"],
    [
        Connection(0, 1, Fraction(7), 1),
        Connection(1, 0, Fraction(8), 1),
        Connection(0, 0, Fraction(5), 1),
    ],
)
CERTIFICATE = {"period": "15/2", "departures": {"a": "1/2", "b": "0"}, "critical route": [0, 1]}


def certificate_of(network: Network) -> dict:
    period, times, route = solve(network)
    return {
        "period": period,
        "departures": dict(zip(network.events, times)),
        "critical route": route,
    }


def largest_ratio(network: Network) -> Fraction:
    """Time per train, over all closed routes that visit no event twice."""
    best = None
    events = range(len(network.events))
    for size in range(1, len(events) + 1):
        for order in permutations(events, size):
            sums = {(Fraction(0), 0)}
            for a, b in zip(order, order[1:] + order[:1]):
                legs = [c for c in network.connections if (c.start, c.end) == (a, b)]
                sums = {(t + c.time, k + c.trains) for t, k in sums for c in legs}
            for t, k in sums:
                best = t / k if best is None else max(best, t / k)
    return best


def test_solver_agrees_with_brute_force() -> None:
    rng = random.Random(1)
    for _ in range(100):
        n = rng.randint(1, 4)
        network = Network(
            [str(i) for i in range(n)],
            [
                Connection(i, (i + 1) % n, Fraction(rng.randint(0, 9), rng.randint(1, 3)), 1)
                for i in range(n)
            ]
            + [
                Connection(
                    rng.randrange(n), rng.randrange(n), Fraction(rng.randint(-3, 9)), rng.randint(1, 3)
                )
                for _ in range(rng.randint(0, 5))
            ],
        )
        period, times, route = solve(network)
        assert period == largest_ratio(network)
        assert all(
            times[c.start] + c.time <= times[c.end] + period * c.trains for c in network.connections
        )
        legs = [network.connections[i] for i in route]
        assert all(a.end == b.start for a, b in zip(legs, legs[1:] + legs[:1]))
        assert sum(c.time for c in legs) == period * sum(c.trains for c in legs)


def test_solver_without_an_answer() -> None:
    with pytest.raises(ValueError, match="every period works"):
        solve(Network(["a", "b"], [Connection(0, 1, Fraction(1), 1)]))
    with pytest.raises(ValueError, match="no period works"):
        solve(Network(["a"], [Connection(0, 0, Fraction(1), 0)]))


def test_the_example_is_accepted() -> None:
    network = read_network(HERE / "network.json")
    verdict = check(network, certificate_of(network))
    assert verdict.startswith("smallest_period 10 this_start this_end this_time this_trains (231 / 8)")
    assert "kernel-checked, no oracle and no trusted macro" in verdict


@pytest.mark.parametrize(
    ("key", "value", "reason"),
    [
        ("period", "8", "sides .15"),  # too large: the route does not need it
        ("period", "7", "false at c = "),  # too small: a connection is missed
        ("departures", {"a": "0", "b": "0"}, "false at c = 1"),
        ("critical route", [0], "this_cycle"),  # not closed
        ("critical route", [2], "has the sides"),  # closed, but not critical
        ("critical route", [0, 7], "this_"),  # no such connection
    ],
)
def test_wrong_certificates_are_rejected(key: str, value: object, reason: str) -> None:
    certificate = {**copy.deepcopy(CERTIFICATE), key: value}
    with pytest.raises(PyProofError, match=reason):
        check(SMALL, certificate)


def test_a_certificate_does_not_fit_a_changed_network() -> None:
    slower = Network(SMALL.events, [Connection(0, 1, Fraction(9), 1), *SMALL.connections[1:]])
    with pytest.raises(PyProofError, match="false at c = 0"):
        check(slower, CERTIFICATE)


@pytest.mark.parametrize(
    ("key", "value"),
    [("period", "0) or (1"), ("critical route", ["0"]), ("critical route", []), ("critical route", [-1])],
)
def test_only_numbers_reach_the_proof_file(key: str, value: object) -> None:
    with pytest.raises(ValueError):
        proof_file(SMALL, {**CERTIFICATE, key: value})
