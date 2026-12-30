"""Find the smallest period of a network, with a certificate.  Nothing here is trusted.

    python solve.py network.json certificate.json

For a period that is too small some closed route needs more time than its trains have.  The
search starts with such a period, raises it to what that route needs, and stops when no route
asks for more.  The last route and the departure times are the certificate.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

from network import Network, read_network


def departures_or_late_route(
    network: Network, period: Fraction
) -> tuple[list[Fraction], list[int] | None]:
    """Departure times that keep all connections, or a closed route for which that fails."""
    times = [Fraction(0)] * len(network.events)
    reached_by: list[int | None] = [None] * len(times)
    changed = None
    for _ in range(len(times) + 1):
        changed = None
        for i, c in enumerate(network.connections):
            earliest = times[c.start] + c.time - period * c.trains
            if earliest > times[c.end]:
                times[c.end], reached_by[c.end], changed = earliest, i, c.end
        if changed is None:
            return times, None
    # Still changing after that many rounds: going back from here ends in a closed route.
    event = changed
    for _ in times:
        event = network.connections[reached_by[event]].start
    route, first = [], event
    while not route or event != first:
        route.append(reached_by[event])
        event = network.connections[route[-1]].start
    return times, route[::-1]


def solve(network: Network) -> tuple[Fraction, list[Fraction], list[int]]:
    """The smallest period, departure times for it and a route that needs all of it."""
    period = -sum((abs(c.time) for c in network.connections), Fraction(1))
    critical = None
    while True:
        times, route = departures_or_late_route(network, period)
        if route is None:
            break
        trains = sum(network.connections[i].trains for i in route)
        if trains == 0:
            raise ValueError(f"no period works: the closed route {route} has no trains")
        period = sum((network.connections[i].time for i in route), Fraction(0)) / trains
        critical = route
    if critical is None:
        raise ValueError("every period works: the network has no closed route")
    return period, times, critical


def main(network_file: str, certificate_file: str) -> None:
    network = read_network(network_file)
    period, times, route = solve(network)
    certificate = {
        "period": str(period),
        "departures": {name: str(t) for name, t in zip(network.events, times)},
        "critical route": route,
    }
    Path(certificate_file).write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
    print(f"smallest period: {period} (about {float(period):.2f})")
    print("it is set by this closed route:")
    for i in route:
        c = network.connections[i]
        print(f"  {network.events[c.start]} -> {network.events[c.end]}: {c.time}, {c.trains} train(s)")


if __name__ == "__main__":
    main(*sys.argv[1:])
