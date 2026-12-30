# ruff: noqa: F821, F841  (`Suc` and the names of steps are read by pyproof, not run by Python)
"""When is a period the smallest possible one?  Proved once, for every network.

A network has ``m`` connections.  Connection ``c`` says that event ``end(c)`` waits for event
``start(c)`` plus ``time(c)``, and that this takes ``trains(c)`` periods.
"""

from __future__ import annotations

from holpy.pyproof import (
    Fn, L, auto, by, definition, given, implies, linarith, nlinarith, ring, show, theorem,
)
from holpy.pyproof.library import nat, real


@definition(theory="real")
def total(n: nat, f: Fn[nat, real]) -> real:
    """The sum ``f(0) + ... + f(n - 1)``."""
    match n:
        case 0:
            return real(0)
        case Suc(k):
            return total(k, f) + f(k)


@definition(theory="real")
def timetable(
    m: nat, start: Fn[nat, nat], end: Fn[nat, nat], time: Fn[nat, real], trains: Fn[nat, real],
    period: real, departure: Fn[nat, real],
) -> bool:
    """All ``m`` connections are kept when event ``i`` repeats at ``departure(i) + k * period``."""
    return all(
        departure(start(c)) + time(c) <= departure(end(c)) + period * trains(c) for c in range(m)
    )


@definition(theory="real")
def smallest_period(
    m: nat, start: Fn[nat, nat], end: Fn[nat, nat], time: Fn[nat, real], trains: Fn[nat, real], period: real
) -> bool:
    """Some timetable has this period, and no timetable has a smaller one."""
    return any(timetable(m, start, end, time, trains, period, d) for d in type(time)) & all(
        implies(timetable(m, start, end, time, trains, p, d), period <= p) for p in real for d in type(time)
    )


@theorem(theory="real")
def along_a_route(
    n: nat, m: nat, start: Fn[nat, nat], end: Fn[nat, nat], time: Fn[nat, real], trains: Fn[nat, real],
    p: real, d: Fn[nat, real], route: Fn[nat, nat], steps: nat,
):
    """Following connections one after the other adds up their inequalities."""
    keeps, valid, linked = given(
        timetable(m, start, end, time, trains, p, d),
        all(route(k) < m for k in range(steps)),
        all(end(route(k)) == start(route(k + 1)) for k in range(steps)),
    )
    show(
        implies(
            n <= steps,
            d(start(route(0))) + total(n, lambda k: time(route(k)))
            <= d(start(route(n))) + p * total(n, lambda k: trains(route(k))),
        )
    )
    match n:
        case 0:
            no_time: total(0, lambda k: time(route(k))) == 0 = L.total_def_1
            no_trains: total(0, lambda k: trains(route(k))) == 0 = L.total_def_1
            nothing: p * total(0, lambda k: trains(route(k))) == p * 0 == 0 = by(no_trains, ring)
            if 0 <= steps:
                at_start: d(start(route(0))) + total(0, lambda k: time(route(k))) <= (
                    d(start(route(0))) + p * total(0, lambda k: trains(route(k)))
                ) = linarith(no_time, nothing)
        case Suc(j):
            before = along_a_route(j, m, start, end, time, trains, p, d, route, steps)
            if j + 1 <= steps:
                shorter: j <= steps = linarith
                so_far = before(shorter)
                inside: j < steps = linarith
                known: route(j) < m = valid(j)
                every: all(
                    d(start(c)) + time(c) <= d(end(c)) + p * trains(c) for c in range(m)
                ) = by(L.timetable_def, keeps)
                kept: d(start(route(j))) + time(route(j)) <= (
                    d(end(route(j))) + p * trains(route(j))
                ) = every(route(j))
                joined: end(route(j)) == start(route(j + 1)) = linked(j)
                moved: d(end(route(j))) == d(start(route(j + 1))) = by(joined, auto)
                longer: total(j + 1, lambda k: time(route(k))) == (
                    total(j, lambda k: time(route(k))) + time(route(j))
                ) = L.total_def_2
                more: total(j + 1, lambda k: trains(route(k))) == (
                    total(j, lambda k: trains(route(k))) + trains(route(j))
                ) = L.total_def_2
                scaled: p * total(j + 1, lambda k: trains(route(k))) == (
                    p * (total(j, lambda k: trains(route(k))) + trains(route(j)))
                ) == (
                    p * total(j, lambda k: trains(route(k))) + p * trains(route(j))
                ) = by(more, ring)
                one_further: d(start(route(0))) + total(j + 1, lambda k: time(route(k))) <= (
                    d(start(route(j + 1))) + p * total(j + 1, lambda k: trains(route(k)))
                ) = linarith(so_far, kept, moved, longer, scaled)


@theorem(theory="real")
def certificate_is_enough(
    m: nat, start: Fn[nat, nat], end: Fn[nat, nat], time: Fn[nat, real], trains: Fn[nat, real],
    period: real, departure: Fn[nat, real], cycle: Fn[nat, nat], n: nat,
):
    """A timetable, and a closed route that needs the whole period, prove the period smallest."""
    works, valid, linked, closed, positive, tight = given(
        timetable(m, start, end, time, trains, period, departure),
        all(cycle(k) < m for k in range(n)),
        all(end(cycle(k)) == start(cycle(k + 1)) for k in range(n)),
        cycle(n) == cycle(0),
        0 < total(n, lambda k: trains(cycle(k))),
        total(n, lambda k: time(cycle(k))) == period * total(n, lambda k: trains(cycle(k))),
    )
    show(smallest_period(m, start, end, time, trains, period))
    exists: any(timetable(m, start, end, time, trains, period, d) for d in type(time)) = by(
        witness=departure
    )
    for p in real:
        for d in type(time):
            if timetable(m, start, end, time, trains, p, d):
                whole: n <= n = auto
                around = along_a_route(n, m, start, end, time, trains, p, d, cycle, n)
                same: d(start(cycle(n))) == d(start(cycle(0))) = by(closed, auto)
                scaled: period * total(n, lambda k: trains(cycle(k))) <= (
                    p * total(n, lambda k: trains(cycle(k)))
                ) = linarith(around, same, tight)
                least: period <= p = by(nlinarith, scaled, positive)
    return by(L.smallest_period_def, auto)
