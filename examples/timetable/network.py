"""Read a network from JSON, with exact numbers."""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


@dataclass(frozen=True)
class Connection:
    """``end`` may happen ``time`` after ``start``, ``trains`` periods later.

    On a line, ``trains`` is the number of trains under way on that stretch.
    """

    start: int
    end: int
    time: Fraction
    trains: int


@dataclass(frozen=True)
class Network:
    events: list[str]
    connections: list[Connection]


def read_json(path: str | Path) -> dict:
    """A JSON file in which 28.5 is read as 57/2 and not as a rounded float."""
    return json.loads(Path(path).read_text(encoding="utf-8"), parse_float=Fraction)


def natural(value: object, what: str) -> int:
    """``value`` if it is one of 0, 1, 2, ..."""
    if type(value) is not int or value < 0:
        raise ValueError(f"{what} must be a natural number, not {value!r}")
    return value


def number(value: object, what: str) -> Fraction:
    """An exact number from ``12``, ``28.5`` or ``"88/3"``."""
    if type(value) not in (int, str, Fraction):
        raise ValueError(f"{what} must be a number, not {value!r}")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError):
        raise ValueError(f"{what} must be a number, not {value!r}") from None


def read_network(path: str | Path) -> Network:
    """The network in a file; events are numbered in the order in which they appear."""
    index: dict[str, int] = {}
    connections = []
    for i, row in enumerate(read_json(path)["connections"]):
        start, end = (index.setdefault(str(row[key]), len(index)) for key in ("from", "to"))
        time = number(row["time"], f"the time of connection {i}")
        trains = natural(row["trains"], f"the trains of connection {i}")
        connections.append(Connection(start, end, time, trains))
    if not connections:
        raise ValueError("the network has no connections")
    return Network(list(index), connections)
