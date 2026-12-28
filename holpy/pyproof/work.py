"""A limit on the work of ``by(auto)``, counted in steps rather than seconds.

A solver that searches calls :func:`spend` where its work happens, with a number of steps about
proportional to the time it takes. The count depends only on the claim and the facts, so a proof
that compiles on one machine compiles on every other. A solver may use :data:`SOLVER_STEPS`
steps, and one ``by(auto)`` step :data:`AUTO_STEPS` together. Outside :func:`limited`, as in
``by(linarith, h)``, nothing is counted.
"""

from __future__ import annotations

from contextlib import contextmanager
from typing import Iterator

from holpy.kernel.term import Term

#: Most steps of one solver in one attempt, and of all attempts of one ``by(auto)`` step: some
#: ten seconds. The largest successful search seen in a large set of proofs took 620,000.
SOLVER_STEPS = 1_500_000
AUTO_STEPS = 3_000_000

#: Steps of one call of a linear arithmetic macro, besides the sizes of its facts.
LINEAR_CALL = 1_000
#: Steps of trying any solver.
SOLVER_CALL = 100


class WorkLimit(Exception):
    """The steps of the innermost :func:`limited` are used up."""


class _Budget:
    def __init__(self, steps: int) -> None:
        self.steps, self.used = steps, 0


_budgets: list[_Budget] = []


def spend(n: int) -> None:
    """Count ``n`` steps; raises :class:`WorkLimit` once a limit is reached, and again at every
    later call, so that a solver that catches it does not go on."""
    for b in _budgets:
        b.used += n
    for b in _budgets:
        if b.used > b.steps:
            raise WorkLimit(f"stopped at the work limit of {b.steps:,} steps")


def spend_on(facts: list, call: int = 0) -> None:
    """:func:`spend` the sizes of the propositions of ``facts``, and ``call``."""
    if _budgets:
        spend(call + sum(size(f.prop) for f in facts))


def size(t: Term) -> int:
    """The number of nodes of ``t``."""
    n, stack = 0, [t]
    while stack:
        u = stack.pop()
        n += 1
        if u.is_comb():
            stack += (u.fun, u.arg)
        elif u.is_abs():
            stack.append(u.body)
    return n


@contextmanager
def limited(steps: int) -> Iterator[_Budget]:
    """Count the steps inside the ``with`` block, at most ``steps``."""
    b = _Budget(steps)
    _budgets.append(b)
    try:
        yield b
    finally:
        _budgets.pop()
