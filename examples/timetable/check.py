"""Check a certificate with holpy: does the network really have this smallest period?

    python check.py network.json certificate.json [--keep proof.py] [--package proof.txt]

The network and the certificate become a proof file: definitions for the numbers, and a proof
in which ``certificate_is_enough`` (theory.py) leaves only arithmetic.  The kernel checks every
step.  A wrong certificate gives an error, never a wrong answer, so it does not matter which
program made it.  ``--keep`` saves the proof file, to read or to check again with
``python -m holpy.pyproof check``.  ``--package`` writes every step of the proof, for somebody
who does not have holpy; see receive.py.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

from holpy.pyproof import PyProofError, compile_module
from holpy.pyproof.module import CompiledModule, Verdict

from network import Network, natural, number, read_json, read_network

THEOREM = "period_is_smallest"

HEADER = '''"""{title}"""

from __future__ import annotations

from holpy.pyproof import L, by, compute, definition, show, theorem
from holpy.pyproof.library import nat, real

from theory import along_a_route, certificate_is_enough, smallest_period, timetable, total  # noqa: F401
'''

PROOF = '''
@theorem(theory="real")
def {theorem}():
    """The smallest period of the network is {period}."""
    show(smallest_period({m}, this_start, this_end, this_time, this_trains, {period_term}))
    kept: all(
        this_departure(this_start(c)) + this_time(c)
        <= this_departure(this_end(c)) + {period_term} * this_trains(c)
        for c in range({m})
    ) = compute
    works: timetable(
        {m}, this_start, this_end, this_time, this_trains, {period_term}, this_departure
    ) = by(L.timetable_def, kept)
    valid: all(this_cycle(k) < {m} for k in range({n})) = compute
    linked: all(this_end(this_cycle(k)) == this_start(this_cycle(k + 1)) for k in range({n})) = compute
    closed: this_cycle({n}) == this_cycle(0) = compute
    positive: 0 < total({n}, lambda k: this_trains(this_cycle(k))) = compute
    tight: total({n}, lambda k: this_time(this_cycle(k))) == (
        {period_term} * total({n}, lambda k: this_trains(this_cycle(k)))
    ) = compute
    return certificate_is_enough(works, valid, linked, closed, positive, tight)
'''


def real_term(x: Fraction) -> str:
    """An exact number as holpy writes it."""
    size = f"real({abs(x.numerator)})" + (f" / {x.denominator}" if x.denominator > 1 else "")
    return f"(-({size}))" if x < 0 else f"({size})"


def table(name: str, kind: str, doc: str, values: list[str]) -> str:
    """The definition of the function with these values at 0, 1, 2, ...

    The value is found by halving the range, so a long table is still quick to evaluate.
    """

    def choose(low: int, high: int) -> str:
        if high - low == 1:
            return values[low]
        middle = (low + high) // 2
        return f"IF(i < {middle}, {choose(low, middle)}, {choose(middle, high)})"

    return (
        f'\n@definition(theory="real")\ndef {name}(i: nat) -> {kind}:\n'
        f'    """{doc}"""\n    return {choose(0, len(values))}\n'
    )


def proof_file(network: Network, certificate: dict) -> str:
    """The text of the proof.  The statement comes from the network, except for the period."""
    period = number(certificate["period"], "the period")
    departures = certificate["departures"]
    times = [number(departures[e], f"the departure of {e!r}") for e in network.events]
    route = [natural(i, "a connection of the critical route") for i in certificate["critical route"]]
    if not route:
        raise ValueError("the critical route is empty")
    connections = network.connections
    names = "".join(f"# event {i}: {json.dumps(e)}\n" for i, e in enumerate(network.events))
    rows = "".join(
        f"# connection {i}: event {c.start} to event {c.end}, time {c.time}, trains {c.trains}\n"
        for i, c in enumerate(connections)
    )
    return "".join([
        HEADER.format(title="Written by check.py: the smallest period of one network."),
        "\n", names, rows,
        table(
            "this_start", "nat", "The event a connection starts from.",
            [str(c.start) for c in connections],
        ),
        table(
            "this_end", "nat", "The event that waits for it.",
            [str(c.end) for c in connections],
        ),
        table(
            "this_time", "real", "The time it takes.",
            [real_term(c.time) for c in connections],
        ),
        table(
            "this_trains", "real", "The number of trains on it.",
            [f"real({c.trains})" for c in connections],
        ),
        table(
            "this_departure", "real", "Certificate: when each event happens.",
            [real_term(t) for t in times],
        ),
        table(
            "this_cycle", "nat", "Certificate: the critical route.",
            [str(i) for i in route + route[:1]],
        ),
        PROOF.format(
            theorem=THEOREM, period=period, period_term=real_term(period),
            m=len(connections), n=len(route),
        ),
    ])


def check(network: Network, certificate: dict, keep: str | None = None,
          package: str | None = None) -> str:
    """The kernel's verdict on the certificate; an exception if it is not a proof.

    ``package`` is a file to write the proof to, with everything that it uses."""
    text = proof_file(network, certificate)
    with tempfile.TemporaryDirectory() as scratch:
        path = Path(keep) if keep else Path(scratch) / "timetable_proof.py"
        path.write_text(text, encoding="utf-8")
        spec = importlib.util.spec_from_file_location("timetable_proof", path)
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        compiled = compile_module(module)
        item = compiled[THEOREM]
        if item.status != "proved":
            raise PyProofError(item.error or "\n".join(gap.message for gap in item.result.gaps))
        verdict = whole_verdict(compiled)
        if package:
            compiled.save(scratch)
            write_package(Path(scratch), Path(package))
        with compiled.active():
            return f"{item.result.prop}\n{verdict.describe()}"


def whole_verdict(compiled: CompiledModule) -> Verdict:
    """The verdict on the theorem, with what the general theorems of theory.py rest on.

    ``check`` gives each theorem of a module a verdict of its own, which leaves out what it takes
    from the others.  The proof file imports no theorem that it does not need, so all count."""
    verdicts = compiled.check()
    own = verdicts.pop(THEOREM)
    rests = {d.name: d for d in own.inherited}
    for name, verdict in verdicts.items():
        for d in verdict.inherited:
            rests.setdefault(d.name, replace(d, via=name))
    return replace(own, inherited=tuple(rests.values()),
                   oracles=tuple(sorted({o for v in (own, *verdicts.values()) for o in v.oracles})),
                   macros=tuple(sorted({m for v in (own, *verdicts.values()) for m in v.macros})))


def write_package(scratch: Path, package: Path) -> None:
    """Export the proof that is stored in ``scratch``.  A new process does it, since this one may
    have loaded the theory of another network under the same name."""
    done = subprocess.run(
        [sys.executable, "-m", "holpy.replay", "export", f"timetable_proof.{THEOREM}",
         "--path", str(scratch), "-o", str(scratch / "export")],
        capture_output=True, text=True, check=False)
    if done.returncode:
        raise PyProofError(f"the proof cannot be exported: {done.stderr or done.stdout}")
    shutil.copyfile(scratch / "export" / "proof.txt", package)


def main() -> int:
    parser = argparse.ArgumentParser(description="Check the smallest period of a network.")
    parser.add_argument("network")
    parser.add_argument("certificate")
    parser.add_argument("--keep", metavar="FILE", help="save the proof file")
    parser.add_argument("--package", metavar="FILE",
                        help="write the proof for a receiver without holpy")
    args = parser.parse_args()
    try:
        print(check(read_network(args.network), read_json(args.certificate), args.keep,
                    args.package))
    except (PyProofError, ValueError, KeyError, TypeError) as problem:
        print(f"REJECTED: {type(problem).__name__}: {problem}")
        return 1
    print("ACCEPTED: the period is the smallest one")
    return 0


if __name__ == "__main__":
    sys.exit(main())
