"""Report what the macro steps of stored proofs cite when the checker expands them.

    python scripts/report_automation.py real limits [--outside]

For each theory: per macro, the library theorems its expansions cite that the stored step
does not name, and those outside the macro's declared basis (``holpy.pyproof.basis``).
A stored proof keeps the macro step, not its expansion, so this is what the checker sees.
Report only: nothing is refused. Exit status 1 with ``--strict`` when any citation is
outside a basis.
"""

from __future__ import annotations

import argparse
import collections
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from holpy.pyproof import basis  # noqa: E402
import holpy.pyproof  # noqa: E402,F401  (registers the resolvers' bases and the macros)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("theories", nargs="+")
    ap.add_argument("--strict", action="store_true",
                    help="exit 1 when a citation is outside its tactic's basis")
    args = ap.parse_args()
    outside_total = 0
    for thy in args.theories:
        found = basis.stored_cites(thy)
        by_macro: dict[str, set[str]] = collections.defaultdict(set)
        outside: dict[str, set[str]] = collections.defaultdict(set)
        unread = [n for n, steps in found.items() if any(s.tactic == "error" for s in steps)]
        for steps in found.values():
            for s in steps:
                if s.tactic == "error":
                    continue
                for t, ns in s.cites.items():
                    by_macro[t] |= set(ns)
                for t, n in s.outside:
                    outside[t].add(n)
        print(f"{thy}: {len(found) - len(unread)} proofs whose macro steps cite unnamed theorems"
              + (f"; not re-read: {', '.join(unread)}" if unread else ""))
        for t in sorted(by_macro):
            line = f"  {t}: cites {len(by_macro[t])}"
            if outside[t]:
                line += f"; outside basis: {', '.join(sorted(outside[t]))}"
            print(line)
        outside_total += sum(len(v) for v in outside.values())
    return 1 if args.strict and outside_total else 0


if __name__ == "__main__":
    raise SystemExit(main())
