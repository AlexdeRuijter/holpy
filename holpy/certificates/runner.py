"""Run certificate scripts in HOL Light. Optional: needs OCaml and a HOL Light checkout.

Nothing in HolPy imports this module on its own, and it works in a checkout of the
repository only (the prelude is not part of the installed package). ``HOLLIGHT_DIR`` names a HOL Light
directory in which ``make`` has been run. All lines run in one HOL Light session, because
loading HOL Light takes most of a minute; each line is still proved and judged on its own.

With ``HOLLIGHT_NATIVE=1`` the lines run in natively compiled HOL Light instead of the OCaml
toplevel, which is much faster (:mod:`holpy.certificates.native`).
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path
from typing import Any

from holpy.certificates import canon, native

PRELUDE_PATH = Path(__file__).resolve().parents[2] / "certificates" / "hol_light" / "prelude.ml"

#: SHA-256 over the raw forms of HOL Light's three axioms (ETA_AX, SELECT_AX, INFINITY_AX),
#: one per line in the order ``axioms()`` gives them. A checkout with any other axiom list
#: is refused.
AXIOMS_SHA256 = "b1df8bc4d3f3e696cbeee1baa9d308ab962e25269f00fd4770d368fea69841f6"


#: the HOL Light commit every certificate is made with. Moving the pin is a change of its
#: own that re-runs every certificate.
PINNED_COMMIT = "18bf208633d206f69a63d7691630ed5ade0626fb"


#: HOL Light sessions certificates are made in, by the files each loads after ``hol.ml``.
#: ``core`` is HOL Light as ``make`` builds it; ``analysis`` adds the real analysis of the
#: Multivariate library, which takes about 15 minutes to load; ``gamma`` adds the gamma
#: function on top of that (complex analysis first, about 25 minutes in all). Loading files
#: defines constants and proves theorems but adds no axioms, which the axiom check of every
#: line confirms. The order is ``holpy.certificates.hol_light.CONTEXT_ORDER``.
CONTEXTS: dict[str, list[str]] = {
    "core": [],
    "analysis": ["Multivariate/realanalysis.ml"],
    "gamma": ["Multivariate/realanalysis.ml", "Multivariate/gamma.ml"],
}


class RunError(Exception):
    """HOL Light could not be run, or is not the HOL Light the certificates assume."""


def hol_light_dir() -> Path | None:
    d = os.environ.get("HOLLIGHT_DIR")
    return Path(d) if d and (Path(d) / "ocaml-hol").exists() else None


def tool_info(hol_dir: Path) -> dict[str, str]:
    """Commit of the checkout (refused if its sources are modified) and the OCaml version."""
    def out(*cmd: str) -> str:
        return subprocess.run(cmd, capture_output=True, text=True, check=True).stdout.strip()
    if out("git", "-C", str(hol_dir), "status", "--porcelain", "--untracked-files=no"):
        raise RunError("the HOL Light checkout has modified files")
    commit = out("git", "-C", str(hol_dir), "rev-parse", "HEAD")
    if commit != PINNED_COMMIT:
        raise RunError(f"HOL Light is at {commit}; certificates are pinned to {PINNED_COMMIT}")
    return {"name": "hol_light", "commit": commit,
            "ocaml": out("ocamlc", "-version"), "axioms_sha256": AXIOMS_SHA256}


def use_native() -> bool:
    """Whether ``HOLLIGHT_NATIVE`` asks for the natively compiled HOL Light."""
    return os.environ.get("HOLLIGHT_NATIVE", "") not in ("", "0")


def run_raw(lines: list[str], hol_dir: Path, *, timeout: int = 1800,
            context: str = "core") -> str:
    """Run certificate lines in one HOL Light session; what the session printed."""
    if use_native():
        return native.run_raw(lines, PRELUDE_PATH.read_text(encoding="utf-8"), hol_dir,
                              timeout=timeout, context=context, loads=CONTEXTS[context])
    loads = [f'needs "{f}";;' for f in CONTEXTS[context]]
    driver = "\n".join([*loads, f'#use "{PRELUDE_PATH}";;', *lines,
                        'Printf.printf "CERT-END\\n";;', ""])
    proc = subprocess.run([str(hol_dir / "ocaml-hol"), "-init", str(hol_dir / "hol.ml"),
                           "-I", str(hol_dir)], input=driver, capture_output=True, text=True,
                          timeout=timeout, cwd=hol_dir)
    return proc.stdout


def run(lines: list[str], hol_dir: Path, *, timeout: int = 1800,
        context: str = "core") -> dict[str, dict[str, Any]]:
    """Run certificate lines; ``{key: {"ok": bool, "raw": str, "seconds": float, "error": str}}``.

    A key without an entry produced no result line (for example, its statement did not parse).
    """
    return parse_output(run_raw(lines, hol_dir, timeout=timeout, context=context))


def parse_output(stdout: str) -> dict[str, dict[str, Any]]:
    """Read the ``CERT`` lines of a run. Raises :class:`RunError` if the run did not finish
    or did not start from HOL Light's own three axioms."""
    axioms: list[str] = []
    results: dict[str, dict[str, Any]] = {}
    ended = False
    for line in stdout.splitlines():
        at = line.find("CERT")
        if at < 0:
            continue
        parts = line[at:].split(" ", 4)
        if parts[0] == "CERT-AXIOM":
            axioms.append(line[at + len("CERT-AXIOM "):])
        elif parts[0] == "CERT-END":
            ended = True
        elif parts[0] == "CERT" and len(parts) >= 3:
            key = parts[1]
            if key in results:
                results[key] = {"ok": False, "error": "more than one result line"}
            elif parts[2] == "OK" and len(parts) == 5:
                results[key] = {"ok": True, "seconds": float(parts[3]), "raw": parts[4]}
            else:
                results[key] = {"ok": False, "error": " ".join(parts[3:])}
    if not ended:
        raise RunError("the HOL Light session did not reach its end")
    if canon.sha256_text("\n".join(axioms)) != AXIOMS_SHA256:
        raise RunError("HOL Light started with an unexpected list of axioms")
    return results


__all__ = ["AXIOMS_SHA256", "CONTEXTS", "PINNED_COMMIT", "RunError", "hol_light_dir", "parse_output", "run", "run_raw",
           "tool_info", "use_native"]
