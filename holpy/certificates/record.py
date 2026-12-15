"""Certificate records, the recheck, and the release manifest.

A record says: HOL Light, at a named commit, proved the HOL Light reading of one HolPy
statement. It holds three hashes: of the statement as the kernel sees it, of the raw
HOL Light term that was proved, and of the script line that proved it.

:func:`recheck` recomputes the first two from the statement and the constant map as they are
now. HOL Light is not needed for that. A record whose statement or reading has changed is
"stale"; one whose constants rest on definitions without a valid record is "incomplete".
Only "verified" lets a report say so. Hashes show that nothing drifted since the run; they
do not show that the run happened. That comes from running the scripts again
(:mod:`holpy.certificates.runner`), which a release does.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Callable

from holpy.certificates import canon, hol_light
from holpy.kernel import theory
from holpy.kernel.term import Term

META = Path(__file__).resolve().parents[1] / "library" / "meta"
RECORDS_PATH = META / "hol_light" / "certificates.json"
SCRIPT_PATH = META / "hol_light" / "certificates.ml"
PRELUDE_PATH = META / "hol_light" / "prelude.ml"
MANIFEST_PATH = META / "hol_light" / "MANIFEST.json"

BRIDGES = ("exact", "curried", "derived")

#: looks up the kernel statement of ``theory.theorem``; ``None`` if there is no such theorem
Lookup = Callable[[str], "Term | None"]


def current_lookup(key: str) -> Term | None:
    """The statement of ``theory.theorem`` in the theory that is loaded now. Loads nothing."""
    name = key.split(".", 1)[1]
    if not theory.thy.has_theorem(name):
        return None
    return theory.thy.get_theorem(name, svar=False).prop


def library_lookup(key: str) -> Term | None:
    """The statement of ``theory.theorem`` in the bundled library. Loads the theory for the
    lookup and puts the theory that was current back afterwards."""
    from holpy.logic import basic
    before = theory.thy
    try:
        basic.load_theory(key.split(".", 1)[0])
        return current_lookup(key)
    except KeyError:
        return None
    finally:
        theory.thy = before


def make_record(key: str, prop: Term, cmap: hol_light.ConstMap, *, name: str, bridge: str,
                script_line: str, tool: dict[str, str], file: str = "") -> dict[str, Any]:
    """The record for a statement HOL Light has just proved with ``script_line``."""
    return {
        "source": "hol_light", "name": name, "file": file, "bridge": bridge,
        "hash_format": canon.HASH_FORMAT,
        "statement_sha256": canon.statement_hash(prop),
        "target_sha256": canon.sha256_text(hol_light.raw(hol_light.translate(prop, cmap))),
        "script_sha256": canon.sha256_text(script_line),
        "obligations": cmap.obligations(prop),
        "tool": tool, "result": "proved",
    }


def load_records(path: Path = RECORDS_PATH) -> dict[str, dict[str, Any]]:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {}


def check_own(key: str, lookup: Lookup, records: dict[str, dict[str, Any]],
              cmap: hol_light.ConstMap) -> tuple[str, str]:
    """``recheck`` for the record of ``key`` alone, without looking at its obligations."""
    rec = records.get(key)
    if rec is None:
        return "unverified", "no certificate"
    if rec.get("result") != "proved" or rec.get("hash_format") != canon.HASH_FORMAT:
        return "unverified", "certificate is not a proof in a known hash format"
    prop = lookup(key)
    if prop is None:
        return "stale", "the statement no longer exists"
    if canon.statement_hash(prop) != rec.get("statement_sha256"):
        return "stale", "the statement changed after it was certified"
    try:
        target = canon.sha256_text(hol_light.raw(hol_light.translate(prop, cmap)))
    except hol_light.TranslationError as e:
        return "stale", str(e)
    if target != rec.get("target_sha256"):
        return "stale", "the constant map reads the statement differently now"
    if cmap.obligations(prop) != sorted(rec.get("obligations", [])):
        return "stale", "the constant map lists different obligations now"
    return "verified", ""


def recheck(key: str, lookup: Lookup, records: dict[str, dict[str, Any]],
            cmap: hol_light.ConstMap,
            memo: dict[str, tuple[str, str]] | None = None) -> tuple[str, str]:
    """``(status, reason)`` for one imported statement.

    ``status`` is ``"verified"``, ``"stale"`` (the statement, or how the map reads it, is
    not what was proved), ``"incomplete"`` (an obligation of one of its constants, direct
    or through other obligations, is not verified) or ``"unverified"`` (no usable record).
    ``memo`` keeps the per-record results between calls of one report.
    """
    memo = {} if memo is None else memo

    def own(k: str) -> tuple[str, str]:
        if k not in memo:
            memo[k] = check_own(k, lookup, records, cmap)
        return memo[k]

    if own(key)[0] != "verified":
        return own(key)
    todo, seen = list(records[key]["obligations"]), {key}
    while todo:
        ob = todo.pop(0)
        if ob in seen:
            continue
        seen.add(ob)
        status, why = own(ob)
        if status != "verified":
            return "incomplete", f"obligation {ob}: {why}"
        todo.extend(records[ob]["obligations"])
    return "verified", ""


def _sha_file(path: Path) -> str:
    return canon.sha256_text(path.read_text(encoding="utf-8"))


def manifest(records: dict[str, dict[str, Any]] | None = None, *, script: Path = SCRIPT_PATH,
             prelude: Path = PRELUDE_PATH, map_path: Path = hol_light.MAP_PATH) -> dict[str, Any]:
    """Hashes of everything a certificate run consists of, and one hash over all of them."""
    records = load_records() if records is None else records
    lines = {}
    for line in script.read_text(encoding="utf-8").splitlines():
        if line.startswith('cert_run "'):
            lines[line.split('"')[1]] = canon.sha256_text(line)
    entries = {
        key: {"record": canon.sha256_text(json.dumps(rec, sort_keys=True, ensure_ascii=False)),
              "script": lines.get(key, ""),
              "pair": ""}
        for key, rec in sorted(records.items())
    }
    for e in entries.values():
        e["pair"] = canon.sha256_text(e["record"] + "\n" + e["script"])
    out = {"prelude": _sha_file(prelude), "map": _sha_file(map_path), "entries": entries}
    out["root"] = canon.sha256_text(json.dumps(out, sort_keys=True))
    return out


def check_manifest(stored: dict[str, Any], **kwargs: Any) -> list[str]:
    """What differs between a stored manifest and the files as they are; empty if nothing."""
    now = manifest(**kwargs)
    out = [f"{k} changed" for k in ("prelude", "map") if stored.get(k) != now[k]]
    for key in sorted(set(stored.get("entries", {})) | set(now["entries"])):
        a, b = stored.get("entries", {}).get(key), now["entries"].get(key)
        if a is None or b is None:
            out.append(f"{key}: {'not in the stored manifest' if a is None else 'record removed'}")
        elif a != b:
            out.append(f"{key}: " + ", ".join(f for f in ("record", "script") if a[f] != b[f]) + " changed")
        elif b["script"] != records_script_hash(kwargs.get("records"), key):
            out.append(f"{key}: the script line is not the one its record names")
    if not out and stored.get("root") != now["root"]:
        out.append("root hash differs")
    return out


def records_script_hash(records: dict[str, dict[str, Any]] | None, key: str) -> str:
    records = load_records() if records is None else records
    return records.get(key, {}).get("script_sha256", "")


__all__ = ["BRIDGES", "check_manifest", "check_own", "current_lookup", "library_lookup", "load_records", "make_record", "manifest", "recheck"]
