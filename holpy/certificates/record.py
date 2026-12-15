"""The certificates an install carries, and the recheck.

For every certified statement the library ships one hash: SHA-256 over the hash of the
statement as the kernel sees it and the hash of the raw HOL Light term that was proved.
:func:`recheck` recomputes it from the statement and the constant map as they are now; HOL
Light is not needed. A statement whose hash no longer matches is "stale"; one whose
constants rest on statements that are not verified is "incomplete". Only "verified" lets a
report say so.

A matching hash shows that nothing drifted since the run. It does not show that the run
happened: that comes from running the scripts again, which the repository does
(:mod:`holpy.certificates.build`; the scripts, the long records and the manifest live in
``certificates/hol_light`` of the repository, not in the installed package).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Callable

from holpy.certificates import canon, hol_light
from holpy.kernel import theory
from holpy.kernel.term import Term

CERTIFIED_PATH = hol_light.MAP_PATH.with_name("hol_light_certificates.json")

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


def certificate_hash(prop: Term, cmap: hol_light.ConstMap) -> str:
    """The one hash kept per certified statement: it binds the HolPy statement to the raw
    HOL Light term it is read as."""
    target = canon.sha256_text(hol_light.raw(hol_light.translate(prop, cmap)))
    return canon.sha256_text(canon.statement_hash(prop) + "\n" + target)


def load_certified(path: Path = CERTIFIED_PATH) -> dict[str, str]:
    """``{"theory.theorem": hash}`` as shipped; empty if the file is absent or in a hash
    format this version does not know."""
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {}
    return data["certified"] if data.get("hash_format") == canon.HASH_FORMAT else {}


def check_own(key: str, lookup: Lookup, certified: dict[str, str],
              cmap: hol_light.ConstMap) -> tuple[str, str, list[str]]:
    """``(status, reason, obligations)`` for ``key`` alone, without following its obligations."""
    if key not in certified:
        return "unverified", "no certificate", []
    prop = lookup(key)
    if prop is None:
        return "stale", "the statement no longer exists", []
    try:
        if certificate_hash(prop, cmap) != certified[key]:
            return "stale", "the statement, or how the constant map reads it, changed", []
    except hol_light.TranslationError as e:
        return "stale", str(e), []
    return "verified", "", cmap.obligations(prop)


def recheck(key: str, lookup: Lookup, certified: dict[str, str], cmap: hol_light.ConstMap,
            memo: dict[str, tuple[str, str, list[str]]] | None = None) -> tuple[str, str]:
    """``(status, reason)`` for one imported statement.

    ``status`` is ``"verified"``, ``"stale"`` (the statement, or how the map reads it, is
    not what was proved), ``"incomplete"`` (an obligation of one of its constants, direct
    or through other obligations, is not verified) or ``"unverified"`` (no certificate).
    ``memo`` keeps the per-statement results between calls of one report.
    """
    memo = {} if memo is None else memo

    def own(k: str) -> tuple[str, str, list[str]]:
        if k not in memo:
            memo[k] = check_own(k, lookup, certified, cmap)
        return memo[k]

    status, why, todo = own(key)
    if status != "verified":
        return status, why
    todo, seen = list(todo), {key}
    while todo:
        ob = todo.pop(0)
        if ob in seen:
            continue
        seen.add(ob)
        status, why, more = own(ob)
        if status != "verified":
            return "incomplete", f"obligation {ob}: {why}"
        todo.extend(more)
    return "verified", ""


__all__ = ["CERTIFIED_PATH", "certificate_hash", "check_own", "current_lookup",
           "library_lookup", "load_certified", "recheck"]
