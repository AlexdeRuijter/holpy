"""What a kernel-checked proof still rests on: library theorems that are not proved.

A proof with no gap, no oracle step and no trusted macro can cite a library theorem that
is itself stored without a proof, with a ``sorry``, or with an oracle step such as ``z3``.
The kernel accepts the citation, so the trust travels with it. This module lists those
theorems for a set of cited names, directly and through the stored proofs of the
theorems cited.

The list is computed from the theory files that are loaded: a theorem's own status from
its stored proof lines, and the theorems its proof depends on from the theorem names
that occur in those lines. A dependency that arises only when a macro inside a library
proof is expanded is not followed.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Iterable

from holpy.kernel import theory
from holpy.logic import basic
from holpy.pyproof.imports import import_of
from holpy.proofs import levels

#: theories whose axioms are the logic itself (inference rules); not listed
BASE_LOGIC = {"logic_base"}

_WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


@dataclass(frozen=True)
class Inherited:
    """A library theorem a proof rests on that the library does not fully prove.

    ``status`` is ``"no proof"`` (a bare statement), ``"axiom"`` (declared as an axiom
    outside the base logic), ``"gap"`` (its proof has a ``sorry``) or ``"oracle: z3"`` (its proof has that oracle step). ``source`` is set for a bare
    statement the library records as imported from another prover. ``via`` is ``"direct"`` when the
    checked proof cites it, otherwise the cited theorem whose stored proof leads to it.
    """
    name: str
    theory: str
    status: str
    via: str = "direct"
    #: where an unproved statement comes from (``holpy/library/meta/imports.json``), else empty;
    #: ``ref`` is its name there (empty unless the library establishes it), ``file`` the file
    source: str = ""
    ref: str = ""
    file: str = ""

    @property
    def oracle(self) -> bool:
        """Whether the theorem is backed by an oracle (as opposed to nothing at all)."""
        return self.status.startswith("oracle")

    def __str__(self) -> str:
        how = "cited" if self.via == "direct" else f"through {self.via}"
        what = f"{self.status} [import:{self.source}]" if self.source else self.status
        return f"{self.name} ({self.theory}): {what}, {how}"


def _status(item) -> str:
    if item.ty == "thm.ax":
        return "axiom"
    proof = getattr(item, "proof", None)
    if not proof:
        return "no proof"
    # the proof lines decide; a stored ``num_gaps`` count can be stale
    if any(line.get("rule") == "sorry" for line in proof):
        return "gap"
    found = sorted({rule for _, rule in levels.oracles(proof)})
    return "oracle: " + ", ".join(found) if found else "proved"


_index_cache: dict[tuple, dict] = {}


def _in_current_theory(name: str, thy_name: str, username: str) -> bool:
    """Whether the current theory has everything ``thy_name`` says before it states ``name``: its
    imports, and its own items up to there. Equal text means nothing if the constants in it
    are defined differently."""
    for nm in basic.get_import_order([thy_name], username):
        for item in basic.theory_cache[username][nm].get("content", ()):
            if nm == thy_name and item.name == name:
                return True
            for ext in item.get_extension() if item.error is None else ():
                if ext.is_theorem():
                    if not (theory.thy.has_theorem(ext.name)
                            and theory.thy.get_theorem(ext.name, svar=False) == ext.th):
                        return False
                elif ext.is_constant() and not theory.thy.has_term_sig(ext.name):
                    return False
                elif ext.is_tconst() and not theory.thy.has_type_sig(ext.name):
                    return False
    return True


def _current(name: str, found: list[tuple], username: str) -> tuple | None:
    """Of the theorems with this name in all theories read so far, the one that the current
    theory has. If that leaves several, the least trusted: no proof and no source comes first,
    a proof last."""
    same = found
    if theory.thy.has_theorem(name):
        prop = theory.thy.get_theorem(name, svar=False).prop
        same = [f for f in found if f[3] == prop]
    if len(same) > 1:
        same = [f for f in same if _in_current_theory(name, f[0], username)] or same
    return min(same, default=None, key=lambda f: 2 if f[1] == "proved" else
               1 if f[1] == "no proof" and import_of(f[0], name) else 0)


def theorem_index(username: str = "master") -> dict[str, list[tuple]]:
    """``{theorem: [(theory, status, names in its stored proof, statement)]}`` for the theories
    read so far; a name can be in several that do not import each other."""
    cache = basic.theory_cache.get(username, {})
    key = tuple(sorted((nm, len(c.get("content", ()))) for nm, c in cache.items()))
    if key in _index_cache:
        return _index_cache[key]
    raw: set[str] = set()
    found = []
    typedefs = []
    for nm, c in cache.items():
        for item in c.get("content", ()):
            if item.ty in ("thm", "thm.ax") and item.error is None:
                raw.add(item.name)
                found.append((item.name, nm, item))
            elif item.ty == "type.def" and item.error is None:
                typedefs.append((nm, item))
    index: dict[str, list[tuple]] = {}
    # the two axioms of a type definition are as good as the proof that the type is not empty
    for nm, item in typedefs:
        for ext in item.get_extension():
            if ext.is_theorem():
                index.setdefault(ext.name, []).append(
                    (nm, "proved", (item.witness,), ext.th.prop))
                raw.add(ext.name)
    for name, nm, item in found:
        proof = getattr(item, "proof", None) or []
        mentioned = sorted({w for line in proof for w in _WORD.findall(str(line.get("args", "")))
                            if w in raw and w != name})
        index.setdefault(name, []).append((nm, _status(item), tuple(mentioned), item.prop))
    _index_cache.clear()
    _index_cache[key] = index
    return index


def inherited_of(cited: Iterable[str], *, username: str = "master",
                 exclude: Iterable[str] = ()) -> tuple[Inherited, ...]:
    """The not fully proved library theorems reachable from the cited theorem names.

    Axioms (``thm.ax``) are listed, except those of the base logic (``logic_base``). ``exclude`` names
    theorems to leave out (the theorems of the module being checked, which carry their
    own verdicts). Directly cited theorems come first, then by name.
    """
    index = theorem_index(username)
    skip = set(exclude)
    found: dict[str, Inherited] = {}
    for root in sorted(set(cited)):
        seen, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name in seen or name not in index or name in skip:
                continue
            seen.add(name)
            entry = _current(name, index[name], username)
            if entry is None:
                # the current theory has another statement under this name
                found.setdefault(name, Inherited(name, "?", "no proof",
                                                 "direct" if name == root else root))
                continue
            thy_name, status, mentioned, _ = entry
            if status != "proved" and not (status == "axiom" and thy_name in BASE_LOGIC):
                via = "direct" if name == root else root
                if name not in found or (via == "direct" and found[name].via != "direct"):
                    rec = import_of(thy_name, name) if status == "no proof" else None
                    found[name] = Inherited(name, thy_name, status, via,
                                            *((rec["source"], rec.get("name", ""), rec.get("file", ""))
                                              if rec else ()))
            todo.extend(mentioned)
    return tuple(sorted(found.values(), key=lambda d: (d.via != "direct", d.name)))


__all__ = ["Inherited", "inherited_of", "theorem_index"]
