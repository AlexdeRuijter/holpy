"""What automation cites: the library theorems a step's kernel proof uses, by tactic.

A ``by(linarith)`` or ``by(auto)`` step closes its claim with a proof term built by a
resolver, often through kernel macros (``real_linarith``, ``semiring_norm``, ...) that the
checker expands. The theorems those expansions cite do not appear in the source. This
module walks a proof term, expanding every macro, and lists each cited theorem under the
tactic that chose it:

* a theorem cited directly by the step's proof term belongs to the resolver (``by(head)``);
* a theorem cited inside a macro's expansion belongs to that macro, unless the macro's
  arguments name it (``apply_theorem``, ``rewrite_goal``, ...): then whoever built the
  macro step chose it.

Each tactic declares its *basis*, the library theorems it may cite, next to its code with
:func:`declare_basis`, each pinned to the theory that stores it. :func:`steps_report`
compares what a step cites with the basis of each tactic involved; nothing is refused,
the result is reported (``automation`` in the theory JSON and the report).
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Iterable

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm, primitive_deriv

#: tactic -> {theorem name: home theory}
BASIS: dict[str, dict[str, str]] = {}

_WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def declare_basis(tactic: str, home: str, names: Iterable[str]) -> None:
    """Declare that ``tactic`` (a resolver head such as ``linarith`` or a macro name such
    as ``real_linarith``) may cite the theorems ``names`` stored in theory ``home``."""
    entry = BASIS.setdefault(tactic, {})
    for n in names:
        entry[n] = home


def cites_by_tactic(pt: ProofTerm, owner: str) -> dict[str, set[str]]:
    """Library theorems the kernel proof of ``pt`` cites, by the tactic that chose each
    (see the module docstring). Macros are expanded; ``pt`` is not changed."""
    out: dict[str, set[str]] = {}
    seen: set[int] = set()
    kept: list[ProofTerm] = []  # expansions: `seen` holds ids, which a freed object gives up
    stack: list[tuple[str, set[str]]] = [(owner, set())]  # (owner, words in its args)

    def attribute(name: str) -> str:
        i = len(stack) - 1
        while i > 0 and name in stack[i][1]:
            i -= 1  # the macro's arguments name it: its caller chose it
        return stack[i][0]

    # An explicit work list, since a proof can be deeper than Python's recursion limit:
    # (node, False) visits the premises first, (node, True) the node, None ends an expansion.
    todo: list[tuple[ProofTerm, bool] | None] = [(pt, False)]
    while todo:
        job = todo.pop()
        if job is None:
            stack.pop()
            continue
        node, premises_done = job
        if not premises_done:
            if id(node) not in seen:
                seen.add(id(node))
                todo.append((node, True))
                todo.extend((prev, False) for prev in reversed(node.prevs))
            continue
        rule = node.rule
        if rule == "theorem":
            m = _WORD.search(str(node.args))
            name = m.group() if m else str(node.args)
            out.setdefault(attribute(name), set()).add(name)
        elif rule not in primitive_deriv and rule not in ("sorry", "variable", "atom"):
            try:
                expanded = theory.get_macro(rule).get_proof_term(node.args, node.prevs)
            except Exception:  # an oracle or a macro without expansion: nothing cited
                continue
            kept.append(expanded)
            stack.append((rule, set(_WORD.findall(str(node.args)))))
            todo += [None, (expanded, False)]
    return out


def basis_of(tactic: str) -> dict[str, str] | None:
    """The declared basis of ``tactic``: a resolver's from :func:`declare_basis`, a
    macro's from its class attribute ``basis`` (``{home theory: names}``)."""
    if tactic in BASIS:
        return BASIS[tactic]
    try:
        declared = getattr(theory.get_macro(tactic), "basis", None)
    except Exception:
        return None
    if declared is None:
        return None
    return {n: home for home, names in declared.items() for n in names}


@dataclass
class StepCites:
    """What one automated step cites that the proof does not name."""
    line: int
    tactic: str
    #: tactic or macro -> theorems it cited (not named in the proof)
    cites: dict[str, list[str]] = field(default_factory=dict)
    #: (tactic or macro, theorem) cited outside that tactic's declared basis
    outside: list[tuple[str, str]] = field(default_factory=list)

    def as_json(self) -> dict[str, Any]:
        out: dict[str, Any] = {"line": self.line, "tactic": self.tactic,
                               "cites": {k: v for k, v in sorted(self.cites.items())}}
        if self.outside:
            out["outside_basis"] = [f"{t}: {n}" for t, n in self.outside]
        return out


_PINNED: dict[tuple[str, str, int], bool] = {}


def pinned(name: str, home: str) -> bool:
    """True when the theorem ``name`` in the current theory is the one theory ``home``
    stores (same statement), not a theorem of the same name from another theory."""
    from holpy.logic import basic
    key = (name, home, id(theory.thy))
    if key not in _PINNED:
        try:
            ours = theory.thy.get_theorem(name).prop
            cache = basic.load_theory_cache(home)
            theirs = next(e.th.prop for it in cache["content"] if it.error is None
                          for e in it.get_extension() if e.is_theorem() and e.name == name)
            _PINNED[key] = ours == theirs or ours == theirs.convert_svar()
        except Exception:
            _PINNED[key] = False
    return _PINNED[key]


def step_cites(line: int, tactic: str, pt: ProofTerm, named: set[str],
               got: dict[str, set[str]] | None = None) -> StepCites | None:
    """The report for one automated step; ``None`` when it cites nothing unnamed. ``got`` is
    its :func:`cites_by_tactic`, if the caller has it."""
    if got is None:
        got = cites_by_tactic(pt, tactic)
    cites = {t: sorted(ns - named) for t, ns in got.items() if ns - named}
    if not cites:
        return None
    res = StepCites(line, tactic, cites)
    for t, ns in cites.items():
        basis = basis_of(t)
        open_basis = getattr(theory.get_macro(t), "in_basis", None) if theory.has_macro(t) else None
        for n in ns:
            if open_basis is not None and open_basis(n):
                continue
            if basis is None or n not in basis:
                res.outside.append((t, n))
            elif not pinned(n, basis[n]):  # same name, another theory's theorem
                res.outside.append((t, f"{n} (not the one of {basis[n]})"))
    return res


def stored_cites(thy_name: str, *, username: str = "master") -> dict[str, list[StepCites]]:
    """For each stored proof of theory ``thy_name`` that has macro steps: what each macro
    step cites when expanded (as the checker expands it), by macro, and what falls outside
    the macro's declared basis. A stored proof keeps the macro step, not its expansion, so
    this is the list the checker sees, which a compile-time list may not match."""
    from holpy.kernel.proof import ItemID
    from holpy.kernel.thm import Thm
    from holpy.logic import basic, context
    from holpy.server import server
    basic.load_theory(thy_name, username=username)
    cache = basic.load_theory_cache(thy_name, username)
    data = basic.load_json_data(thy_name, username)
    out: dict[str, list[StepCites]] = {}
    for raw, item in zip(data["content"], cache["content"]):
        lines = raw.get("proof")
        if raw.get("ty") != "thm" or not lines or not any(
                theory.has_macro(ln.get("rule", "")) for ln in lines):
            continue
        try:
            with context.fresh_context(vars=raw.get("vars", {})):
                basic.load_theory(thy_name, limit=(item.ty, item.name), username=username)
                state = server.parse_proof(lines, check=False)
                theory.check_proof(state.prf, check_level=100)
                ths: dict[Any, Thm] = {}
                found: list[StepCites] = []

                def walk(prf: Any) -> None:
                    for seq in prf.items:
                        ths[str(seq.id)] = seq.th
                        if seq.rule not in primitive_deriv and theory.has_macro(seq.rule):
                            prevs = [ProofTerm.sorry(ths[str(ItemID(p))]) for p in seq.prevs]
                            got = step_cites(int(str(seq.id).split(".")[0]), seq.rule,
                                             ProofTerm(seq.rule, seq.args, prevs),
                                             set(_WORD.findall(str(seq.args))))
                            if got is not None:
                                found.append(got)
                        if seq.subproof:
                            walk(seq.subproof)
                walk(state.prf)
        except Exception as err:  # a proof the checker itself rejects is reported elsewhere
            found = [StepCites(0, "error", {"error": [type(err).__name__]})]
        if found:
            out[raw["name"]] = found
    basic.load_theory(thy_name, username=username)
    return out
