"""Size optimiser for compiled proofs.

The compiler builds proofs step by step and leaves some local redundancy behind: congruence
chains made of ``reflexive`` and ``combination`` for rewriting, reflexive links in
``transitive``, double ``symmetric``.  :func:`optimise` rebuilds a proof term bottom-up,
sharing identical subproofs and applying peephole rules that keep the proved sequent
unchanged.  The kernel still re-checks the result, so the pass is untrusted.

``ENABLED`` (or the :func:`disabled` context manager) switches the pass off, which is
useful when comparing against the raw compiler output.
"""

from __future__ import annotations

from contextlib import contextmanager
from typing import Iterator

from holpy.kernel import theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.thm import primitive_deriv

ENABLED = True
#: Expand theorem applications that need beta-normalising (fewer kernel steps, more stored
#: lines). Off: only sharing and peepholes (stored lines as the compiler wrote them, fewer).
INLINE = False
#: Replace congruence trees and ``theorem``+``substitution``+``implies_elim`` runs by the
#: library's macros (``rewrite_fact_with_prev``, ``apply_theorem_for``): fewer stored lines.
FUSE = True
#: Derive lines by the macros of :mod:`.compress` where that leaves fewer of them.
COMPRESS = True

#: Named objectives: the stored proof as small as possible (default), the kernel's step
#: count as small as possible, or the compiler's output as it is.
OBJECTIVES = {"stored": dict(ENABLED=True, INLINE=False, FUSE=True, COMPRESS=True),
              "kernel": dict(ENABLED=True, INLINE=True, FUSE=False, COMPRESS=False),
              "peephole": dict(ENABLED=True, INLINE=False, FUSE=False, COMPRESS=False),
              "off": dict(ENABLED=False, INLINE=False, FUSE=False, COMPRESS=False)}


@contextmanager
def objective(name: str) -> Iterator[None]:
    """Compile for ``name`` (``"stored"``, ``"kernel"``, ``"peephole"``, ``"off"``) inside
    the ``with`` block. ``set_objective`` changes it for good."""
    g = globals()
    old = {k: g[k] for k in ("ENABLED", "INLINE", "FUSE", "COMPRESS")}
    set_objective(name)
    try:
        yield
    finally:
        g.update(old)


def set_objective(name: str) -> None:
    if name not in OBJECTIVES:
        raise ValueError(f"unknown objective {name!r}; one of {', '.join(OBJECTIVES)}")
    globals().update(OBJECTIVES[name])


@contextmanager
def inlining(on: bool) -> Iterator[None]:
    """Switch the inlining of beta-normalising applications inside the ``with`` block."""
    global INLINE
    old, INLINE = INLINE, on
    try:
        yield
    finally:
        INLINE = old


@contextmanager
def disabled() -> Iterator[None]:
    """Compile without the optimising pass inside the ``with`` block."""
    global ENABLED
    old, ENABLED = ENABLED, False
    try:
        yield
    finally:
        ENABLED = old


@contextmanager
def enabled() -> Iterator[None]:
    """Compile with the optimising pass inside the ``with`` block."""
    global ENABLED
    old, ENABLED = ENABLED, True
    try:
        yield
    finally:
        ENABLED = old


def _is_refl(pt: ProofTerm) -> bool:
    return pt.rule == "reflexive"


def _peephole(rule: str, args, prevs: list[ProofTerm], th) -> ProofTerm | None:
    """A smaller proof of the same sequent, or None."""
    if rule == "combination" and _is_refl(prevs[0]) and _is_refl(prevs[1]):
        return ProofTerm.reflexive(th.concl.lhs)
    if rule == "transitive":
        if _is_refl(prevs[0]) and prevs[1].th == th:
            return prevs[1]
        if _is_refl(prevs[1]) and prevs[0].th == th:
            return prevs[0]
    if rule == "symmetric":
        if _is_refl(prevs[0]):
            return prevs[0]
        if prevs[0].rule == "symmetric" and prevs[0].prevs[0].th == th:
            return prevs[0].prevs[0]
    if rule == "equal_elim" and _is_refl(prevs[0]) and prevs[1].th == th:
        return prevs[1]
    if rule == "forall_elim" and prevs[0].rule == "forall_intr" \
            and prevs[0].prevs[0].th == th:
        return prevs[0].prevs[0]
    if rule == "implies_elim" and prevs[0].rule == "implies_intr" \
            and prevs[0].prevs[0].th == th and prevs[1].th.prop == prevs[0].args \
            and not prevs[1].th.hyps:
        return prevs[0].prevs[0]
    return None


def _congruence_leaves(e: ProofTerm, flip: bool = False) -> list[ProofTerm] | None:
    """The equations a congruence tree ``e`` (``combination``/``reflexive``/``symmetric``)
    is built from, each oriented from the left side of ``e`` towards its right (``flip``
    reverses). None if some leaf cannot be oriented."""
    if e.rule == "reflexive":
        return []
    if e.rule == "combination":
        a, b = _congruence_leaves(e.prevs[0], flip), _congruence_leaves(e.prevs[1], flip)
        return None if a is None or b is None else a + b
    if e.rule == "symmetric" and e.prevs[0].rule in ("combination", "reflexive", "symmetric"):
        return _congruence_leaves(e.prevs[0], not flip)
    if not flip:
        return [e]
    return [e.prevs[0]] if e.rule == "symmetric" else [ProofTerm.symmetric(e)]


def _fuse_rewrite(prevs: list[ProofTerm], th) -> ProofTerm | None:
    """``equal_elim(E, F)`` with ``E`` a congruence tree over equations: rewrite ``F`` with
    the equations by ``rewrite_fact_with_prev``, one macro line each."""
    eq, fact = prevs
    if eq.rule not in ("combination", "symmetric"):
        return None
    eqs = _congruence_leaves(eq)
    if not eqs or len(eqs) > 3:
        return None
    uniq: list[ProofTerm] = []
    for q in eqs:
        if not any(q.th == u.th for u in uniq):
            uniq.append(q)
    cur = fact
    try:
        for q in uniq:
            cur = ProofTerm("rewrite_fact_with_prev", None, [q, cur])
    except Exception:
        return None
    return cur if cur.th == th else None


def _fuse_apply(p: ProofTerm, prevs: list[ProofTerm]) -> ProofTerm | None:
    """``implies_elim``s over ``substitution`` of a theorem (or the bare substitution):
    ``apply_theorem_for`` with the instantiation as its argument."""
    if p.rule == "implies_elim" and prevs[0].rule == "apply_theorem_for":
        try:  # one more premise for an application that is already one macro line
            out = ProofTerm("apply_theorem_for", prevs[0].args, prevs[0].prevs + [prevs[1]])
        except Exception:
            return None
        return out if out.th == p.th else None
    root, premises = p, []
    while root.rule == "implies_elim":
        premises.insert(0, root.prevs[1])
        root = root.prevs[0]
    if root.rule != "substitution" or root.prevs[0].rule != "theorem":
        return None
    name = root.prevs[0].args
    try:
        out = ProofTerm("apply_theorem_for", (name, root.args), premises)
    except Exception:
        return None
    return out if out.th == p.th else None


_THEOREM_MACROS = ("apply_theorem", "apply_theorem_for")


def _has_beta(pt: ProofTerm, stop: set[int]) -> bool:
    """Does the expansion ``pt`` normalise beta redexes (its inputs ``stop`` excluded)?"""
    seen: set[int] = set()
    todo = [pt]
    while todo:
        q = todo.pop()
        if id(q) in stop or id(q) in seen:
            continue
        seen.add(id(q))
        if q.rule == "beta_conv":
            return True
        todo.extend(q.prevs)
    return False


def optimise(pt: ProofTerm) -> ProofTerm:
    """Rebuild ``pt`` with identical sub-proofs shared and redundant steps removed.

    The result proves the same sequent; gaps (``sorry`` nodes) and macros are kept as
    they are (a macro's sequent is reused, not recomputed).
    """
    by_node: dict[int, ProofTerm] = {}
    by_th: dict[object, ProofTerm] = {}
    keep: list[ProofTerm] = []  # keeps ids stable

    def _inline(p: ProofTerm, prevs: list[ProofTerm]) -> ProofTerm | None:
        """Expand a theorem application whose instance needs beta-normalising, so that
        the congruence proof of the normalisation can lose its reflexive parts."""
        try:
            e = theory.get_macro(p.rule).get_proof_term(p.args, prevs)
        except Exception:
            return None
        stop = {id(q) for q in prevs}
        if not _has_beta(e, stop):
            return None
        for q in prevs:
            by_node[id(q)] = q
        return rec(e)

    def rec(p: ProofTerm) -> ProofTerm:
        key = id(p)
        if key in by_node:
            return by_node[key]
        keep.append(p)
        if p.rule in ("atom", "sorry", "variable", "theorem") or not p.prevs:
            out = p
        else:
            prevs = [rec(q) for q in p.prevs]
            out = _peephole(p.rule, p.args, prevs, p.th)
            if out is None and FUSE and p.rule == "equal_elim":
                out = _fuse_rewrite(prevs, p.th)
            if out is None and FUSE and p.rule in ("implies_elim", "substitution"):
                out = _fuse_apply(ProofTerm(p.rule, p.args, prevs) if not all(
                    a is b for a, b in zip(prevs, p.prevs)) else p, prevs)
            if out is None and INLINE and p.rule in _THEOREM_MACROS:
                out = _inline(p, prevs)
            if out is None:
                if all(a is b for a, b in zip(prevs, p.prevs)):
                    out = p
                elif p.rule in primitive_deriv:
                    out = ProofTerm(p.rule, p.args, prevs)
                else:
                    out = ProofTerm(p.rule, p.args, prevs, th=p.th)
        if out.th != p.th:  # never trade the sequent
            out = p
        shared = by_th.get(out.th)
        if shared is not None and not (shared.gaps and not out.gaps):
            out = shared
        else:
            by_th[out.th] = out
        by_node[key] = out
        return out

    out = rec(pt)
    if COMPRESS:
        from holpy.pyproof.compress import compress
        out = compress(out)
    return out
