"""``by(mp_arith, facts...)``: the case-split decision procedure as a justification.

``mp_arith`` (:mod:`holpy.macros.mp_arith`) decides quantifier-free goals over a datatype
whose operations are defined by cases on its constructors, with real arithmetic at the
leaves: the extended reals of max-plus algebra are the case it was written for.  The step
is stored as one ``mp_arith_plan`` line holding the plan the search found, marked
``auto-generated``; the kernel replays and expands it.  It is not an oracle.

Which facts the procedure is given
----------------------------------
1. The cited facts alone.  If they suffice, the stored step rests on exactly what the
   author wrote.
2. Otherwise the facts in scope that the procedure can read and that speak about the
   same things: the hypotheses of the enclosing ``if`` / ``for`` / ``match`` blocks,
   the ``given`` facts and earlier steps, as long as they are quantifier-free and share a
   variable with the claim (directly, or through another such fact).  A fact the step
   turns out not to need is dropped again, so the stored step names the facts it uses,
   and they are listed in the theorem's ``uses`` like the premises the search proves.

A library can add facts of its own kind (the max-plus library adds the finiteness
invariants of the entries in the claim) by registering its own resolver that calls
:func:`resolve` with ``more``.
"""

from __future__ import annotations

import ast
from typing import Callable, Optional

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Term
from holpy.macros.mp_arith import shadow
from holpy.macros.mp_arith.macro import MpArithFailure, mp_arith_step, table_for_theory
from holpy.pyproof.errors import PyProofError
from holpy.pyproof.registries import register_resolver

#: Most scope facts tried one at a time for removal after a successful step (each try is
#: one more search); above this the step keeps every fact it was given.
MINIMISE_LIMIT = 8

More = Callable[[object, list, list, list], list]


def _names(t: Term, acc: set) -> set:
    """Free variables of ``t`` (by name)."""
    if t.is_comb():
        _names(t.fun, acc)
        _names(t.arg, acc)
    elif t.is_abs():
        _names(t.body, acc)
    elif t.is_var():
        acc.add(t.name)
    return acc


def readable(prop: Term) -> bool:
    """Whether ``mp_arith`` can take ``prop`` as a fact: no quantifier or λ below the top."""
    try:
        shadow.from_hol(prop, table_for_theory())
    except shadow.OutOfFragment:
        return False
    except Exception:  # a term the conversion does not expect: leave it out
        return False
    return not prop.is_forall()


def scope_facts(c: object, claim: Term, cited: list[ProofTerm], facts: list[ProofTerm]
                ) -> list[ProofTerm]:
    """The readable facts in scope connected to the claim or a cited fact by variables."""
    scope = list(getattr(c, "scope_facts", None) or []) + list(facts)
    have = {f.prop for f in cited}
    pool: list[ProofTerm] = []
    for f in scope:
        if f.prop not in have and readable(f.prop):
            have.add(f.prop)
            pool.append(f)
    want: set = set()
    for t in [claim] + [f.prop for f in cited]:
        _names(t, want)
    chosen: list[ProofTerm] = []
    grew = True
    while grew:  # a fact about u and v brings v in, and with it the facts about v
        grew = False
        for f in pool:
            if f in chosen:
                continue
            vs = _names(f.prop, set())
            if vs & want:
                chosen.append(f)
                want |= vs
                grew = True
    return [f for f in pool if f in chosen]  # in scope order


def _minimise(claim: Term, fixed: list[ProofTerm], extra: list[ProofTerm], pt: ProofTerm
              ) -> tuple[ProofTerm, list[ProofTerm]]:
    if len(extra) > MINIMISE_LIMIT:
        return pt, extra
    for f in list(extra):
        fewer = [g for g in extra if g is not f]
        try:
            pt, extra = mp_arith_step(claim, fixed + fewer), fewer
        except Exception:  # the fact is needed (or the smaller search fails otherwise)
            continue
    return pt, extra


def resolve(c: object, st: ast.Assert, claim: Term, cited: list[ProofTerm],
            facts: list[ProofTerm], more: Optional[More] = None) -> ProofTerm:
    """The ``mp_arith_plan`` step for ``claim``; see the module docstring for the facts.

    Parameters
    ----------
    more : callable, optional
        ``more(c, terms, scope, given)`` returns further facts for the terms of the claim
        and the cited facts; they are given to the procedure in both attempts.
    """
    cited = list(cited)
    fixed = list(cited)
    if more is not None:
        scope = list(getattr(c, "scope_facts", None) or facts)
        fixed += [f for f in more(c, [claim] + [f.prop for f in cited], scope, list(cited))
                  if f.prop not in {g.prop for g in fixed}]
    first: Optional[MpArithFailure] = None
    try:
        return mp_arith_step(claim, fixed)
    except MpArithFailure as err:
        first = err
    extra = scope_facts(c, claim, fixed, facts)
    if extra:
        try:
            pt = mp_arith_step(claim, fixed + extra)
        except MpArithFailure as err:
            first = err
        else:
            pt, extra = _minimise(claim, fixed, extra, pt)
            uses = getattr(c, "uses", None)
            if uses is not None and extra:
                uses.append(f"{claim} by mp_arith, also from the facts in scope "
                            + ", ".join(str(f.prop) for f in extra))
            return pt
    given = fixed + extra
    shown = "\n".join(f"    - {g.prop}" for g in given) or "    (none)"
    where = c.loc(st) if hasattr(c, "loc") else f"line {st.lineno}"  # type: ignore[attr-defined]
    raise PyProofError(
        f"{where}: cannot show `{ast.unparse(st.test)}`\n  {first}\n"
        f"  facts given to mp_arith (cited facts, then the facts in scope it can read):\n{shown}"
    ) from first


@register_resolver("mp_arith")
def _resolve_mp_arith(c: object, st: ast.Assert, claim: Term, cited: list[ProofTerm],
                      facts: list[ProofTerm]) -> ProofTerm:
    """``by(mp_arith, facts...)``: case split on constructors, real arithmetic at the leaves."""
    return resolve(c, st, claim, cited, facts)


__all__ = ["MINIMISE_LIMIT", "readable", "resolve", "scope_facts"]
