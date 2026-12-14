#!/usr/bin/env python
"""Write kernel-checked proofs for a few library theorems that had none.

``mp_arith`` and ``real_linarith`` cite these theorems of ``logic`` and ``real``.  They
were stored without a proof, with a ``sorry``, or with a ``z3`` step.  This script proves
each of them from theorems that precede it in its theory file, checks the exported proof
exactly as the library loader will (re-parsed, ``no_gaps=True``, no macro evaluated on
trust) and stores it in the JSON.

The real lemmas about ``max`` and ``min`` are reduced to the order facts of ``real``
(``real_le_refl``, ``real_le_total``, ``real_le_trans``, ``real_lte_antisym``); those stay
as they are in ``real.json``.

Usage, from the repository root::

    python scripts/prove_library_gaps.py [--check]

``--check`` builds and checks every proof but leaves the files untouched.
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from pathlib import Path
from typing import Callable, Dict

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from holpy._paths import library_dir  # noqa: E402
from holpy.kernel import theory  # noqa: E402
from holpy.kernel.proofterm import ProofTerm  # noqa: E402
from holpy.kernel.report import ProofReport  # noqa: E402
from holpy.kernel.term import Not, Term, false  # noqa: E402
from holpy.logic import basic, context  # noqa: E402
from holpy.logic.conv import rewr_conv, top_conv  # noqa: E402
from holpy.logic.logic import apply_theorem  # noqa: E402
from holpy.server import items, server  # noqa: E402
from holpy.syntax import parser, printer  # noqa: E402
from holpy.syntax.settings import global_setting  # noqa: E402


def T(s: str) -> Term:
    """Parse a term in the current context."""
    return parser.parse_term(s)


def imp(A: Term, f: Callable[[ProofTerm], ProofTerm]) -> ProofTerm:
    """``A ⟶ C`` from a function that proves ``C`` given ``A``."""
    return f(ProofTerm.assume(A)).implies_intr(A)


def iff(P: Term, Q: Term, fwd, bwd) -> ProofTerm:
    """``P ⟷ Q`` from proofs of the two directions."""
    return apply_theorem("iffI", imp(P, fwd), imp(Q, bwd))


def cases(P: Term, C: Term, pos, neg) -> ProofTerm:
    """``C`` by cases on ``P`` (``classical`` and ``disjE``)."""
    em = apply_theorem("classical", inst=_inst(A=P))
    return apply_theorem("disjE", em, imp(P, pos), imp(Not(P), neg), concl=C)


def disj_elim(pt: ProofTerm, C: Term, left, right) -> ProofTerm:
    """``C`` from ``A ∨ B`` and the two branches."""
    A, B = pt.prop.arg1, pt.prop.arg
    return apply_theorem("disjE", pt, imp(A, left), imp(B, right), concl=C)


def neg_intro(A: Term, f) -> ProofTerm:
    """``¬A`` from a function that derives ``false`` given ``A``."""
    return apply_theorem("negI", imp(A, f))


def absurd(pt_not: ProofTerm, pt: ProofTerm, C: Term) -> ProofTerm:
    """``C`` from ``¬A`` and ``A``."""
    return apply_theorem("falseE", apply_theorem("negE", pt_not, pt), concl=C)


def _inst(**kw: Term):
    from holpy.kernel.term import Inst

    return Inst(**kw)


def by_rewriting(goal: Term, cvs: list, prove) -> ProofTerm:
    """Prove ``goal`` by rewriting it with ``cvs`` and proving the result."""
    eq = ProofTerm.reflexive(goal)
    for cv in cvs:
        eq = eq.transitive(cv.get_proof_term(eq.prop.rhs))
    return eq.symmetric().equal_elim(prove(eq.prop.rhs))


# --- logic -------------------------------------------------------------------------


def conj_true_left() -> ProofTerm:
    P = T("P")
    return iff(T("true ∧ P"), P, lambda h: apply_theorem("conjD2", h), lambda h: apply_theorem("conjI", apply_theorem("trueI"), h))


def conj_true_right() -> ProofTerm:
    P = T("P")
    return iff(T("P ∧ true"), P, lambda h: apply_theorem("conjD1", h), lambda h: apply_theorem("conjI", h, apply_theorem("trueI")))


def disj_true_left() -> ProofTerm:
    return iff(
        T("true ∨ P"),
        T("true"),
        lambda h: apply_theorem("trueI"),
        lambda h: apply_theorem("disjI1", h, concl=T("true ∨ P")),
    )


def imp_disj_eq() -> ProofTerm:
    return apply_theorem("disj_conv_imp", inst=_inst(A=T("A"), B=T("B"))).symmetric()


def de_morgan_thm1() -> ProofTerm:
    A, B, AB, C = T("A"), T("B"), T("A ∧ B"), T("¬A ∨ ¬B")

    def fwd(h):
        return cases(
            A,
            C,
            lambda a: cases(
                B,
                C,
                lambda b: absurd(h, apply_theorem("conjI", a, b), C),
                lambda nb: apply_theorem("disjI2", nb, concl=C),
            ),
            lambda na: apply_theorem("disjI1", na, concl=C),
        )

    def bwd(h):
        return neg_intro(
            AB,
            lambda ab: disj_elim(
                h,
                false,
                lambda na: apply_theorem("negE", na, apply_theorem("conjD1", ab)),
                lambda nb: apply_theorem("negE", nb, apply_theorem("conjD2", ab)),
            ),
        )

    return iff(Not(AB), C, fwd, bwd)


def de_morgan_thm2() -> ProofTerm:
    A, B, AB = T("A"), T("B"), T("A ∨ B")

    def fwd(h):
        na = neg_intro(A, lambda a: apply_theorem("negE", h, apply_theorem("disjI1", a, concl=AB)))
        nb = neg_intro(B, lambda b: apply_theorem("negE", h, apply_theorem("disjI2", b, concl=AB)))
        return apply_theorem("conjI", na, nb)

    def bwd(h):
        return neg_intro(
            AB,
            lambda ab: disj_elim(
                ab,
                false,
                lambda a: apply_theorem("negE", apply_theorem("conjD1", h), a),
                lambda b: apply_theorem("negE", apply_theorem("conjD2", h), b),
            ),
        )

    return iff(Not(AB), T("¬A ∧ ¬B"), fwd, bwd)


# --- real: max and min ---------------------------------------------------------------


def _unfold(name: str, cond: ProofTerm) -> list:
    """Conversions that unfold ``max``/``min`` and decide the ``if`` with ``cond``."""
    rule = "if_not_P" if cond.prop.is_not() else "if_P"
    return [top_conv(rewr_conv(name + "_def")), top_conv(rewr_conv(rule, conds=[cond]))]


def _le_total(a: str, b: str) -> ProofTerm:
    return apply_theorem("real_le_total", inst=_inst(x=T(a), y=T(b)))


def _yx_of_not_xy(nxy: ProofTerm) -> ProofTerm:
    """``y ≤ x`` from ``¬(x ≤ y)``."""
    goal = T("y ≤ x")
    return disj_elim(_le_total("x", "y"), goal, lambda xy: absurd(nxy, xy, goal), lambda yx: yx)


def _trans(p: ProofTerm, q: ProofTerm) -> ProofTerm:
    return apply_theorem("real_le_trans", p, q)


def real_le_max() -> ProofTerm:
    goal, xy = T("z ≤ max x y ⟷ z ≤ x ∨ z ≤ y"), T("x ≤ y")
    zx, zy, D = T("z ≤ x"), T("z ≤ y"), T("z ≤ x ∨ z ≤ y")

    def pos(c):  # max x y = y
        return by_rewriting(goal, _unfold("max", c), lambda g: iff(
            zy, D, lambda h: apply_theorem("disjI2", h, concl=D),
            lambda h: disj_elim(h, zy, lambda a: _trans(a, c), lambda b: b)))

    def neg(c):  # max x y = x
        return by_rewriting(goal, _unfold("max", c), lambda g: iff(
            zx, D, lambda h: apply_theorem("disjI1", h, concl=D),
            lambda h: disj_elim(h, zx, lambda a: a, lambda b: _trans(b, _yx_of_not_xy(c)))))

    return cases(xy, goal, pos, neg)


def real_min_le() -> ProofTerm:
    goal, xy = T("min x y ≤ z ⟷ x ≤ z ∨ y ≤ z"), T("x ≤ y")
    xz, yz, D = T("x ≤ z"), T("y ≤ z"), T("x ≤ z ∨ y ≤ z")

    def pos(c):  # min x y = x
        return by_rewriting(goal, _unfold("min", c), lambda g: iff(
            xz, D, lambda h: apply_theorem("disjI1", h, concl=D),
            lambda h: disj_elim(h, xz, lambda a: a, lambda b: _trans(c, b))))

    def neg(c):  # min x y = y
        return by_rewriting(goal, _unfold("min", c), lambda g: iff(
            yz, D, lambda h: apply_theorem("disjI2", h, concl=D),
            lambda h: disj_elim(h, yz, lambda a: _trans(_yx_of_not_xy(c), a), lambda b: b)))

    return cases(xy, goal, pos, neg)


def real_max_eq_left() -> ProofTerm:
    def body(h):  # h: x > y
        yx = h.on_prop(rewr_conv("greater_def"))  # y < x
        nxy = neg_intro(T("x ≤ y"), lambda xy: apply_theorem(
            "negE", apply_theorem("real_lte_antisym", inst=_inst(x=T("y"), y=T("x"))), apply_theorem("conjI", yx, xy)))
        return by_rewriting(T("max x y = x"), _unfold("max", nxy), lambda g: ProofTerm.reflexive(T("x")))

    return imp(T("x > y"), body)


def real_less_max() -> ProofTerm:
    goal = T("x ≤ max x y")
    refl = apply_theorem("real_le_refl", inst=_inst(x=T("x")))
    return cases(T("x ≤ y"), goal,
                 lambda c: by_rewriting(goal, _unfold("max", c), lambda g: c),
                 lambda c: by_rewriting(goal, _unfold("max", c), lambda g: refl))


def real_greater_min() -> ProofTerm:
    goal = T("x ≥ min x y")
    ge = top_conv(rewr_conv("greater_eq_def"))
    refl = apply_theorem("real_le_refl", inst=_inst(x=T("x")))
    return cases(T("x ≤ y"), goal,
                 lambda c: by_rewriting(goal, [ge] + _unfold("min", c), lambda g: refl),
                 lambda c: by_rewriting(goal, [ge] + _unfold("min", c), lambda g: _yx_of_not_xy(c)))


TARGETS: Dict[str, Dict[str, Callable[[], ProofTerm]]] = {
    "logic": {
        "de_morgan_thm1": de_morgan_thm1,
        "de_morgan_thm2": de_morgan_thm2,
        "conj_true_left": conj_true_left,
        "conj_true_right": conj_true_right,
        "disj_true_left": disj_true_left,
        "imp_disj_eq": imp_disj_eq,
    },
    "real": {
        "real_le_max": real_le_max,
        "real_min_le": real_min_le,
        "real_max_eq_left": real_max_eq_left,
        "real_greater_min": real_greater_min,
        "real_less_max": real_less_max,
    },
}


def export_lines(pt: ProofTerm) -> list:
    """Stored form of a proof: the lines of the linear proof, re-parsable by the loader."""
    with global_setting(unicode=True, line_length=None):
        lines = []
        for item in pt.export().items:
            item_lines = printer.export_proof_item(item)
            if item.rule == "subst_type":
                pairs = ", ".join("%s: %s" % (str(getattr(nm, "name", nm)).lstrip("'"), printer.print_type(ty))
                                  for nm, ty in sorted((item.args or {}).items(), key=str))
                item_lines[0]["args"] = "{" + pairs + "}"
            lines.extend(item_lines)
    for ln in lines:  # the checker recomputes these; schematic statements do not re-parse
        if ln["rule"] in ("theorem", "subst_type"):
            ln["th"] = ""
    return lines


def process(thy_name: str, write: bool) -> int:
    """Prove the targets of one theory file; return the number of proofs stored."""
    path = Path(library_dir()) / (thy_name + ".json")
    data = json.loads(path.read_text(encoding="utf-8"))
    depend = basic.get_import_order(data["imports"])
    if thy_name == "real":
        basic.load_theory_cache("real")  # registers the real macros before the replay
    caches = {nm: basic.load_theory_cache(nm) for nm in depend}
    theory.thy = theory.EmptyTheory()
    for nm in depend:
        for it in caches[nm]["content"]:
            if it.error is None:
                theory.thy.unchecked_extend(it.get_extension())
    done = 0
    for raw in data["content"]:
        build = TARGETS[thy_name].get(raw.get("name"))
        if build is not None:
            with context.fresh_context(vars=raw["vars"]):
                prop = parser.parse_term(raw["prop"])
                pt = build()
                assert pt.prop == prop and not pt.hyps, (raw["name"], str(pt.th))
                lines = export_lines(pt)
                state = server.parse_proof(lines)  # as the loader reads it
                rpt = ProofReport()
                res = theory.check_proof(state.prf, rpt, no_gaps=True)
                assert res.prop == prop and not res.hyps, raw["name"]
                assert rpt.macros_eval == set() and not rpt.gaps, (raw["name"], rpt.macros_eval)
            raw["proof"], raw["num_gaps"] = lines, 0
            raw.pop("steps", None)
            done += 1
            print("%s.%s: proved, %d lines, cites %s" % (thy_name, raw["name"], len(lines), ", ".join(sorted(rpt.th_names))))
        item = items.parse_item(copy.deepcopy(raw))  # parse_item changes its argument
        if item.error is None:
            theory.thy.unchecked_extend(item.get_extension())
    assert done == len(TARGETS[thy_name]), "a target is missing from %s.json" % thy_name
    if write:
        path.write_text(json.dumps(data, indent=4, ensure_ascii=False, sort_keys=True), encoding="utf-8")
    return done


def main() -> int:
    """Entry point."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="check the proofs, change nothing")
    args = ap.parse_args()
    total = sum(process(name, not args.check) for name in TARGETS)
    print("%d proofs %s" % (total, "checked" if args.check else "stored"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
