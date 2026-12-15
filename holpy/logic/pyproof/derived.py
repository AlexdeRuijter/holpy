"""Derived instances: a structure obtained from another one, such as the order of an
idempotent semiring.

``class IdemSemiringOrder(PartialOrder[T], of=IdemSemiring[T])`` assigns each operation of
``PartialOrder`` a term over the operations and definitions of ``IdemSemiring``
(``le = of.le``) and proves each axiom as a generic theorem about an arbitrary
``IdemSemiring``. It compiles to the kernel theorem

    IdemSemiringOrder:  IdemSemiring add mul zero --> PartialOrder (IdemSemiring_le add mul zero)

``class MaxPlusOrder(IdemSemiringOrder, of=MaxPlus)`` applies it to a concrete instance:
the kernel theorem ``MaxPlusOrder: PartialOrder (...)`` is the derived theorem with the
hypothesis met by ``MaxPlus``, and the theorems of the order structure come specialised as
``MaxPlusOrder_<thm>``.
"""

from __future__ import annotations

import ast
from typing import Any

from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Forall as _Forall
from holpy.kernel.term import Abs, Comb, Const, Inst, Term, Var
from holpy.kernel.type import TFun, TVar, TyInst
from holpy.logic.pyproof import rules, session
from holpy.logic.pyproof.errors import PyProofError
from holpy.logic.pyproof.instances import (_axiom_owner_of, _closed, _pred_proof,
                                           _prove_pred, _specialise, _values)
from holpy.logic.pyproof.structures import (Analysis, Member, _register_theorem,
                                            _synth_fn_call, _theorem_result, make_setup,
                                            op_types, op_vars, pred_app, resolve_types, state,
                                            synth, varname)


def _names(args: list[ast.expr], where: str) -> list[str]:
    out = []
    for a in args:
        if not isinstance(a, ast.Name):
            raise PyProofError(f"{where}: type arguments of a derived instance are type "
                               "variable names")
        out.append(a.id)
    return out


def _struct_of(info: Analysis) -> tuple[Analysis, list[str]]:
    found = [(p, a) for p, a in zip(info.parents, info.parent_args) if p.kind == "structure"]
    if len(found) != 1:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: derived instance {info.name} "
                           "has exactly one structure base, e.g. PartialOrder[T]")
    P, args = found[0]
    if len(args) != len(P.tyvars):
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {P.name} takes "
                           f"{len(P.tyvars)} type argument(s), {info.name} gives {len(args)}")
    return P, _names(args, f"{info.filename}:{info.cdef.lineno}")


def _base(info: Analysis) -> Analysis:
    B = info.of_info
    assert B is not None
    names = _names(info.of_args, f"{info.filename}:{info.cdef.lineno}")
    if names != list(B.tyvars):
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: write of={B.name}"
                           f"[{', '.join(B.tyvars)}] (the type variables of {B.name}) in "
                           f"{info.name}")
    return B


def _op_value(info: Analysis, B: Analysis, expr: ast.expr) -> Term:
    """``of.le`` (a definition of ``B``) or ``of.add`` (an operation of ``B``), over the
    operation variables of ``B``."""
    where = f"{info.filename}:{expr.lineno}"
    if not (isinstance(expr, ast.Attribute) and isinstance(expr.value, ast.Name)
            and expr.value.id == "of"):
        raise PyProofError(f"{where}: in a derived instance an operation is `of.<name>`, a "
                           f"definition or operation of {B.name}; got `{ast.unparse(expr)}`")
    name = expr.attr
    for a in [*B.ancestors(), B]:
        if name in state(a).readers:
            kname, opnames = state(a).readers[name]
            return _const(kname)(*[Var(o, T) for o, T in _op_types_by_var(B, opnames)])
    for n, T in op_types(B):
        if n == name:
            return Var(varname(n), T)
    raise PyProofError(f"{where}: {B.name} has no definition or operation {name!r}")


def _op_types_by_var(B: Analysis, opnames: list[str]) -> list[tuple[str, Any]]:
    types = {varname(n): T for n, T in op_types(B)}
    return [(o, types[o]) for o in opnames]


def _const(kname: str):  # type: ignore[no-untyped-def]
    from holpy.kernel import theory
    from holpy.kernel.term import Const
    return Const(kname, theory.thy.get_term_sig(kname))


def _derived_values(info: Analysis) -> tuple[dict[str, Term], TyInst, Analysis, Analysis]:
    """Value (a term over ``B``'s operation variables) of every operation of ``P``."""
    s = session.ACTIVE
    assert s is not None
    key = ("derived-values", info.cls)
    if key in s.extra:
        got = s.extra[key]
        if isinstance(got, Exception):
            raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}: its "
                               "operations could not be read (reported on its first member)")
        return got
    try:
        s.extra[key] = _read_derived(info)
    except PyProofError as e:
        s.extra[key] = e
        raise
    return s.extra[key]


def _read_derived(info: Analysis) -> tuple[dict[str, Term], TyInst, Analysis, Analysis]:
    P, pargs = _struct_of(info)
    B = _base(info)
    resolve_types(P)
    resolve_types(B)
    tyinst = TyInst({tv: TVar(n) for tv, n in zip(P.tyvars, pargs)})
    out: dict[str, Term] = {}
    for name, T in op_types(P):
        expr = info.assigns.get(name)
        if expr is None:
            raise PyProofError(f"{info.filename}:{info.cdef.lineno}: derived instance "
                               f"{info.name} does not define the operation {name!r} of "
                               f"{P.name} (write `{name} = of.<name>`)")
        val = _op_value(info, B, expr)
        want = T.convert_stvar().subst(tyinst)
        if val.get_type() != want:
            raise PyProofError(f"{info.filename}:{expr.lineno}: {info.name}.{name} = "
                               f"`{ast.unparse(expr)}` has type {val.get_type()}, but "
                               f"{P.name} needs {want}")
        out[varname(name)] = val
    return out, tyinst, P, B


def build_axiom(info: Analysis, fn: ast.FunctionDef, keep_going: bool) -> Any:
    from holpy.logic.pyproof.api import compile_ast
    values, tyinst, P, B = _derived_values(info)
    owner = _axiom_owner_of(P, fn.name, info, fn)
    new = synth(fn, f"{info.name}_{fn.name}", B, [_synth_fn_call(B.name, B)])
    ct = compile_ast(new, filename=info.filename, keep_going=keep_going, theory_name=None,
                     namespace=info.namespace, setup=make_setup(B))
    opnames = {v.name for v in op_vars(B)}
    got_params = [v for v in ct.params if v.name not in opnames]
    aparams, _, _ = state(owner).axioms[fn.name]
    want_vars = [Var(v.name, v.T.convert_stvar().subst(tyinst)) for v in aparams]
    if len(got_params) != len(want_vars):
        raise PyProofError(f"{info.filename}:{fn.lineno}: {info.name}.{fn.name} takes "
                           f"{len(got_params)} parameter(s), the axiom {owner.name}.{fn.name} "
                           f"takes {len(want_vars)}")
    th = ProofTerm.theorem(f"{owner.name}_{fn.name}").subst_type(tyinst)
    th = th.substitution(_inst(values, want_vars))
    want = rules.beta(th.prop.arg)
    body = ct.prop.arg  # without the hypothesis `B ops`
    got = _Forall(*got_params, body) if got_params else body
    exp = rules.beta(_Forall(*want_vars, want) if want_vars else want)
    if got != exp:
        raise PyProofError(f"{info.filename}:{fn.lineno}: {info.name}.{fn.name} states `{got}`, "
                           f"but the axiom {owner.name}.{fn.name} at this derived instance "
                           f"says `{exp}`")
    if ct.prop.arg1 != pred_app(B):
        raise PyProofError(f"{info.filename}:{fn.lineno}: {info.name}.{fn.name}: internal: "
                           "hypothesis is not the base structure")
    _register_theorem(ct)
    assert session.ACTIVE is not None
    session.ACTIVE.extra[("derived-axiom", info.cls, fn.name)] = ct
    return ct


def _inst(values: dict[str, Term], extra: list[Var]) -> Inst:
    return Inst(values | {v.name: v for v in extra})


def build_theorem(info: Analysis, keep_going: bool) -> Any:
    s = session.ACTIVE
    assert s is not None
    values, tyinst, P, B = _derived_values(info)
    Pc = pred_app(B)
    axioms: dict[str, tuple[ProofTerm, list[Term], Any]] = {}
    for ax in [a for anc in [*P.ancestors(), P] for a in anc.own_axioms]:
        ct = s.extra.get(("derived-axiom", info.cls, ax.name))
        if ct is None:
            raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}: axiom "
                               f"{ax.name!r} has no proof (see its own error)")
        params = [v for v in ct.params if v.name not in {o.name for o in op_vars(B)}]
        pt = ProofTerm.theorem(ct.name).substitution(
            Inst({v.name: v for v in [*op_vars(B), *params]})).implies_elim(
                ProofTerm.assume(Pc))
        axioms[ax.name] = (pt, params, ct)
    pt = _prove_pred(info, P, values, tyinst, axioms).implies_intr(Pc)
    ct = _theorem_result(info.name, pt.prop, pt, op_vars(B))
    cts = [a[2] for a in axioms.values()]
    ct.cites = [a.name for a in cts]
    ct.rests_on = [a.name for a in cts if a.conditional]
    _register_theorem(ct)
    return ct


def build_applied(info: Analysis, keep_going: bool) -> Any:
    """``class MaxPlusOrder(IdemSemiringOrder, of=MaxPlus)``."""
    s = session.ACTIVE
    assert s is not None
    D = next((p for p in info.parents if p.kind == "derived"), None)
    inst = info.of_info
    if D is None or inst is None or inst.kind not in ("instance",):
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}: write "
                           "class X(<derived instance>, of=<concrete instance>)")
    for needed in (inst.name, D.name):
        if s.by_name.get(needed) is None:
            raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}: {needed} "
                               "was not proved (see its own error)")
    dvalues, dtyinst, P, B = _derived_values(D)
    ivalues, itinst = _values(inst)
    from holpy.logic.pyproof.instances import _struct
    S, _ = _struct(inst)
    if B is not S and B not in S.ancestors():
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {D.name} derives from "
                           f"{B.name}, but {inst.name} is an instance of {S.name}, which is "
                           f"not a {B.name}")
    bnames = {v.name for v in op_vars(B)}
    # types of B's type variables at the instance; operations B needs at the instance
    btyinst = TyInst({tv: itinst[tv] for tv in B.tyvars if tv in itinst})
    bvals = {k: v for k, v in ivalues.items() if k in bnames}
    Pvals = {k: rules.beta(_subst_vars(_tv(v, btyinst), bvals))
             for k, v in dvalues.items()}
    ptyinst = TyInst({k: v.convert_stvar().subst(btyinst) for k, v in dtyinst.items()})
    th = ProofTerm.theorem(D.name).subst_type(btyinst).substitution(Inst(bvals))
    th = rules.beta_pt(th)
    pt = th.implies_elim(_pred_proof(info, S, B, ivalues, itinst, ProofTerm.theorem(inst.name)))
    ct = _theorem_result(info.name, pt.prop, pt, [])
    deps = [x for x in (s.by_name.get(inst.name), s.by_name.get(D.name)) if x is not None]
    ct.cites = [x.name for x in deps]
    ct.rests_on = [x.name for x in deps if getattr(x, "conditional", False)]
    _register_theorem(ct)
    s.extra[("applied-values", info.cls)] = (Pvals, ptyinst, P)
    return ct


def _tv(t: Term, tyinst: TyInst) -> Term:
    """``t`` with its (ordinary) type variables replaced as ``tyinst`` says."""
    def ty(T):  # type: ignore[no-untyped-def]
        return T.convert_stvar().subst(tyinst)

    def rec(u: Term) -> Term:
        if u.is_var():
            return Var(u.name, ty(u.T))
        if u.is_const():
            return Const(u.name, ty(u.T))
        if u.is_comb():
            return Comb(rec(u.fun), rec(u.arg))
        if u.is_abs():
            return Abs(u.var_name, ty(u.var_T), rec(u.body))
        return u
    return rec(t)


def _subst_vars(t: Term, vals: dict[str, Term]) -> Term:
    inst = Inst()
    inst.var_inst = dict(vals)
    return t.subst(inst)


def build_applied_specialised(info: Analysis, A: Analysis, fn: ast.FunctionDef,
                              keep_going: bool) -> Any:
    s = session.ACTIVE
    assert s is not None
    got = s.extra.get(("applied-values", info.cls))
    if got is None or s.by_name.get(info.name) is None:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}.{fn.name}: "
                           f"{info.name} itself was not proved (see its error)")
    Pvals, ptyinst, P = got
    pred = _pred_proof(info, P, A, Pvals, ptyinst, ProofTerm.theorem(info.name))
    return _specialise(info, A, fn, Pvals, ptyinst, pred, [s.by_name.get(info.name)])


def derived_members(info: Analysis) -> list[Member]:
    C = info.name
    out: list[Member] = []
    if info.kind == "derived":
        P, _ = _struct_of(info)
        needed = [a.name for anc in [*P.ancestors(), P] for a in anc.own_axioms]
        have = [f.name for f in info.own_axioms]
        missing = [n for n in needed if n not in have]
        if missing:
            raise PyProofError(f"{info.filename}:{info.cdef.lineno}: derived instance {C} of "
                               f"{P.name} does not prove the axiom(s) {', '.join(missing)}")
        for fn in info.own_axioms:
            out.append(Member(f"{C}_{fn.name}", "thm", info, fn.lineno, f"{C}.{fn.name}",
                              lambda kg, fn=fn: build_axiom(info, fn, kg)))
        out.append(Member(C, "thm", info, info.cdef.lineno, C,
                          lambda kg: build_theorem(info, kg)))
        return out
    D = next((p for p in info.parents if p.kind == "derived"), None)
    if D is None:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {C}: of=<instance> needs a "
                           "derived instance as base")
    out.append(Member(C, "thm", info, info.cdef.lineno, C, lambda kg: build_applied(info, kg)))
    P, _ = _struct_of(D)
    seen: set[str] = set()
    for A in [P, *reversed(P.ancestors())]:
        for fn in A.own_theorems:
            if fn.name in seen:
                continue
            seen.add(fn.name)
            out.append(Member(f"{C}_{fn.name}", "thm", info, info.cdef.lineno,
                              f"{C}.{fn.name}",
                              lambda kg, A=A, fn=fn: build_applied_specialised(info, A, fn, kg)))
    return out


_ = (TFun, _closed)
