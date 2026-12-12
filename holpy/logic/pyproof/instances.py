"""Concrete instances of structures: ``class MaxPlus(IdemSemiring[ereal])``.

An instance assigns a term to every operation of its structure (``add = max``), proves every
axiom (a method whose ``show`` states the axiom at the instance), and compiles to

* one theorem per axiom, ``<Instance>_<axiom>``, whose statement is checked against the
  structure's axiom instantiated at the operations (up to bound-variable names);
* the instance theorem ``<Instance>: Structure ops``, proved from ``Structure_def`` and the
  axiom theorems by the kernel, so the instance is never taken on trust.
"""

from __future__ import annotations

import ast
from typing import Any

from holpy.kernel import theory
from holpy.kernel.term import Forall as _Forall, Inst, Term, Var
from holpy.kernel.type import TyInst
from holpy.logic import logic
from holpy.kernel.proofterm import ProofTerm
from holpy.logic.pyproof import rules, session
from holpy.logic.pyproof.compiler import _Compiler
from holpy.logic.pyproof.errors import PyProofError
from holpy.logic.pyproof.structures import (Analysis, Member, _register_theorem,
                                            _theorem_result, state, synth, varname,
                                            resolve_types, op_types)


def _tyinst(info: Analysis, c: _Compiler) -> TyInst:
    """``T := ereal`` for the structure's type variables, from ``IdemSemiring[ereal]``."""
    S = info.parents[0]
    args = info.parent_args[0]
    if len(args) != len(S.tyvars):
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {S.name} takes "
                           f"{len(S.tyvars)} type argument(s) ({', '.join(S.tyvars)}), "
                           f"{info.name} gives {len(args)}")
    return TyInst({tv: c.ann_type(a, tv) for tv, a in zip(S.tyvars, args)})


def _values(info: Analysis) -> tuple[dict[str, Term], TyInst]:
    """The term of every operation (keyed by variable name) and the type instantiation."""
    S = info.parents[0]
    resolve_types(S)
    c = _Compiler(info.cdef, info.filename, False, info.namespace)  # type: ignore[arg-type]
    tyinst = _tyinst(info, c)
    out: dict[str, Term] = {}
    for name, T in op_types(S):
        expr = info.assigns.get(name)
        if expr is None:
            raise PyProofError(f"{info.filename}:{info.cdef.lineno}: instance {info.name} of "
                               f"{S.name} does not define the operation {name!r} "
                               f"(write `{name} = <term of type {T.convert_stvar().subst(tyinst)}>`)")
        val = c.read(expr)[0]
        want = T.convert_stvar().subst(tyinst)
        have = val.get_type()
        if have != want:
            try:
                val = val.subst_type(have.match(want))
            except Exception:
                pass
            if val.get_type() != want:
                raise PyProofError(f"{info.filename}:{expr.lineno}: {info.name}.{name} = "
                                   f"`{ast.unparse(expr)}` has type {have}, but {S.name} "
                                   f"needs {want}")
        out[varname(name)] = val
    return out, tyinst


def _instantiate(pt: ProofTerm, values: dict[str, Term], tyinst: TyInst) -> ProofTerm:
    return pt.subst_type(tyinst).substitution(Inst(values))


def _closed(ct_pt: ProofTerm, params: list[Term]) -> ProofTerm:
    ct_pt = ct_pt.substitution(Inst({v.name: v for v in params}))
    for v in reversed(params):
        ct_pt = ct_pt.forall_intr(v)
    return ct_pt


def _axiom_owner(info: Analysis, name: str) -> Analysis:
    S = info.parents[0]
    owner = S.owner_of(name, "axiom")
    if owner is None:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name} proves "
                           f"{name!r}, which is not an axiom of {S.name} or its ancestors")
    return owner


def build_axiom(info: Analysis, fn: ast.FunctionDef, keep_going: bool) -> Any:
    from holpy.logic.pyproof.api import compile_ast
    owner = _axiom_owner(info, fn.name)
    values, tyinst = _values(info)
    new = synth(fn, f"{info.name}_{fn.name}", info, None, with_ops=False)
    ct = compile_ast(new, filename=info.filename, keep_going=keep_going, theory_name=None,
                     namespace=info.namespace)
    # the axiom, instantiated at the operations of this instance
    aparams, _, _ = state(owner).axioms[fn.name]
    want_vars = [Var(v.name, v.T.convert_stvar().subst(tyinst)) for v in aparams]
    S_thm = _instantiate(ProofTerm.theorem(f"{owner.name}_{fn.name}"),
                         values | {v.name: v for v in want_vars}, tyinst)
    want = S_thm.prop.arg  # the premise `Owner ops` is dropped
    if len(ct.params) != len(want_vars):
        raise PyProofError(f"{info.filename}:{fn.lineno}: {info.name}.{fn.name} takes "
                           f"{len(ct.params)} parameter(s), the axiom {owner.name}.{fn.name} "
                           f"takes {len(want_vars)}")
    got = _Forall(*ct.params, ct.prop) if ct.params else ct.prop
    exp = rules.beta(_Forall(*want_vars, want) if want_vars else want)
    if got != exp:
        raise PyProofError(
            f"{info.filename}:{fn.lineno}: {info.name}.{fn.name} states `{got}`, but the axiom "
            f"{owner.name}.{fn.name} at this instance says `{exp}`")
    _register_theorem(ct)
    return ct


def _prove_pred(info: Analysis, S: Analysis, values: dict[str, Term], tyinst: TyInst,
                axioms: dict[str, tuple[ProofTerm, list[Term], Any]]) -> ProofTerm:
    names = {varname(n) for n, _ in op_types(S)}
    eq = rules.beta_pt(_instantiate(ProofTerm.theorem(f"{S.name}_def"),
                                    {k: v for k, v in values.items() if k in names}, tyinst))
    parts: list[ProofTerm] = [_prove_pred(info, p, values, tyinst, axioms) for p in S.parents]
    for ax in S.own_axioms:
        pt, params, _ = axioms[ax.name]
        parts.append(_closed(pt, params))
    cj = logic.conj_thms(*parts) if parts else None
    if cj is None:
        raise PyProofError(f"{S.name} has no parents and no axioms")
    if eq.prop.arg != cj.prop:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}: internal: the "
                           f"definition of {S.name} says `{eq.prop.arg}`, the axioms give "
                           f"`{cj.prop}`")
    return eq.symmetric().equal_elim(cj)


def build_instance_theorem(info: Analysis, keep_going: bool) -> Any:
    S = info.parents[0]
    values, tyinst = _values(info)
    axioms: dict[str, tuple[ProofTerm, list[Term], Any]] = {}
    for ax in [a for anc in [*S.ancestors(), S] for a in anc.own_axioms]:
        ct = _axiom_result(info, ax.name)
        axioms[ax.name] = (ProofTerm.theorem(ct.name), ct.params, ct)
    pt = _prove_pred(info, S, values, tyinst, axioms)
    ct = _theorem_result(info.name, pt.prop, pt, [])
    cts = [axioms[n][2] for n in axioms]
    ct.cites = [a.name for a in cts]
    ct.rests_on = [a.name for a in cts if a.conditional]
    _register_theorem(ct)
    return ct


def _axiom_result(info: Analysis, name: str) -> Any:
    s = session.ACTIVE
    assert s is not None
    ct = s.extra.get(("instance-axiom", info.cls, name))
    if ct is None:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: {info.name}: axiom {name!r} "
                           "has no proof (see its own error above)")
    return ct


def instance_members(info: Analysis) -> list[Member]:
    if len(info.parents) != 1:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: instance {info.name} has "
                           f"{len(info.parents)} structure bases; an instance has exactly one "
                           "(derived instances: `of=` is not supported yet)")
    S = info.parents[0]
    needed = [a.name for anc in [*S.ancestors(), S] for a in anc.own_axioms]
    have = [f.name for f in info.own_axioms]
    missing = [n for n in needed if n not in have]
    if missing:
        raise PyProofError(f"{info.filename}:{info.cdef.lineno}: instance {info.name} of "
                           f"{S.name} does not prove the axiom(s) {', '.join(missing)}; write "
                           "`def <axiom>(...)` with a show(...) and a proof, or `...` to leave "
                           "it unproved")
    C = info.name
    out: list[Member] = []

    def axiom_builder(fn: ast.FunctionDef):  # type: ignore[no-untyped-def]
        def build(kg: bool) -> Any:
            ct = build_axiom(info, fn, kg)
            assert session.ACTIVE is not None
            session.ACTIVE.extra[("instance-axiom", info.cls, fn.name)] = ct
            return ct
        return build

    for fn in info.own_axioms:
        out.append(Member(f"{C}_{fn.name}", "thm", info, fn.lineno, f"{C}.{fn.name}",
                          axiom_builder(fn)))
    out.append(Member(C, "thm", info, info.cdef.lineno, C,
                      lambda kg: build_instance_theorem(info, kg)))
    return out


_ = theory
