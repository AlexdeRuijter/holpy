"""Structures: algebraic classes written as ordinary Python classes, compiled to a predicate.

::

    class IdemSemiring(Structure[T]):          # T = TypeVar("T") at module level
        def add(x: T, y: T) -> T: ...          # operation: a stub (the first parameter is
        def mul(x: T, y: T) -> T: ...          #   the receiver, named x as in any method)
        zero: T                                # constant: an annotated field
        def __add__ ...                        # or `__add__ = add`: binds `x + y` on T

        def add_idem(x: T):                    # axiom: a statement without proof
            show(add(x, x) == x)
            ...

        def le(x: T, y: T) -> bool:            # a definition (cited as le_def)
            return add(x, y) == y

        @theorem
        def add_idem_twice(x: T):              # generic theorem, proved from the axioms
            show(add(add(x, x), x) == x)
            assert add(add(x, x), x) == add(x, x) == x, by(add_idem)

compiles (the class is never executed, only parsed) to

* one defined predicate ``IdemSemiring add mul zero`` equal to the conjunction of the axioms
  (``IdemSemiring_def``), operations as variables;
* the axioms as projection theorems ``IdemSemiring_add_idem: IdemSemiring add mul zero ⟶
  add x x = x``; class-level definitions as constants ``IdemSemiring_le`` taking the
  operations as parameters (equation ``IdemSemiring_le_def``);
* generic theorems ``IdemSemiring_add_idem_twice`` with the predicate as hypothesis.

Kernel names follow ``Class_member``. A subclass (``class Dioid(IdemSemiring[T])``) extends
the predicate with its parent's and adds a link theorem ``Dioid_to_IdemSemiring``; every
ancestor's axioms and theorems are usable in its proofs by their Python names.
Inside a structure body ``x + y`` / ``x <= y`` on the carrier type bind to the dunder
operations declared in it (see :mod:`carriers`); elsewhere operators keep their HolPy meaning.
"""

from __future__ import annotations

import ast
import builtins
import copy
import inspect
import sys
import textwrap
from dataclasses import dataclass, field
from typing import Any, Callable, TypeVar

from holpy.kernel import extension, theory
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import And, Const, Eq, Forall, Implies, Inst, Term, Var, true
from holpy.kernel.thm import Thm
from holpy.kernel.type import BoolType, TFun, TVar, Type
from holpy.logic import logic
from holpy.logic.pyproof import session
from holpy.logic.pyproof.api import prepare
from holpy.logic.pyproof.compiler import _Compiler
from holpy.logic.pyproof.definitions import CompiledDefinition, build_definition
from holpy.logic.pyproof.errors import CompiledTheorem, Gap, PyProofError


class _Placeholder:
    """Stands for a HolPy name (``max``, ``disj``) used at class level; never inspected."""

    def __init__(self, name: str):
        self.name = name

    def __repr__(self) -> str:
        return f"<HolPy name {self.name}>"

    def __getattr__(self, attr: str) -> "_Placeholder":  # `of.le`
        if attr.startswith("__"):
            raise AttributeError(attr)
        return _Placeholder(f"{self.name}.{attr}")


class _Namespace(dict):  # type: ignore[type-arg]
    """Class-body namespace in which an unknown name is a placeholder instead of a
    ``NameError``: instances write ``add = disj`` and the class is parsed, not executed."""

    def __init__(self, globals_: dict[str, Any]):
        super().__init__()
        self._globals = globals_

    def __missing__(self, key: str) -> Any:
        if key in self._globals or hasattr(builtins, key):
            raise KeyError(key)
        return _Placeholder(key)


class _StructureMeta(type):
    @classmethod
    def __prepare__(mcs, name: str, bases: tuple[type, ...], **kw: Any) -> dict[str, Any]:
        return _Namespace(sys._getframe(1).f_globals)


class Structure(metaclass=_StructureMeta):
    """Base class of structures; ``Structure[T]`` and ``Parent[ereal]`` are annotation-style
    subscripts (the class is parsed, never executed)."""

    def __class_getitem__(cls, item: Any) -> type:
        return cls

    def __init_subclass__(cls, of: Any = None, **kw: Any) -> None:
        super().__init_subclass__(**kw)


def hol_type(name: str) -> str:
    """Name a HolPy type for use as a type argument: ``ereal = hol_type("ereal")``."""
    return name


# -- analysis of a class body (AST only) --------------------------------------------------
@dataclass
class OpDecl:
    name: str
    ann: ast.expr  # annotation of the variable standing for the operation (Fn[...] or T)
    owner: str


@dataclass
class Analysis:
    cls: type
    name: str
    cdef: ast.ClassDef
    filename: str
    namespace: dict[str, Any]
    kind: str  # "structure" or "instance"
    tyvars: list[str]
    parents: list["Analysis"] = field(default_factory=list)
    parent_args: list[list[ast.expr]] = field(default_factory=list)
    own_ops: list[OpDecl] = field(default_factory=list)
    own_axioms: list[ast.FunctionDef] = field(default_factory=list)
    own_defs: list[ast.FunctionDef] = field(default_factory=list)
    own_theorems: list[ast.FunctionDef] = field(default_factory=list)
    dunders: dict[str, str] = field(default_factory=dict)  # dunder -> op or definition name
    assigns: dict[str, ast.expr] = field(default_factory=dict)  # instance: op name -> value
    of_info: "Analysis | None" = None  # derived instance: the structure it derives from ...
    of_args: list[ast.expr] = field(default_factory=list)  # ... and its type arguments

    # inherited views -------------------------------------------------------------------
    def all_ops(self) -> list[OpDecl]:
        seen: dict[str, OpDecl] = {}
        for p in self.parents:
            for o in p.all_ops():
                seen.setdefault(o.name, o)
        for o in self.own_ops:
            seen.setdefault(o.name, o)
        return list(seen.values())

    def ancestors(self) -> list["Analysis"]:
        out: list[Analysis] = []
        for p in self.parents:
            for a in [*p.ancestors(), p]:
                if all(a is not b for b in out):
                    out.append(a)
        return out

    def all_dunders(self) -> dict[str, str]:
        d: dict[str, str] = {}
        for p in self.parents:
            d.update(p.all_dunders())
        d.update(self.dunders)
        return d

    def owner_of(self, member: str, kind: str) -> "Analysis | None":
        """The class (this one or an ancestor) that declares axiom/def/theorem ``member``."""
        for a in [self, *reversed(self.ancestors())]:
            names = {"axiom": a.own_axioms, "def": a.own_defs, "theorem": a.own_theorems}[kind]
            if any(f.name == member for f in names):
                return a
        return None

    def all_of(self, kind: str) -> list[tuple["Analysis", ast.FunctionDef]]:
        out = []
        for a in [*self.ancestors(), self]:
            out += [(a, f) for f in {"axiom": a.own_axioms, "def": a.own_defs,
                                     "theorem": a.own_theorems}[kind]]
        return out


_CACHE: dict[type, Analysis] = {}


def _is_stub(fn: ast.FunctionDef) -> bool:
    body = [s for s in fn.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant)
                                       and isinstance(s.value.value, str))]
    return (len(body) == 1 and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Constant) and body[0].value.value is ...)


def _has_show(fn: ast.FunctionDef) -> bool:
    return any(isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)
               and isinstance(s.value.func, ast.Name) and s.value.func.id == "show"
               for s in fn.body)


def _is_theorem(fn: ast.FunctionDef) -> bool:
    for d in fn.decorator_list:
        n = d.func if isinstance(d, ast.Call) else d
        if isinstance(n, ast.Name) and n.id == "theorem":
            return True
    return False


def _fn_annotation(fn: ast.FunctionDef) -> ast.expr:
    """Annotation of the variable standing for stub ``fn``: ``Fn[A, B, R]``."""
    ts = [a.annotation for a in fn.args.args] + [fn.returns]
    if any(t is None for t in ts):
        raise PyProofError(f"{fn.lineno}: operation {fn.name!r} needs annotations on every "
                           "parameter and on its result")
    if len(ts) == 1:
        return ts[0]  # type: ignore[return-value]
    return ast.Subscript(value=ast.Name("Fn", ast.Load()), slice=ast.Tuple(ts, ast.Load()),
                         ctx=ast.Load())


def analyse(cls: type) -> Analysis:
    if cls in _CACHE:
        return _CACHE[cls]
    lines, first = inspect.getsourcelines(cls)
    tree = ast.parse(textwrap.dedent("".join(lines)))
    ast.increment_lineno(tree, first - 1)
    cdef = next(n for n in tree.body if isinstance(n, ast.ClassDef))
    filename = inspect.getsourcefile(cls) or "<structure>"
    ns = vars(sys.modules[cls.__module__])
    tyvars: list[str] = []
    parents: list[Analysis] = []
    parent_args: list[list[ast.expr]] = []
    root = False
    for b in cdef.bases:
        head = b.value if isinstance(b, ast.Subscript) else b
        args = ([*b.slice.elts] if isinstance(b.slice, ast.Tuple) else [b.slice]
                ) if isinstance(b, ast.Subscript) else []
        if not isinstance(head, ast.Name):
            raise PyProofError(f"{filename}:{b.lineno}: base `{ast.unparse(b)}` of {cdef.name}: "
                               "write Structure[T] or a structure name (optionally subscripted)")
        if head.id == "Structure":
            root = True
            for a in args:
                if not isinstance(a, ast.Name):
                    raise PyProofError(f"{filename}:{a.lineno}: Structure[...] takes type "
                                       "variable names")
                tyvars.append(a.id)
        else:
            obj = ns.get(head.id)
            if not (isinstance(obj, type) and issubclass(obj, Structure)):
                raise PyProofError(f"{filename}:{b.lineno}: {head.id!r} is not a structure")
            parents.append(analyse(obj))
            parent_args.append(args)
    if not root and not parents:
        raise PyProofError(f"{filename}:{cdef.lineno}: {cdef.name} must derive from "
                           "Structure[...] or from a structure")
    if not root:
        # all arguments are type variables: a derived structure; otherwise an instance
        names: list[str] = []
        concrete = False
        for args in parent_args:
            for a in args:
                if isinstance(a, ast.Name) and isinstance(ns.get(a.id), TypeVar):
                    if a.id not in names:
                        names.append(a.id)
                else:
                    concrete = True
        kind = "instance" if concrete else "structure"
        tyvars = names
    else:
        kind = "structure"
    of_kw = next((k.value for k in cdef.keywords if k.arg == "of"), None)
    of_info: Analysis | None = None
    of_args: list[ast.expr] = []
    if of_kw is not None:
        head = of_kw.value if isinstance(of_kw, ast.Subscript) else of_kw
        obj = ns.get(head.id) if isinstance(head, ast.Name) else None
        if not (isinstance(obj, type) and issubclass(obj, Structure)):
            raise PyProofError(f"{filename}:{of_kw.lineno}: of={ast.unparse(of_kw)}: write "
                               "of=<Structure>[T] (a derived instance) or of=<instance> "
                               "(applying a derived instance)")
        of_info = analyse(obj)
        if isinstance(of_kw, ast.Subscript):
            of_args = [*of_kw.slice.elts] if isinstance(of_kw.slice, ast.Tuple) else [of_kw.slice]
            kind = "derived"
        else:
            kind = "applied"
    info = Analysis(cls, cdef.name, cdef, filename, ns, kind, tyvars, parents, parent_args,
                    of_info=of_info, of_args=of_args)
    for st in cdef.body:
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
            info.own_ops.append(OpDecl(st.target.id, st.annotation, cdef.name))
        elif isinstance(st, ast.Assign) and len(st.targets) == 1 \
                and isinstance(st.targets[0], ast.Name):
            nm = st.targets[0].id
            if nm.startswith("__") and nm.endswith("__") and isinstance(st.value, ast.Name):
                info.dunders[nm] = st.value.id
            else:
                info.assigns[nm] = st.value
        elif isinstance(st, ast.FunctionDef):
            if _is_theorem(st):
                info.own_theorems.append(st)
            elif _has_show(st):
                info.own_axioms.append(st)
            elif _is_stub(st):
                if st.name.startswith("__") and st.name.endswith("__"):
                    info.dunders[st.name] = st.name
                info.own_ops.append(OpDecl(st.name, _fn_annotation(st), cdef.name))
            elif any(isinstance(s, ast.Return) for s in st.body):
                info.own_defs.append(st)
            else:
                raise PyProofError(
                    f"{filename}:{st.lineno}: in {cdef.name}, `def {st.name}` is none of: an "
                    "operation (body `...`, annotated), an axiom (show(...) then `...`), a "
                    "definition (`return <term>`) or a @theorem")
        elif isinstance(st, ast.Pass) or (isinstance(st, ast.Expr)
                                          and isinstance(st.value, ast.Constant)):
            continue  # docstring
        else:
            raise PyProofError(f"{filename}:{st.lineno}: unsupported statement in structure "
                               f"{cdef.name}: `{ast.unparse(st).splitlines()[0]}`")
    _CACHE[cls] = info
    return info


# -- per-session state --------------------------------------------------------------------
class State:
    """What building a structure produces in the current session."""

    def __init__(self) -> None:
        self.ready = False
        self.op_types: dict[str, Type] = {}  # own ops
        self.readers: dict[str, tuple[str, list[str]]] = {}  # def name -> (const, op names)
        self.axioms: dict[str, tuple[list[Var], list[Term], Term]] = {}  # name -> params, givens, goal


def state(info: Analysis) -> State:
    s = session.ACTIVE
    assert s is not None
    return s.extra.setdefault(info.cls, State())


def resolve_types(info: Analysis) -> State:
    st = state(info)
    if st.ready:
        return st
    for p in info.parents:
        resolve_types(p)
    c0 = _Compiler(info.cdef, info.filename, False, info.namespace)  # type: ignore[arg-type]
    for o in info.own_ops:
        st.op_types[o.name] = c0.ann_type(o.ann, o.name)
    st.ready = True
    return st


def op_types(info: Analysis) -> list[tuple[str, Type]]:
    resolve_types(info)
    out: dict[str, Type] = {}
    for p in info.parents:
        for n, T in op_types(p):
            out.setdefault(n, T)
    for o in info.own_ops:
        out.setdefault(o.name, state(info).op_types[o.name])
    return list(out.items())


def varname(name: str) -> str:
    """The variable standing for operation ``name``: HolPy's parser reads a variable named
    like a constant (``zero``) as the constant, so such a variable gets a trailing ``_``."""
    return name + "_" if theory.thy.has_term_sig(name) else name


def op_vars(info: Analysis) -> list[Var]:
    return [Var(varname(n), T) for n, T in op_types(info)]


class _Rename(ast.NodeTransformer):
    def __init__(self, mapping: dict[str, str]):
        self.mapping = mapping

    def visit_Name(self, node: ast.Name) -> ast.AST:
        if node.id in self.mapping:
            return ast.copy_location(ast.Name(self.mapping[node.id], node.ctx), node)
        return node


def pred_const(info: Analysis) -> Const:
    return Const(info.name, TFun(*[T for _, T in op_types(info)], BoolType))


def pred_app(info: Analysis) -> Term:
    return pred_const(info)(*op_vars(info))


def use_thm(name: str, vars_: list[Var]) -> ProofTerm:
    """The theorem ``name`` with its (schematic) variables instantiated to ``vars_``."""
    if not theory.thy.has_theorem(name):
        raise PyProofError(f"{name} does not exist: the item it comes from failed to compile "
                           "(see its own error)")
    return ProofTerm.theorem(name).substitution(Inst({v.name: v for v in vars_}))


def project(conj: ProofTerm, i: int, n: int) -> ProofTerm:
    """The ``i``-th of ``n`` right-nested conjuncts."""
    pt = conj
    for _ in range(i):
        pt = logic.apply_theorem("conjD2", pt)
    if i < n - 1:
        pt = logic.apply_theorem("conjD1", pt)
    return pt


def _params_ast(args: list[tuple[str, ast.expr]], rest: ast.arguments) -> ast.arguments:
    return ast.arguments(posonlyargs=[], args=[ast.arg(n, a) for n, a in args] + rest.args,
                         vararg=None, kwonlyargs=[], kw_defaults=[], kwarg=None, defaults=[])


def synth(fn: ast.FunctionDef, name: str, info: Analysis, prefix: list[ast.stmt] | None = None,
          with_ops: bool = True) -> ast.FunctionDef:
    """``fn`` renamed, with the structure's operations as leading parameters (and ``prefix``
    statements at the start of the body)."""
    new = copy.deepcopy(fn)
    new.name = name
    new.decorator_list = []
    ops = [(varname(o.name), o.ann) for o in info.all_ops()] if with_ops else []
    new.args = _params_ast(ops, new.args)
    renames = {o.name: varname(o.name) for o in info.all_ops()
               if with_ops and varname(o.name) != o.name}
    if renames:
        new.body = [_Rename(renames).visit(st) for st in new.body]
    new.body = (prefix or []) + new.body
    return new


def make_setup(info: Analysis) -> Callable[[_Compiler], None]:
    """Bind operators, class-level definitions and member names for reading ``info``'s body."""
    def setup(c: _Compiler) -> None:
        c.struct_name = info.name
        c.carriers = {TVar(t) for t in info.tyvars}
        defs: dict[str, tuple[str, list[str]]] = {}
        for a in [*info.ancestors(), info]:
            defs.update(state(a).readers)
        for name, (kname, opnames) in defs.items():
            c.struct_defs[name] = lambda c_, call, kname=kname, opnames=opnames: def_term(
                c_, kname, opnames, call)
        for dunder, target in info.all_dunders().items():
            if target in defs:
                kname, opnames = defs[target]
                c.operators[dunder] = lambda a, b, kname=kname, opnames=opnames: Const(
                    kname, _const_type(kname))(*[c.vars[o] for o in opnames], a, b)
            else:
                c.operators[dunder] = lambda a, b, target=target: c.vars[varname(target)](a, b)
        for a in [*info.ancestors(), info]:
            for f in a.own_axioms + a.own_theorems:
                c.aliases[f.name] = f"{a.name}_{f.name}"
            for f in a.own_defs:
                c.aliases[f"{f.name}_def"] = f"{a.name}_{f.name}_def"
        c.derive_facts = lambda facts: derive_ancestors(info, facts)
    return setup


def _const_type(kname: str) -> Type:
    return theory.thy.get_term_sig(kname)


def def_term(c: _Compiler, kname: str, opnames: list[str], call: ast.Call) -> Term:
    T = _const_type(kname)
    n_expected = len(T.strip_type()[0]) - len(opnames) if hasattr(T, "strip_type") else None
    if n_expected is not None and len(call.args) != n_expected:
        raise PyProofError(f"{c.loc(call)}: `{ast.unparse(call.func)}` takes {n_expected} "
                           f"arguments, {len(call.args)} given")
    return Const(kname, T)(*[c.vars[o] for o in opnames], *[c.term(a) for a in call.args])


def derive_ancestors(info: Analysis, facts: list[ProofTerm]) -> list[ProofTerm]:
    """From the hypothesis ``C ops`` (``facts[0]``) the predicate of every ancestor."""
    out: list[ProofTerm] = []
    todo = [(info, facts[0])]
    seen: set[Term] = set()
    while todo:
        cur, pt = todo.pop()
        for p in cur.parents:
            link = use_thm(f"{cur.name}_to_{p.name}", op_vars(cur)).implies_elim(pt)
            if link.prop not in seen:
                seen.add(link.prop)
                out.append(link)
                todo.append((p, link))
    return out


# -- members ------------------------------------------------------------------------------
class Member:
    """One item a structure expands to; behaves like ``LazyTheorem`` / ``LazyDefinition`` for
    :func:`compile_module`."""

    def __init__(self, name: str, kind: str, info: Analysis, line: int, qual: str,
                 build: Callable[[bool], Any]):
        self.__name__ = name
        self.kind = kind
        self.theory_name = None
        self.line = line
        self._build = build
        self.src = {"module": info.cls.__module__, "function": qual, "line": line}

    def source(self) -> dict[str, Any]:
        return self.src

    def build(self, keep_going: bool) -> Any:
        return self._build(keep_going)


def _register_theorem(ct: CompiledTheorem) -> None:
    if theory.thy.has_theorem(ct.name):
        raise PyProofError(f"{ct.name}: the theory already has a theorem of this name")
    theory.thy.add_theorem(ct.name, Thm(ct.prop))


def _theorem_result(name: str, prop: Term, pt: ProofTerm, params: list[Var]) -> CompiledTheorem:
    assert pt.prop == prop, f"{name}: built {pt.prop}, expected {prop}"
    return CompiledTheorem(name, prop, pt, 0, [], set(), [], params, [], [])


def _synth_fn_call(name: str, info: Analysis) -> ast.stmt:
    call = ast.Call(func=ast.Name(name, ast.Load()),
                    args=[ast.Name(varname(o.name), ast.Load()) for o in info.all_ops()], keywords=[])
    return ast.Expr(ast.Call(func=ast.Name("given", ast.Load()), args=[call], keywords=[]))


def build_class_def(info: Analysis, fn: ast.FunctionDef) -> CompiledDefinition:
    resolve_types(info)
    new = synth(fn, f"{info.name}_{fn.name}", info)
    cd = build_definition(new, info.filename, info.namespace, None, make_setup(info))
    state(info).readers[fn.name] = (cd.name, [varname(o.name) for o in info.all_ops()])
    return cd


def read_axiom(info: Analysis, fn: ast.FunctionDef) -> tuple[list[Var], list[Term], Term]:
    new = synth(fn, f"{info.name}_{fn.name}", info)
    c = prepare(new, info.filename, False, None, info.namespace, make_setup(info))
    givens, goal, rest = c.statement()
    if not (len(rest) == 1 and isinstance(rest[0], ast.Expr)
            and isinstance(rest[0].value, ast.Constant) and rest[0].value.value is ...):
        raise PyProofError(f"{info.filename}:{fn.lineno}: axiom {fn.name!r} of {info.name} has "
                           "no proof: after show(...) its body is `...` (use @theorem for a "
                           "proved statement)")
    params = [c.vars[a.arg] for a in fn.args.args]
    return params, list(givens), goal


def build_predicate(info: Analysis) -> CompiledDefinition:
    resolve_types(info)
    st = state(info)
    conjuncts: list[Term] = [pred_app(p) if False else _parent_app(p) for p in info.parents]
    for ax in info.own_axioms:
        params, givens, goal = read_axiom(info, ax)
        st.axioms[ax.name] = (params, givens, goal)
        body = Implies(*givens, goal) if givens else goal
        conjuncts.append(Forall(*params, body) if params else body)
    rhs = And(*conjuncts) if len(conjuncts) > 1 else (conjuncts[0] if conjuncts else true)
    const = pred_const(info)
    prop = Eq(const(*op_vars(info)), rhs)
    theory.thy.unchecked_extend([extension.Constant(info.name, const.T, ref_name=info.name),
                                 extension.Theorem(info.name + "_def", Thm(prop))])
    return CompiledDefinition(info.name, const.T, prop, op_vars(info))


def _parent_app(p: Analysis) -> Term:
    return pred_app(p)


def build_projection(info: Analysis, index: int, n: int, name: str, concl: Term,
                     params: list[Var], close: Callable[[ProofTerm], ProofTerm]
                     ) -> CompiledTheorem:
    Pc = pred_app(info)
    eq = use_thm(info.name + "_def", op_vars(info))
    pt = close(project(eq.equal_elim(ProofTerm.assume(Pc)), index, n)).implies_intr(Pc)
    return _theorem_result(name, Implies(Pc, concl), pt, op_vars(info) + params)


def build_axiom_projection(info: Analysis, fn: ast.FunctionDef) -> CompiledTheorem:
    st = state(info)
    if fn.name not in st.axioms:
        raise PyProofError(f"{info.filename}:{fn.lineno}: axiom {fn.name!r} of {info.name} was "
                           f"not read because {info.name} itself failed to compile "
                           "(see its own error)")
    params, givens, goal = st.axioms[fn.name]
    n = len(info.parents) + len(info.own_axioms)
    k = len(info.parents) + [a.name for a in info.own_axioms].index(fn.name)

    def close(pt: ProofTerm) -> ProofTerm:
        for v in params:
            pt = pt.forall_elim(v)
        return pt
    ct = build_projection(info, k, n, f"{info.name}_{fn.name}",
                          Implies(*givens, goal) if givens else goal, params, close)
    _register_theorem(ct)
    return ct


def build_link(info: Analysis, j: int) -> CompiledTheorem:
    p = info.parents[j]
    n = len(info.parents) + len(info.own_axioms)
    ct = build_projection(info, j, n, f"{info.name}_to_{p.name}", pred_app(p), [], lambda pt: pt)
    _register_theorem(ct)
    return ct


def build_generic_theorem(info: Analysis, fn: ast.FunctionDef, keep_going: bool
                          ) -> CompiledTheorem:
    from holpy.logic.pyproof.api import compile_ast
    new = synth(fn, f"{info.name}_{fn.name}", info, [_synth_fn_call(info.name, info)])
    ct = compile_ast(new, filename=info.filename, keep_going=keep_going, theory_name=None,
                     namespace=info.namespace, setup=make_setup(info))
    _register_theorem(ct)
    return ct


def members_of(info: Analysis) -> list[Member]:
    """The items a structure class expands to, in dependency order."""
    C = info.name
    out: list[Member] = []
    line = info.cdef.lineno
    for fn in info.own_defs:
        out.append(Member(f"{C}_{fn.name}", "def", info, fn.lineno, f"{C}.{fn.name}",
                          lambda kg, fn=fn: build_class_def(info, fn)))
    out.append(Member(C, "def", info, line, C, lambda kg: build_predicate(info)))
    for j, p in enumerate(info.parents):
        out.append(Member(f"{C}_to_{p.name}", "thm", info, line, C,
                          lambda kg, j=j: build_link(info, j)))
    for fn in info.own_axioms:
        out.append(Member(f"{C}_{fn.name}", "thm", info, fn.lineno, f"{C}.{fn.name}",
                          lambda kg, fn=fn: build_axiom_projection(info, fn)))
    for fn in info.own_theorems:
        out.append(Member(f"{C}_{fn.name}", "thm", info, fn.lineno, f"{C}.{fn.name}",
                          lambda kg, fn=fn: build_generic_theorem(info, fn, kg)))
    return out


class StructureItem:
    """A ``Structure`` subclass found in a module (see :func:`compile_module`)."""

    def __init__(self, cls: type):
        self.cls = cls
        self.__name__ = cls.__name__
        self.theory_name = None
        self.line = inspect.getsourcelines(cls)[1]

    def expand(self) -> list[Member]:
        info = analyse(self.cls)
        if info.kind == "instance":
            from holpy.logic.pyproof.instances import instance_members
            return instance_members(info)
        if info.kind in ("derived", "applied"):
            from holpy.logic.pyproof.derived import derived_members
            return derived_members(info)
        return members_of(info)


__all__ = ["Structure", "StructureItem", "hol_type", "analyse"]
_ = (Gap,)
