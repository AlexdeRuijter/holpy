"""Write stored proofs in the format of :mod:`holpy.replay.checker`.

A stored proof is replayed the way the kernel does it: macros are expanded until only primitive
rules, citations and oracle steps are left. Those are written, with every statement a proof starts
from: a cited theorem has to come with a proof of its own or be marked as given.

Nothing here is trusted. A mistake gives a file that the checker refuses, or a file about another
statement, which the checker prints.

Three things differ between the two systems:

* The checker has no schematic variables. ``?x`` and ``?'a`` become a variable and a type variable
  with a question mark in the name, and a citation is instantiated to get them.
* A bound variable carries its type there.
* An oracle step from premises ``p`` to ``c`` is given as the statement ``p --> c``.
"""

from __future__ import annotations

import copy
import importlib
import os
import sys
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Sequence, TextIO

import holpy
from holpy.kernel import theory
from holpy.kernel.proof import Proof
from holpy.kernel.proofterm import ProofTerm
from holpy.kernel.term import Const, Forall, Implies, Inst, Lambda, SVar, Term, Var
from holpy.kernel.thm import Thm, primitive_deriv
from holpy.kernel.type import BoolType, STVar, TConst, TFun, TVar, TyInst, Type
from holpy.logic import basic, context
from holpy.logic.conv import beta_norm_conv
from holpy.logic.logic import apply_theorem
from holpy.server import items, server

#: how the rules with a term argument are called in the file, where the name differs
NAMES = {"beta_conv": "beta"}

#: constants and types that the checker has from the start
BUILT_IN = frozenset({"equals", "implies", "all"})
BUILT_IN_TYPES = frozenset({"bool", "fun"})


class ExportError(Exception):
    """The proof cannot be written."""


@dataclass
class Step:
    """One line of a proof. ``args`` holds terms, and pairs for the two ``inst`` rules; ``prevs``
    the numbers of earlier steps."""
    rule: str
    args: tuple[Any, ...] = ()
    prevs: tuple[int, ...] = ()


@dataclass
class Definition:
    """A definition to write before its rules: the word for it, and what stands after it, each a
    term, a type or a name."""
    word: str
    args: list[Any]


@dataclass
class Entry:
    """A theorem to write: a proof, or a statement that is given (``steps`` is empty)."""
    name: str
    prop: Term
    kind: str = ""
    steps: list[Step] = field(default_factory=list)
    #: the theorems that have to be written before it
    cites: set[str] = field(default_factory=set)
    #: oracle steps: ``(name, kind, statement)``, given just before the proof
    oracles: list[tuple[str, str, Term]] = field(default_factory=list)
    #: for a rule of a definition, that definition
    definition: Definition | None = None


class _Recorder:
    """Replays one proof in the current theory and records the steps for the checker."""

    def __init__(self, entry: Entry) -> None:
        self.entry = entry
        self.known: dict[Any, int] = {}  # a step that is made twice is written once
        self.found: dict[Any, tuple[Thm, int | None]] = {}  # item id: its theorem and step

    def step(self, rule: str, args: tuple[Any, ...] = (), prevs: tuple[int, ...] = ()) -> int:
        key = (rule, args, prevs)
        n = self.known.get(key)
        if n is None:
            n = self.known[key] = len(self.entry.steps)
            self.entry.steps.append(Step(rule, args, prevs))
        return n

    def cite(self, name: str) -> int:
        """The theorem with schematic variables, as the kernel's rule ``theorem`` has it."""
        self.entry.cites.add(name)
        prop = theory.thy.get_theorem(name, svar=False).prop
        n = self.step("theorem", (name,))
        tvars = sorted({T.name for t in _atoms(prop) for T in t.T.get_tvars()}
                       | {T.name for T in _binder_types(prop)})
        if tvars:
            n = self.step("inst_type", tuple((TVar(a), STVar(a)) for a in tvars), (n,))
        pairs = {}
        for v in prop.get_vars():
            T = v.T.convert_stvar()
            pairs[Var(v.name, T)] = SVar(v.name, T)
        if pairs:
            n = self.step("inst", tuple(pairs.items()), (n,))
        return n

    def substitution(self, inst: Inst, th: Thm, n: int) -> int:
        """The kernel's rule ``substitution``: types from the values first, then the values."""
        tyinst = copy.copy(inst.tyinst)
        terms = [*th.hyps, th.prop]
        svars = [v for t in terms for v in t.get_svars()]
        for v in svars:
            if v.name in inst:
                v.T.match_incr(inst[v.name].get_type(), tyinst)
        if tyinst:
            n = self.step("inst_type", tuple((STVar(a), T) for a, T in sorted(tyinst.items())), (n,))
        pairs = {}
        for v in svars:
            if v.name in inst:
                pairs[SVar(v.name, v.T.subst(tyinst))] = inst[v.name]
        for v in (v for t in terms for v in t.get_vars()):
            if v.name in inst.var_inst:
                pairs[Var(v.name, v.T.subst(tyinst))] = inst.var_inst[v.name]
        if pairs:
            n = self.step("inst", tuple(pairs.items()), (n,))
        return n

    def oracle(self, rule: str, th: Thm, prevs: Sequence[tuple[Thm, int]]) -> int:
        """An answer that the kernel takes from a macro, given as one closed statement."""
        prop = Implies(*(p.prop for p, _ in prevs), th.prop)
        name = next((nm for nm, _, t in self.entry.oracles if t == prop), None)
        if name is None:
            name = f"{self.entry.name}/{rule}/{len(self.entry.oracles) + 1}"
            self.entry.oracles.append((name, "oracle:" + rule, prop))
        n = self.step("theorem", (name,))
        for _, k in prevs:
            n = self.step("implies_elim", (), (n, k))
        return n

    def replay(self, prf: Proof) -> tuple[Thm, int | None]:
        """Record every item of ``prf``; the theorem and the step of the last one."""
        for item in prf.items:
            if item.rule != "":
                self.found[item.id.id] = self.item(item)
        return self.found[prf.items[-1].id.id]

    def item(self, item: Any) -> tuple[Thm, int | None]:
        rule, args = item.rule, item.args
        prevs = [self.found[p.id] for p in item.prevs or ()]
        if rule == "sorry":
            raise ExportError(f"{self.entry.name}: the proof has an open step")
        if rule == "theorem":
            th, n = theory.thy.get_theorem(args), self.cite(args)
        elif rule == "variable":
            # only marks that a variable is in scope; no rule uses it
            th, n = Thm.mk_VAR(Var(*args)), None
        elif rule == "subproof":
            th, n = self.replay(item.subproof)
        elif rule in primitive_deriv:
            ths = [th for th, _ in prevs]
            th = primitive_deriv[rule][0](*(ths if args is None else (args, *ths)))
            n = self.primitive(rule, args, prevs)
        else:
            macro = theory.get_macro(rule)
            if macro.level == 0:
                th = macro.eval(args, [th for th, _ in prevs])
                n = self.oracle(rule, th, self._numbered(prevs))
            else:
                th, n = self.replay(macro.expand(
                    item.id, args, [(p, self.found[p.id][0]) for p in item.prevs]))
        if item.th is not None:
            if not th.can_prove(item.th):
                raise ExportError(f"{self.entry.name}: line {item.id} proves {th}, not {item.th}")
            th = item.th  # may have more hypotheses: what comes after is made for those
        return th, n

    def _numbered(self, prevs: Iterable[tuple[Thm, int | None]]) -> list[tuple[Thm, int]]:
        out = []
        for th, n in prevs:
            if n is None:
                raise ExportError(f"{self.entry.name}: a rule uses the marker {th}")
            out.append((th, n))
        return out

    def primitive(self, rule: str, args: Any, prevs: Sequence[tuple[Thm, int | None]]) -> int:
        numbered = self._numbered(prevs)
        if rule == "substitution":
            return self.substitution(args, *numbered[0])
        numbers = tuple(n for _, n in numbered)
        if rule == "subst_type":
            pairs = tuple((STVar(a), T) for a, T in sorted(args.items()))
            return self.step("inst_type", pairs, numbers) if pairs else numbers[0]
        return self.step(NAMES.get(rule, rule), () if args is None else (args,), numbers)


def _atoms(t: Term) -> list[Term]:
    return [*t.get_vars(), *t.get_consts()]


def _binder_types(t: Term) -> list[Type]:
    """The type variables in the types of the bound variables."""
    if t.is_comb():
        return _binder_types(t.fun) + _binder_types(t.arg)
    if t.is_abs():
        return t.var_T.get_tvars() + _binder_types(t.body)
    return []


def record(item: items.Theorem) -> Entry:
    """The proof of ``item``, replayed in the current theory."""
    entry = Entry(item.name, item.get_extension()[0].th.prop)
    context.set_context(None, vars=item.vars)
    prf = server.parse_proof(copy.deepcopy(item.proof), check=False).prf
    th, n = _Recorder(entry).replay(prf)
    if n is None or not th.can_prove(Thm(entry.prop)):
        raise ExportError(f"{item.name}: the proof proves {th}, not the stated {entry.prop}")
    return _finished(entry, n)


def _finished(entry: Entry, n: int) -> Entry:
    """``entry`` with step ``n`` as its last."""
    del entry.steps[n + 1:]  # step n can be an early one that was made again at the end
    return _trimmed(entry)


def _trimmed(entry: Entry) -> Entry:
    """``entry`` without the steps that its last step does not need."""
    keep = {len(entry.steps) - 1}
    for n in range(len(entry.steps) - 1, -1, -1):
        if n in keep:
            keep.update(entry.steps[n].prevs)
    number = {old: new for new, old in enumerate(sorted(keep))}
    entry.steps = [Step(s.rule, s.args, tuple(number[p] for p in s.prevs))
                   for n, s in enumerate(entry.steps) if n in keep]
    cited = {s.args[0] for s in entry.steps if s.rule == "theorem"}
    entry.cites &= cited
    entry.oracles = [o for o in entry.oracles if o[0] in cited]
    return entry


def given_entries(item: items.Item, theory_name: str) -> list[Entry]:
    """The statements that ``item`` adds without a proof, each with the reason as its kind."""
    from holpy.pyproof.imports import import_of
    kind = "axiom"
    if item.ty == "thm":
        source = import_of(theory_name, item.name)
        kind = "import:" + source["source"] if source else "unproved"
    return [Entry(ext.name, ext.th.prop, kind) for ext in item.get_extension() if ext.is_theorem()]


def definition_entries(item: items.Item) -> list[Entry]:
    """The rules of a definition. For a type definition, first the proof that the type has a value,
    in the form that the checker asks for."""
    out: list[Entry] = []
    if item.ty == "def":
        definition = Definition("define", [item.prop])
    elif item.ty == "def.ind":
        definition = Definition("define", [rule["prop"] for rule in item.rules])
    elif item.ty == "def.pred":
        definition = Definition("inductive", [rule["prop"] for rule in item.rules])
    elif item.ty == "type.ind":
        T = TConst(item.name, *(TVar(arg) for arg in item.args))
        definition = Definition("datatype", [T, *(Const(c["name"], c["type"])
                                                  for c in item.constrs)])
    else:
        T = TConst(item.name, *(TVar(arg) for arg in item.args))
        out.append(_inhabited(item))
        definition = Definition("typedef", [Const(item.abs_name, TFun(item.rep_type, T)),
                                            Const(item.rep_name, TFun(T, item.rep_type)),
                                            item.pred, out[0].name])
    for ext in item.get_extension():
        if ext.is_theorem():
            entry = Entry(ext.name, ext.th.prop, definition=definition)
            if item.ty == "type.def":
                entry.cites.add(out[0].name)
            elif ext.name.endswith("_neq"):
                entry.cites.add("negI")
            elif ext.name.endswith("_inject"):
                entry.cites.add("conjI")
            out.append(entry)
    return out


def _inhabited(item: items.TypeDef) -> Entry:
    """``(!x. P x --> C) --> C``, from the theorem ``?x. P x`` that the definition names."""
    x, C = Var("x", item.rep_type), Var("C", BoolType)
    P = item.pred(x).beta_norm()
    exists = ProofTerm.theorem(item.witness)
    tvars = exists.prop.get_stvars()
    if tvars:
        exists = exists.subst_type(TyInst({T.name: TVar(T.name) for T in tvars}))
    prop = Implies(Forall(x, Implies(P, C)), C)
    # P x is a redex in the instance of exE when P is an abstraction
    pt = apply_theorem("exE", exists, inst=Inst(P=Lambda(x, P), C=C)).on_prop(beta_norm_conv())
    entry = Entry(item.name + "/inhabited", prop)
    th, n = _Recorder(entry).replay(pt.export())
    if n is None or th != Thm(prop):
        raise ExportError(f"{item.name}: no proof that the type has a value, but of {th}")
    return _finished(entry, n)


class Writer:
    """Writes entries to a file, with each type, term and declaration when it is first used."""

    def __init__(self, out: TextIO) -> None:
        self.out = out
        self.types: dict[Any, int] = {}
        self.terms: dict[Any, int] = {}
        self.declared: set[str] = set()
        self.definition: Definition | None = None  # the last one written
        self._forget()

    def _forget(self) -> None:
        # by identity, for terms that are alive: `alive` keeps them so
        self.seen: dict[Any, int] = {}
        self.loose: dict[int, int] = {}
        self.alive: list[Term] = []

    def _new(self, table: dict[Any, int], key: Any, line: str) -> int:
        n = table.get(key)
        if n is None:
            n = table[key] = len(table)
            self.out.write(line + "\n")
        return n

    def name(self, name: str) -> str:
        """The name as one word: spaces, and the sign that this uses, are written as in a URL."""
        if name and name.split() == [name] and "%" not in name:
            return name
        return "".join("%" + c.encode().hex() if c == "%" or c.isspace() else c for c in name) or "%"

    def declare_type(self, name: str) -> None:
        if name not in BUILT_IN_TYPES and "type " + name not in self.declared:
            self.declared.add("type " + name)
            self.out.write(f"type {self.name(name)} {theory.thy.get_type_sig(name)}\n")

    def declare_constant(self, name: str) -> None:
        if name not in BUILT_IN and "const " + name not in self.declared:
            self.declared.add("const " + name)
            general = self.type(theory.thy.get_term_sig(name))
            word = "overload" if theory.thy.is_overload_const(name) else "const"
            self.out.write(f"{word} {self.name(name)} {general}\n")

    def type(self, T: Type) -> int:
        """The number of a type."""
        n = self.types.get(T)
        if n is not None:
            return n
        if T.is_tconst():
            args = [self.type(A) for A in T.args]
            self.declare_type(T.name)
            line = " ".join(["ty c", self.name(T.name), *map(str, args)])
        else:
            line = "ty v " + self.name(("?" if T.is_stvar() else "") + T.name)
        return self._new(self.types, T, line)

    def term(self, t: Term, around: tuple[int, ...] = ()) -> int:
        """The number of a term; ``around`` has the types of the variables bound outside it."""
        depth = self.loose.get(id(t))
        if depth is not None:
            n = self.seen.get((id(t), around[:depth]))
            if n is not None:
                return n
        if t.is_var() or t.is_svar() or t.is_const():
            T = self.type(t.T)
            if t.is_const():
                self.declare_constant(t.name)
            word = "c " if t.is_const() else "v ?" if t.is_svar() else "v "
            n, depth = self._new(self.terms, (word, t.name, T), f"tm {word}{self.name(t.name)} {T}"), 0
        elif t.is_bound():
            T, depth = around[t.n], t.n + 1
            n = self._new(self.terms, ("b", t.n, T), f"tm b {t.n} {T}")
        elif t.is_comb():
            f, x = self.term(t.fun, around), self.term(t.arg, around)
            depth = max(self.loose[id(t.fun)], self.loose[id(t.arg)])
            n = self._new(self.terms, ("a", f, x), f"tm a {f} {x}")
        else:
            T = self.type(t.var_T)
            body = self.term(t.body, (T, *around))
            depth = max(self.loose[id(t.body)] - 1, 0)
            n = self._new(self.terms, ("l", T, body), f"tm l {self.name(t.var_name)} {T} {body}")
        self.loose[id(t)] = depth
        self.seen[id(t), around[:depth]] = n
        self.alive.append(t)
        return n

    def entry(self, entry: Entry) -> None:
        """Write a theorem. What it cites must have been written, here or in an earlier file."""
        for name, kind, prop in [*entry.oracles, *([(entry.name, entry.kind, entry.prop)]
                                                   if entry.kind else [])]:
            t = self.term(prop)
            self.out.write(f"given {self.name(kind)} {self.name(name)} {t}\n")
        definition = entry.definition
        if definition:
            if definition is not self.definition:
                self.definition = definition
                words = [str(self.term(a) if isinstance(a, Term) else self.type(a)
                             if isinstance(a, Type) else self.name(a)) for a in definition.args]
                self.out.write(" ".join([definition.word, *words]) + "\n")
            t = self.term(entry.prop)
            self.out.write(f"rule {self.name(entry.name)} {t}\n")
        elif not entry.kind:
            for step in entry.steps:
                if step.rule == "theorem":
                    words = [self.name(step.args[0])]
                elif step.rule in ("inst", "inst_type"):
                    number: Callable[[Any], int] = self.term if step.rule == "inst" else self.type
                    words = [step.prevs[0], *(number(x) for pair in step.args for x in pair)]
                else:
                    words = [*(self.term(t) for t in step.args), *step.prevs]
                self.out.write(" ".join([step.rule, *map(str, words)]) + "\n")
            t = self.term(entry.prop)
            self.out.write(f"qed {self.name(entry.name)} {t}\n")
        self._forget()


def _snapshots(theory_name: str) -> list[tuple[items.Item, theory.Theory]]:
    """The items of a theory, each with the theory as it is before the item."""
    basic.load_theory(theory_name, limit="start")
    out = []
    for item in basic.load_theory_cache(theory_name)["content"]:
        if item.error is None:
            out.append((item, copy.copy(theory.thy)))
            theory.thy.unchecked_extend(item.get_extension())
    return out


def _entries(item: items.Item, theory_name: str) -> list[Entry]:
    if item.ty == "thm" and item.proof:
        return [record(item)]
    if item.ty in ("def", "def.ind", "def.pred", "type.ind", "type.def"):
        return definition_entries(item)
    return given_entries(item, theory_name)


def export_theory(theory_name: str, out: TextIO) -> None:
    """Write everything in one theory. The files of the theories that it imports have to be
    checked before this one."""
    writer = Writer(out)
    snapshots = _snapshots(theory_name)
    before = snapshots[0][1] if snapshots else theory.thy
    writer.declared.update("type " + name for name in before.get_data("type_sig"))
    writer.declared.update("const " + name for name in before.get_data("term_sig"))
    for item, before in snapshots:
        theory.thy = before
        entries = _entries(item, theory_name)
        theory.thy.unchecked_extend(item.get_extension())
        for ext in item.get_extension():  # also what no statement here uses: a later file can
            if ext.is_tconst():
                writer.declare_type(ext.name)
            elif ext.is_constant():
                writer.declare_constant(ext.name)
        for entry in entries:
            writer.entry(entry)


def export_theorems(keys: Sequence[str], out: TextIO) -> int:
    """Write the theorems ``keys`` (``theory.name``) with everything they rest on, and nothing
    else. The number of statements written."""
    wanted: dict[str, set[str]] = {}
    for key in keys:
        thy, name = key.split(".", 1)
        wanted.setdefault(thy, set()).add(name)
    order = basic.get_import_order(list(wanted))
    needed: set[str] = set()
    chosen: list[tuple[theory.Theory, Entry]] = []
    # Backwards: when a theorem is reached, everything that could cite it has been seen.
    for thy in reversed(order):
        needed |= wanted.get(thy, set())
        for item, before in reversed(_snapshots(thy)):
            names = [ext.name for ext in item.get_extension() if ext.is_theorem()]
            if needed.isdisjoint(names):
                continue
            theory.thy = before
            entries = _entries(item, thy)
            theory.thy = copy.copy(before)
            theory.thy.unchecked_extend(item.get_extension())
            for entry in reversed(entries):
                if entry.name not in needed:
                    continue
                needed.discard(entry.name)
                needed |= entry.cites
                chosen.append((theory.thy, entry))
    if needed:
        raise ExportError("no such theorem: " + ", ".join(sorted(needed)))
    writer = Writer(out)
    for thy_at, entry in reversed(chosen):
        theory.thy = thy_at
        writer.entry(entry)
    return len(chosen)


def start(path: Sequence[str], modules: Sequence[str]) -> None:
    """Prepare a process: where theories are, and the modules that define macros."""
    for directory in reversed(path):
        holpy.add_theory_path(directory)
    sys.path.insert(0, os.getcwd())
    for module in modules:
        importlib.import_module(module)


def write_theory(job: tuple[str, str]) -> None:
    """Write a theory to a file: ``(theory, file)``, in one argument for a pool."""
    name, file = job
    with open(file, "w", encoding="utf-8", newline="\n") as out:
        export_theory(name, out)
