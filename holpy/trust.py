"""What each stored theorem rests on.

``python -m holpy.trust`` replays the stored proofs of a library in the kernel and says, for
every theorem, what has to be trusted for it to hold: the axioms, the statements imported from
another prover, the statements without a proof, and the steps that an oracle decided::

    python -m holpy.trust                                  # every theory of the library, summed up
    python -m holpy.trust realset measures                 # two theories
    python -m holpy.trust --theorem realset.has_sup_sup    # one theorem, in full
    python -m holpy.trust logic --forbid oracle --forbid sorry   # exit code 1 if one is found
    python -m holpy.trust --change realset.sup_def         # what a change of this definition touches

What a proof cites is read from the kernel's own report of the replay, with every macro
expanded, so a theorem that only a tactic looked up is counted too. (The faster report of
:mod:`holpy.pyproof.inherited` reads the names in the stored proof lines and does not see those.)
Citations are then followed through the proofs of the cited theorems, down to what has no proof.

What a theorem rests on is sorted into groups:

``failed``
    a stored proof that the kernel refuses.
``sorry``
    a proof with a step left open.
``unproved``
    a statement without a proof or a recorded source.
``axiom``
    a statement declared as an axiom. Those of the theory ``logic_base`` are the logic itself.
``import:hol_light``, ``import:lean``
    a statement that another prover proves, with the state of its certificate.
``oracle:<macro>``
    a step decided by a macro that the kernel evaluates and does not expand.

A definition (of a constant, a predicate, a function by recursion, a datatype or a type cut out
of another) adds equations or rules without a proof. They are not listed as assumptions, since the
loader accepts only definitions of a safe form. A type definition counts as a citation of the
theorem that the new type is not empty. ``docs/trust.md`` says what this leaves to be trusted.

The report is made in one Python process per theory, by the code it reports on. It is an account
of what the library assumes, not a defence against a hostile theory file or macro.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import importlib
import json
import multiprocessing
import os
import sys
from collections import Counter
from dataclasses import asdict, dataclass, field, replace
from pathlib import Path
from typing import Iterable, Mapping, Sequence

import holpy
from holpy._paths import library_dir
from holpy.kernel import theory
from holpy.kernel.report import ProofReport
from holpy.kernel.term import Term
from holpy.kernel.type import Type
from holpy.logic import basic, context
from holpy.server import items, server

#: the theory whose axioms are the rules of the logic
BASE_LOGIC = "logic_base"

#: item types that add a constant or type together with its defining rules
DEFINITIONS = frozenset({"def", "def.ind", "def.pred", "type.ind", "type.def"})


@dataclass(frozen=True)
class Fact:
    """A theorem of a theory, with what its own proof uses.

    Parameters
    ----------
    theory, name : str
        Where it is stored and its name.
    kind : str
        ``proved``, ``definition`` (a rule that a definition adds), ``axiom``, ``noproof``,
        ``sorry`` (the proof has an open step) or ``failed`` (the kernel refuses the proof).
    cites : tuple of str
        The theorems that the proof uses, as ``theory.name``.
    oracles : tuple of str
        The macros that the kernel evaluated without expanding them.
    speaks_of : tuple of str
        The constants and types in the statement and, followed at the types they have in it, in
        the definitions behind it. An overloaded constant has the name that the theory gives it
        at its type, such as ``nat_plus``, or ``_plus`` at a type variable; a type is written
        ``type nat``. What the definition of a type speaks of is not included.
    defines : tuple of str
        For a rule of a definition, the constants and types that the definition adds.
    """

    theory: str
    name: str
    kind: str
    cites: tuple[str, ...] = ()
    oracles: tuple[str, ...] = ()
    speaks_of: tuple[str, ...] = ()
    defines: tuple[str, ...] = ()

    @property
    def key(self) -> str:
        return f"{self.theory}.{self.name}"


def _names(item: items.Item) -> list[str]:
    """The names of the theorems that an item adds."""
    return [ext.name for ext in item.get_extension() if ext.is_theorem()]


def _speaks_of(prop: Term, used: dict[tuple[str, Type], list[tuple[str, Type]]]
               ) -> tuple[str, ...]:
    """The constants and types that a statement speaks of, as :attr:`Fact.speaks_of` has them.
    ``used`` keeps, for the next call, what the definition of a constant at a type uses."""
    names: set[str] = set()
    types = set(items.subterm_types(prop))
    consts = [(c.name, c.T) for c in prop.get_consts()]
    seen = set(consts)
    for c in consts:  # grows while we read it
        names.add(theory.thy.get_overload_const_name(*c))
        types.add(c[1])
        if c not in used:
            try:
                found = items.defining_consts(*c)
            except items.ItemException:  # defined at some instances of this type only
                names.add("_" + c[0])
                continue
            if not found:  # it can still get a definition, in this theory or a later one
                continue
            used[c] = found
        new = [d for d in used[c] if d not in seen]
        seen.update(new)
        consts.extend(new)
    todo = list(types)
    for T in todo:
        if T.is_tconst():
            names.add("type " + T.name)
            todo.extend(A for A in T.args if A not in types)
            types.update(T.args)
    return tuple(sorted(names))


def _defines(item: items.Item) -> tuple[str, ...]:
    """The constants and types that a definition adds, with the same names."""
    return tuple("type " + ext.name if ext.is_tconst() else
                 theory.thy.get_overload_const_name(ext.name, ext.T)
                 for ext in item.get_extension() if ext.is_tconst() or ext.is_constant())


def _replay(item: items.Theorem) -> tuple[str, ProofReport]:
    """Check the stored proof of ``item`` in the current theory: its kind and the report."""
    report = ProofReport()
    try:
        context.set_context(None, vars=item.vars)
        state = server.parse_proof(copy.deepcopy(item.proof), check=False)
        th = theory.check_proof(state.prf, rpt=report)
        if th is None or not th.can_prove(item.get_extension()[0].th):
            return "failed", report
    except Exception:  # whatever goes wrong, there is no proof
        return "failed", report
    return ("sorry" if report.gaps else "proved"), report


def facts_of(theory_name: str) -> list[Fact]:
    """Replay every proof of one theory and return its theorems in the order they are stored.

    A proof is replayed in the theory as it is before the theorem, so it can cite only what comes
    earlier. The current theory is replaced.
    """
    basic.load_theory(theory_name, limit="start")
    owner: dict[str, list[str]] = {}  # two theories may store the same theorem under one name
    for nm in basic.get_import_order(basic.load_json_data(theory_name)["imports"]):
        for item in basic.load_theory_cache(nm)["content"]:
            if item.error is None:
                for th_name in _names(item):
                    owner.setdefault(th_name, []).append(f"{nm}.{th_name}")

    def keys(names: Iterable[str]) -> tuple[str, ...]:
        return tuple(sorted({key for name in names for key in owner[name]}))

    used: dict[tuple[str, Type], list[tuple[str, Type]]] = {}
    out: list[Fact] = []
    for raw in basic.load_json_data(theory_name)["content"]:
        item = items.parse_item(raw)
        if item.error is not None:
            # not part of the theory: the loader leaves the item out as well
            if item.ty in ("thm", "thm.ax"):
                out.append(Fact(theory_name, item.name, "failed"))
            continue
        names = _names(item)
        before = len(out)
        if item.ty == "thm.ax":
            out.append(Fact(theory_name, item.name, "axiom"))
        elif item.ty == "thm" and not item.proof:
            out.append(Fact(theory_name, item.name, "noproof"))
        elif item.ty == "thm":
            kind, report = _replay(item)
            out.append(Fact(theory_name, item.name, kind, keys(report.th_names),
                            tuple(sorted(report.macros_eval))))
        elif names:
            # an item type this module does not know is no definition until someone says so
            kind = "definition" if item.ty in DEFINITIONS else "axiom"
            cites = keys([item.witness]) if item.ty == "type.def" else ()
            out += [Fact(theory_name, name, kind, cites) for name in names]
        theory.thy.unchecked_extend(item.get_extension())
        defines = _defines(item) if item.ty in DEFINITIONS else ()
        out[before:] = [replace(f, defines=defines, speaks_of=_speaks_of(
            theory.thy.get_theorem(f.name, svar=False).prop, used)) for f in out[before:]]
        for name in names:
            owner.setdefault(name, []).append(f"{theory_name}.{name}")
    return out


def _start(path: Sequence[str], modules: Sequence[str]) -> None:
    """Prepare a worker process: where theories are, and the modules that define macros."""
    for directory in reversed(path):
        holpy.add_theory_path(directory)
    sys.path.insert(0, os.getcwd())
    for module in modules:
        importlib.import_module(module)


def _program_hash(modules: Sequence[str]) -> str:
    """A hash of the holpy sources and of the macro modules, since a replay depends on both."""
    digest = hashlib.sha256()
    root = Path(__file__).resolve().parent
    files = sorted(root.rglob("*.py"))
    files += [Path(f) for m in modules if (f := importlib.import_module(m).__file__)]
    for file in files:
        digest.update(file.read_bytes())
    return digest.hexdigest()


@dataclass
class Library:
    """The theorems of some theories and of everything these import."""

    facts: dict[str, Fact] = field(default_factory=dict)
    #: per theory, the hash of what its facts were computed from
    hashes: dict[str, str] = field(default_factory=dict)

    @classmethod
    def read(cls, theories: Sequence[str], *, jobs: int = 1, path: Sequence[str] = (),
             modules: Sequence[str] = (), saved: Path | None = None) -> Library:
        """Replay ``theories`` and all that they import.

        Parameters
        ----------
        theories : sequence of str
            Names of theories.
        jobs : int
            Number of processes. Each theory gets a process of its own.
        path : sequence of str
            Directories to search for theories before the bundled library.
        modules : sequence of str
            Python modules that define macros which the theories use.
        saved : Path, optional
            A file to keep the result in. A theory in it is not replayed again as long as the
            theory, all it imports, the holpy sources and ``modules`` are the same.
        """
        _start(path, modules)
        order = basic.get_import_order(list(theories))
        program = _program_hash(modules)
        hashes: dict[str, str] = {}
        for nm in order:
            digest = hashlib.sha256(program.encode())
            for dep in basic.get_import_order([nm]):
                digest.update(Path(basic.user_file(dep)).read_bytes())
            hashes[nm] = digest.hexdigest()

        old = cls.load(saved) if saved is not None and saved.exists() else cls()
        todo = [nm for nm in order if old.hashes.get(nm) != hashes[nm]]
        found = {nm: [f for f in old.facts.values() if f.theory == nm]
                 for nm in order if nm not in todo}
        if todo:
            # a fresh process per theory: what one replay leaves behind cannot help the next
            with multiprocessing.get_context("spawn").Pool(
                    min(jobs, len(todo)), _start, (tuple(path), tuple(modules)),
                    maxtasksperchild=1) as pool:
                found.update(zip(todo, pool.map(facts_of, todo, chunksize=1)))
        out = cls({f.key: f for nm in order for f in found[nm]}, hashes)
        if saved is not None:  # with the theories that this call did not ask for
            cls({**{k: f for k, f in old.facts.items() if f.theory not in hashes}, **out.facts},
                {**old.hashes, **hashes}).save(saved)
        return out

    def save(self, file: Path) -> None:
        """Write the facts to a JSON file, for :meth:`load`."""
        file.write_text(json.dumps({"hashes": self.hashes,
                                    "facts": [asdict(f) for f in self.facts.values()]}),
                        encoding="utf-8")

    @classmethod
    def load(cls, file: Path) -> Library:
        """Read a file that :meth:`save` wrote."""
        data = json.loads(file.read_text(encoding="utf-8"))
        facts = [Fact(**{k: tuple(v) if isinstance(v, list) else v for k, v in f.items()})
                 for f in data["facts"]]
        return cls({f.key: f for f in facts}, data["hashes"])

    def closure(self, key: str) -> dict[str, str | None]:
        """Every theorem that ``key`` rests on, itself included, each with the theorem that cites
        it on a shortest way from ``key`` (None for ``key``)."""
        parent: dict[str, str | None] = {key: None}
        todo = [key]
        for k in todo:  # grows while we read it: breadth first
            for cited in self.facts[k].cites:
                if cited not in parent:
                    parent[cited] = k
                    todo.append(cited)
        return parent

    def groups(self, key: str) -> dict[str, list[str]]:
        """What ``key`` rests on: ``{group: theorems}``, with the groups of the module docstring.
        Empty for a theorem that is proved from definitions alone."""
        out: dict[str, list[str]] = {}
        for k in self.closure(key):
            for group in own_groups(self.facts[k]):
                out.setdefault(group, []).append(k)
        return {g: sorted(out[g]) for g in sorted(out, key=_rank)}

    def way(self, key: str, target: str) -> list[str]:
        """A shortest chain of citations from ``key`` to ``target``."""
        parent = self.closure(key)
        chain: list[str] = []
        at: str | None = target
        while at is not None:
            chain.append(at)
            at = parent[at]
        return chain[::-1]

    def change(self, rule: str) -> Change:
        """What a change of the definition with the rule ``rule`` touches."""
        fact = self.facts[rule]
        rules = {k for k, f in self.facts.items()
                 if f.theory == fact.theory and f.kind == "definition" and f.defines == fact.defines}
        users: dict[str, list[str]] = {}
        for k, f in self.facts.items():
            for cited in f.cites:
                users.setdefault(cited, []).append(k)
        rests = _reach(rules, users)
        # `speaks_of` goes through the definitions of constants. Two things are left. A type means
        # something else when its definition does. And an overloaded constant at a type variable,
        # `_plus`, stands for every instance, `nat_plus`. (A name that only ends so gives a
        # statement too many, never one too few.)
        everywhere = {n for f in self.facts.values() for n in f.speaks_of if n.startswith("_")}
        definitions = [f for f in self.facts.values() if f.kind == "definition"]
        changed: set[str] = set(fact.defines) | {
            n for n in everywhere if any(name.endswith(n) for name in fact.defines)}
        while True:
            new = {n for f in definitions if changed & set(f.speaks_of) for name in f.defines
                   for n in ([name] if name.startswith("type ") else
                             [e for e in everywhere if name.endswith(e)])} - changed
            if not new:
                break
            changed |= new
        proofs = {k for r in rules for k in users.get(r, ())}
        return Change(sorted(rules), sorted(proofs), sorted(rests - rules), sorted(
            k for k, f in self.facts.items() if k not in rules and changed & set(f.speaks_of)))


def _reach(start: Iterable[str], graph: Mapping[str, Iterable[str]]) -> set[str]:
    """Everything that ``graph`` leads to from ``start``."""
    seen: set[str] = set()
    todo = list(start)
    while todo:
        for k in graph.get(todo.pop(), ()):
            if k not in seen:
                seen.add(k)
                todo.append(k)
    return seen


@dataclass(frozen=True)
class Change:
    """What a change of one definition touches.

    A proof that cites no rule of the definition is as valid after the change as before it:
    the kernel lets a proof use a definition only through its rules. So ``proofs`` are all that
    can break. The other direction needs more care. A statement in ``statements`` says something
    else after the change, also when its proof still runs.
    """

    rules: list[str]       #: the rules of the definition
    proofs: list[str]      #: the proofs that cite one of them
    rests: list[str]       #: the theorems that rest on the rules, through any number of proofs
    statements: list[str]  #: the statements that speak of the constant, through any definitions


def describe_change(lib: Library, rule: str) -> str:
    """The account of :meth:`Library.change`, for reading."""
    change = lib.change(rule)
    rests = set(change.rests)
    silent = [k for k in change.statements
              if lib.facts[k].kind == "proved" and k not in rests]
    taken = [k for k in change.statements if lib.facts[k].kind in ("noproof", "axiom")]

    def listed(text: str, keys: list[str]) -> list[str]:
        return [f"  {text} ({len(keys)})"] + ["    " + k for k in keys]

    return "\n".join([
        f"{', '.join(lib.facts[rule].defines)}: defined by {', '.join(change.rules)}",
        f"  {len(change.rests)} theorems rest on this definition",
        f"  {len(change.statements)} statements speak of it, directly or through other definitions",
        *listed("proofs to check again, no other can break", change.proofs),
        *listed("still proved, but the statement means something else", silent),
        *listed("taken without a proof, and the statement means something else", taken)])


def own_groups(fact: Fact) -> list[str]:
    """The groups that a theorem is in for its own part, without what it cites."""
    from holpy.pyproof.imports import import_of
    out = ["oracle:" + name for name in fact.oracles]
    if fact.kind == "noproof":
        source = import_of(fact.theory, fact.name)
        out.append("import:" + source["source"] if source else "unproved")
    elif fact.kind not in ("proved", "definition"):
        out.append(fact.kind)
    return out


def _rank(group: str) -> tuple[int, str]:
    order = ("failed", "sorry", "unproved", "oracle", "import", "axiom")
    return order.index(group.split(":")[0]), group


def is_logic(key: str) -> bool:
    """Whether an axiom belongs to the logic itself."""
    return key.split(".", 1)[0] == BASE_LOGIC


def describe(lib: Library, key: str) -> str:
    """The full account of one theorem."""
    from holpy.pyproof.imports import import_of
    from holpy.pyproof.trust import certificate_status
    fact = lib.facts[key]
    kind = {"noproof": "stored without a proof", "sorry": "its proof has an open step",
            "failed": "the kernel refuses its proof", "definition": "part of a definition",
            }.get(fact.kind, fact.kind)
    lines = [f"{key}: {kind}"]
    groups = lib.groups(key)
    for group, members in groups.items():
        if group == "axiom":
            logic = [k for k in members if is_logic(k)]
            members = [k for k in members if not is_logic(k)]
            if logic:
                lines.append(f"  axioms of the logic ({len(logic)}): "
                             + ", ".join(k.split(".", 1)[1] for k in logic))
            if not members:
                continue
        lines.append(f"  {group} ({len(members)})")
        for k in members:
            text = f"    {k}"
            if group.startswith("import:"):
                source = import_of(*k.split(".", 1))
                status, why = certificate_status(*k.split(".", 1), source["source"])
                name = f" = {source['name']}" if source.get("name") else ""
                text += f"{name} [certificate {status}{': ' + why if why else ''}]"
            chain = lib.way(key, k)
            if len(chain) > 2:
                text += "  through " + ", ".join(chain[1:-1])
            lines.append(text)
    closure = lib.closure(key)
    if fact.kind in ("proved", "sorry"):
        n = Counter(lib.facts[k].kind for k in closure if k != key)
        lines.append(f"  the proof uses {n['proved']} other proved theorems "
                     f"and {n['definition']} rules of definitions")
    return "\n".join(lines)


def verdict(groups: Iterable[str]) -> str:
    """The least trusted thing in ``groups``: ``open`` (an open step, a missing or a refused
    proof), ``oracle``, ``import``, or ``kernel`` when only axioms are left."""
    kinds = {g.split(":")[0] for g in groups}
    if kinds & {"failed", "sorry", "unproved"}:
        return "open"
    return "oracle" if "oracle" in kinds else "import" if "import" in kinds else "kernel"


def summary(lib: Library, theories: Sequence[str]) -> str:
    """One line per theory: how many of its theorems rest on what, counted once each by
    :func:`verdict`; then what the theorems rest on, with the number that does."""
    columns = ("kernel", "import", "oracle", "open")
    lines = [f"{'theory':<24}{'theorems':>9}" + "".join(f"{c:>8}" for c in columns)]
    total: Counter[str] = Counter()
    users: Counter[str] = Counter()
    axioms: Counter[str] = Counter()
    for nm in theories:
        count: Counter[str] = Counter()
        for fact in lib.facts.values():
            if fact.theory != nm or fact.kind in ("definition", "axiom"):
                continue
            groups = lib.groups(fact.key)
            count[verdict(groups)] += 1
            users.update(g for g in groups if g != "axiom")
            axioms.update(k for k in groups.get("axiom", ()) if not is_logic(k))
        total += count
        lines.append(f"{nm:<24}{sum(count.values()):>9}" + "".join(f"{count[c]:>8}" for c in columns))
    lines.append(f"{'total':<24}{sum(total.values()):>9}" + "".join(f"{total[c]:>8}" for c in columns))
    lines += ["", "kernel: proved from definitions and axioms by kernel steps alone",
              "import: also rests on a statement that another prover proves",
              "oracle: also rests on a step that an oracle decided",
              "open:   rests on something that is not proved"]
    if users or axioms:
        lines += ["", "theorems that rest on"]
        lines += [f"{n:>8}  {g}" for g, n in sorted(users.items(), key=lambda gn: _rank(gn[0]))]
        lines += [f"{n:>8}  axiom {k}" for k, n in sorted(axioms.items())]
    return "\n".join(lines)


def forbidden(lib: Library, keys: Iterable[str], groups: Sequence[str]) -> list[str]:
    """Which of the theorems ``keys`` rest on one of ``groups``, each with one reason. A group
    may be given without its part after the colon: ``oracle`` stands for every oracle."""
    return [f"{key} rests on {g}: {members[0]}"
            for key in keys for g, members in lib.groups(key).items()
            if g in groups or g.split(":")[0] in groups]


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m holpy.trust", description="Say what the stored theorems rest on.")
    parser.add_argument("theories", nargs="*", metavar="THEORY",
                        help="theories to report on (default: every bundled theory)")
    parser.add_argument("--theorem", action="append", default=[], metavar="THEORY.NAME",
                        help="give the full account of this theorem (repeatable)")
    parser.add_argument("--change", action="append", default=[], metavar="THEORY.RULE",
                        help="say what a change of the definition with this rule touches in the "
                             "theories (repeatable)")
    parser.add_argument("--forbid", action="append", default=[], metavar="GROUP",
                        help="exit with 1 if a reported theorem rests on this group, such as oracle, "
                             "oracle:z3, import, axiom or sorry (repeatable)")
    parser.add_argument("--path", action="append", default=[], metavar="DIR",
                        help="a directory with theories of your own (repeatable)")
    parser.add_argument("--import", action="append", default=[], metavar="MODULE", dest="modules",
                        help="a Python module that defines macros of your theories (repeatable)")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--save", type=Path, metavar="FILE",
                        help="keep the result in FILE and replay only what has changed since")
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if any("." not in key for key in args.theorem + args.change):
        parser.error("--theorem and --change take the theory and the name, such as logic.conj_comm")

    path = [str(Path(p).expanduser().resolve()) for p in args.path]
    theories = args.theories or list(dict.fromkeys(k.split(".", 1)[0] for k in args.theorem)) \
        or sorted(p.stem for p in Path(library_dir()).glob("*.json"))
    _start(path, args.modules)
    missing = []
    for nm in theories:
        try:
            holpy.find_theory(nm)
        except FileNotFoundError:
            missing.append(nm)
    if missing:
        parser.error("no such theory: " + ", ".join(missing))

    lib = Library.read(theories + [k.split(".", 1)[0] for k in args.theorem], jobs=args.jobs,
                       path=path, modules=args.modules, saved=args.save)
    unknown = [key for key in args.theorem + args.change if key not in lib.facts]
    if unknown:
        parser.error("no such theorem: " + ", ".join(unknown))
    if any(lib.facts[key].kind != "definition" for key in args.change):
        parser.error("--change takes a rule of a definition, such as realset.sup_def")
    if args.theorem or args.change:
        print("\n\n".join([describe(lib, key) for key in args.theorem]
                          + [describe_change(lib, key) for key in args.change]))
    else:
        print(summary(lib, theories))
    keys = args.theorem or [k for k, f in lib.facts.items() if f.theory in theories]
    bad = forbidden(lib, keys, args.forbid)
    if bad:
        print("\n" + "\n".join(bad), file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
