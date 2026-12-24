import Lean
/-!
Checks compiled certificates and prints, as one line of JSON, each statement in HolPy's
canonical text (`holpy/certificates/canon.py`), and the exact definition of every constant they
use. Which definitions are accepted is for HolPy to say (`holpy/library/meta/lean_constants.json`). Run as a program of its own:

    lake env lean --run Audit.lean [module]

It reads the compiled files of `HolPy.*` as data. None of their notation, tactics or options is
active here, so they cannot change what is checked or printed. Every definition and proof in
them goes through Lean's kernel again; Mathlib's compiled files are taken as they are.

Compiling `HolPy.*` is another matter: Lean files can run any code while they are compiled.
Compile on one machine and audit on another if those files have not been read.
-/
open Lean

/-- Everything there is, and Mathlib alone. -/
structure Env where
  all : Environment
  mathlib : Environment

/-- The Lean constant each HolPy constant was read as, and that constant's exact definition. -/
abbrev Readings := Std.HashMap (String × String) (Name × String)

abbrev M := ReaderT Env (StateT Readings (Except String))

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Names come from files that are not trusted; only plain ones may reach the output. -/
def plain (s : String) : Except String String :=
  if !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '\'' then .ok s
  else .error "a name with unusual characters"

/-- `Prop` is `bool`, `→` is `fun`, a type variable is `(V a)`. Anything else is refused. -/
partial def typeText : Expr → Except String String
  | .mdata _ t => typeText t
  | .sort .zero => return "(T bool)"
  | .const ``Nat [] => return "(T nat)"
  | .const `Real [] => return "(T real)"
  | .app (.const `Set [.zero]) a => return s!"(T set {← typeText a})"
  | .forallE _ a b _ => do
    if b.hasLooseBVars then throw "dependent type"
    return s!"(T fun {← typeText a} {← typeText b})"
  | .fvar ⟨.str .anonymous a⟩ => return s!"(V {← plain a})"
  | t => throw s!"type outside the vocabulary: {t}"

def isNonempty : Expr → Bool
  | .app (.const ``Nonempty _) _ => true
  | _ => false

/-- Apply a constant's type to its type and `Nonempty` arguments; the rest of the arguments.
A type argument must show in the constant's own type, or the text would not mention it. -/
partial def constType (ty : Expr) (args : List Expr) : Except String (Expr × List Expr) :=
  match ty, args with
  | .forallE _ (.sort (.succ .zero)) b _, a :: rest =>
    if (result b).hasLooseBVar 0 then constType (b.instantiate1 a) rest
    else throw "hidden type argument"
  | .forallE _ d b .instImplicit, a :: rest =>
    if isNonempty d then constType (b.instantiate1 a) rest
    else throw s!"instance argument {d}"
  | _, _ => return (ty, args)
where
  /-- The type below further type and instance arguments, with variable 0 still variable 0. -/
  result (b : Expr) : Expr := match b with
    | .forallE _ (.sort (.succ .zero)) c _ => (result c).instantiate1 (.sort .zero)
    | .forallE _ _ c .instImplicit => (result c).instantiate1 (.sort .zero)
    | b => b

/-- The three constants of HolPy's kernel. No obligation speaks about them, since every
obligation is stated with them, so they must be exactly `x = y`, `p → q` and `∀ x, p x`. -/
def logic : String → Option (Expr × Expr)
  | "equals" => some (
      .forallE `a type (pi (.bvar 0) (pi (.bvar 1) prop)) .implicit,
      .lam `a type (fn (.bvar 0) (fn (.bvar 1)
        (mkApp3 (.const ``Eq [.succ .zero]) (.bvar 2) (.bvar 1) (.bvar 0)))) .implicit)
  | "implies" => some (pi prop (pi prop prop), fn prop (fn prop (pi (.bvar 1) (.bvar 1))))
  | "all" => some (
      .forallE `a type (pi (pi (.bvar 0) prop) prop) .implicit,
      .lam `a type (fn (pi (.bvar 0) prop) (pi (.bvar 1) (.app (.bvar 1) (.bvar 0)))) .implicit)
  | _ => none
where
  type := .sort (.succ .zero)
  prop := .sort .zero
  pi (a b : Expr) : Expr := .forallE `x a b .default
  fn (a b : Expr) : Expr := .lam `x a b .default

/-- A definition's term in full, with every implicit argument and no notation. It may use
Mathlib's constants only: one of ours would hide a further definition. -/
partial def exactText (mathlib : Environment) (t : Expr) : Except String String := do
  let go := exactText mathlib
  match t with
  | .mdata _ t => go t
  | .bvar n => return s!"#{n}"
  | .sort l => return s!"(Sort {l})"
  | .lit (.natVal n) => return s!"{n}"
  | .const n us =>
    unless (mathlib.find? n).isSome do throw s!"defined through {n}, which is not Mathlib's"
    return if us.isEmpty then s!"{n}" else s!"{n}.{us}"
  | .lam _ d b _ => return s!"(fun {← go d} => {← go b})"
  | .forallE _ d b _ => return s!"({← go d} -> {← go b})"
  | .app .. => return s!"({" ".intercalate (← (t.getAppFn :: t.getAppArgs.toList).mapM go)})"
  | .proj s i e => return s!"(proj {s} {i} {← go e})"
  | t => throw s!"definition with {t}"

partial def termText (t : Expr) : M String := do
  match t with
  | .mdata _ t => termText t
  | .bvar n => return s!"(B {n})"
  | .lam _ d b _ => return s!"(L {← typeText d} {← termText b})"
  | .const .. | .app .. =>
    let mut args := t.getAppArgs.toList
    let mut out := ""
    if let .const n us := t.getAppFn then
      let (c, special) ← match n with
        | .str (.str .anonymous "HolPy") c => pure (c, false)
        | .str (.str (.str .anonymous "HolPy") c) _ => pure (c, true)
        | _ => throw s!"constant outside the vocabulary: {n}"
      let c ← plain c
      let some info := (← read).all.find? n | throw "unknown constant"
      -- a constant with universe levels could mean different things under one name
      unless us.isEmpty do throw s!"{c} has universe levels"
      if let some (type, value) := logic c then
        unless !special && info.type == type && info.value? == some value do
          throw s!"{c} is not Lean's own"
      let (ty, rest) ← constType info.type args
      let tyText ← typeText ty
      -- its obligations are proved for all types at once, so it must be one constant
      if special && tyText.contains "(V " then throw s!"{c} is read type by type at {tyText}"
      -- one Lean constant per HolPy constant: `c` alone, or `c.x` with one `x` per type
      let known ← get
      if known.contains (c, "") == special && (special || known.any fun (c', _) _ => c' == c) then
        throw s!"{c} is read both as one constant and type by type"
      let key := (c, if special then tyText else "")
      match known[key]? with
      | some (n', _) => if n' != n then throw s!"{c} has two readings at {tyText}"
      | none =>
        let .defnInfo d := info | throw s!"{c} is not a definition"
        let mathlib := (← read).mathlib
        let exact := s!"{← exactText mathlib d.type} := {← exactText mathlib d.value}"
        set (known.insert key (n, exact))
      args := rest
      out := s!"(C {c} {tyText})"
    else out ← termText t.getAppFn
    for a in args do out := s!"(A {out} {← termText a})"
    return out
  | t => throw s!"term outside the vocabulary: {t}"

/-- In front of a statement only type variables may stand, and that they are nonempty. -/
partial def statementText (t : Expr) (bound : List Expr) : M String :=
  match t with
  | .forallE n (.sort (.succ .zero)) b _ =>
    if bound.contains (.fvar ⟨n⟩) then throw s!"type variable {n} twice"
    else statementText (b.instantiate1 (.fvar ⟨n⟩)) (.fvar ⟨n⟩ :: bound)
  | .forallE _ (.app (.const ``Nonempty _) x) b _ =>
    if !bound.contains x then throw "unexpected hypothesis"
    else statementText (b.instantiate1 (.fvar ⟨`inst⟩)) bound
  | .forallE .. => throw "unexpected hypothesis"
  | t => termText t

/-- The theorem a proof consists of: one, applied without the help of another theorem, perhaps
read as an equation of propositions or from right to left. -/
partial def theoremOf (env : Environment) (proof : Expr) : Option Name :=
  match proof with
  | .mdata _ e => theoremOf env e
  | .lam _ _ b _ => theoremOf env b
  | _ => match proof.getAppFn, proof.getAppArgs with
    | .const ``propext _, #[_, _, h] => theoremOf env h
    | .const ``Iff.symm _, #[_, _, h] => theoremOf env h
    | .const n _, args => if args.any (·.getUsedConstants.any fun d =>
        env.find? d matches some (.thmInfo _)) then none else some n
    | _, _ => none

/-- All constants that `todo` rests on, through every definition and proof. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen else
    let used := (env.find? n).elim [] fun c => c.getUsedConstantsAsSet.toList
    closure env (used ++ rest) (seen.insert n)

def moduleOf (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).elim .anonymous fun i => env.header.moduleNames[i.toNat]!

def main (args : List String) : IO UInt32 := do
  let target := (args.head?.getD "HolPy.Statements").toName
  initSearchPath (← findSysroot)
  let mathlib ← importModules #[`Mathlib] {}
  let all ← importModules #[target] {}
  let ours := all.constants.map₁.fold (init := ({} : Std.HashMap Name ConstantInfo)) fun m n c =>
    let mod := moduleOf all n
    if (`HolPy).isPrefixOf mod && mod != `HolPy.Tactic then m.insert n c else m
  let env : Environment := .ofKernelEnv (← mathlib.toKernelEnv.replay ours)
  let certs := (ours.toArray.qsort fun a b => a.1.toString < b.1.toString).filterMap fun
    | (.str (.str .anonymous "Cert") key, c) => some (key, c)
    | _ => none
  let badAxioms (ns : List Name) := (closure env ns {}).toList.filter fun d =>
    !allowedAxioms.contains d && (env.find? d matches some (.axiomInfo _) | none)
  -- once for all; one by one only to say whose fault it is
  let anyBad := !(badAxioms (certs.toList.map fun (_, c) => c.name)).isEmpty
  let mut names : Readings := {}
  let mut certs' : List (String × Json) := []
  let mut failed : List (String × Json) := []
  for (key, c) in certs do
    let res : Except String (String × _) := do
      let _ ← plain key
      let .thmInfo info := c | throw "not a theorem"
      unless info.levelParams.isEmpty do throw "has universe levels"
      if anyBad then
        let axs := badAxioms [c.name]
        unless axs.isEmpty do throw s!"rests on {axs}"
      ((statementText info.type []).run ⟨env, mathlib⟩).run names
    match res with
    | .error e => failed := (key, .str e) :: failed
    | .ok (text, names') =>
      names := names'
      -- anything of ours in the proof that is not in the statement makes the proof ours
      let used := (c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)
      let bridge := used.filter fun d => ours.contains d && !c.type.getUsedConstants.contains d
      let cited := bridge.flatMap fun b => (ours.get! b).getUsedConstantsAsSet.toList
      certs' := (key, .mkObj [("text", .str text), ("ours", .bool !bridge.isEmpty),
        ("is", .str (((c.value? (allowOpaque := true)).bind (theoremOf env)).elim "" (·.toString))),
        ("cites", .arr (cited.toArray.map fun n => .str n.toString))]) :: certs'
  -- the result is the last line, and JSON, so that no name or message can pass for another
  IO.println ""
  IO.println (Json.mkObj [("proved", .mkObj certs'), ("failed", .mkObj failed),
    ("read", .arr (names.toArray.map fun (_, n, exact) => .arr #[.str n.toString, .str exact]))]
    ).compress
  return if failed.isEmpty then 0 else 1
