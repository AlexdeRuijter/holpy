import Lean
/-!
Checks compiled certificates and prints each statement in HolPy's canonical text
(`holpy/certificates/canon.py`). Run as a program of its own:

    lake env lean --run Audit.lean [module]

It reads the compiled files of `HolPy.*` as data. None of their notation, tactics or options is
active here, so they cannot change what is checked or printed. Every definition and proof in
them goes through Lean's kernel again; Mathlib's compiled files are taken as they are.
-/
open Lean

abbrev M := ReaderT Environment (StateT (Std.HashMap (String × String) Name) (Except String))

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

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
  | .fvar id => return s!"(V {id.name})"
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
      let some info := (← read).find? n | throw s!"unknown constant {n}"
      let (ty, rest) ← constType (info.type.instantiateLevelParams info.levelParams us) args
      let tyText ← typeText ty
      -- one Lean constant per HolPy constant: `c` alone, or `c.x` with one `x` per type
      let known ← get
      if known.contains (c, "") == special && (special || known.any fun (c', _) _ => c' == c) then
        throw s!"{c} is read both as one constant and type by type"
      let key := (c, if special then tyText else "")
      if known.getD key n != n then throw s!"{c} has two readings at {tyText}"
      set (known.insert key n)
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
  let mut names := {}
  let mut bad := 0
  for (key, c) in certs do
    let res : Except String (String × _) := do
      let .thmInfo info := c | throw "not a theorem"
      if anyBad then
        let axs := badAxioms [c.name]
        unless axs.isEmpty do throw s!"rests on {axs}"
      ((statementText info.type []).run env).run names
    match res with
    | .error e => IO.println s!"FAIL {key} {e}"; bad := bad + 1
    | .ok (text, names') =>
      names := names'
      let bridge := c.getUsedConstantsAsSet.toList.filter (moduleOf all · == `HolPy.Bridge)
      let cited := bridge.flatMap fun b => (ours.get! b).getUsedConstantsAsSet.toList
      IO.println s!"CERT {key} {text}"
      IO.println s!"FROM {key} {if bridge.isEmpty then "mathlib" else "bridge"} {cited}"
  IO.println s!"END {bad}"
  return if bad == 0 then 0 else 1
