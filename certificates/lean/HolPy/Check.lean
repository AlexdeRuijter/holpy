import Lean
/-!
Reads a proved Lean statement back in HolPy's canonical text (`holpy/certificates/canon.py`).

A certified statement is built from `HolPy.*` constants only, one per HolPy constant, so the
text needs no translation: it must equal, character for character, the text HolPy prints for
its own statement. This file and `Vocabulary.lean` are what a reader has to trust, besides
Lean itself.

Naming: `HolPy.plus.real` stands for HolPy's constant `plus`; the last part tells overloads
apart and is only a label, because the constant's type is printed and compared too.
-/
open Lean Meta Elab Command

namespace HolPyCheck

/-- `Prop` is `bool`, `→` is `fun`, a type variable is `(V a)`. Anything else is refused. -/
partial def typeText (t : Expr) : MetaM String := do
  match t.consumeMData with
  | .sort .zero => return "(T bool)"
  | .const ``Nat _ => return "(T nat)"
  | .const `Real _ => return "(T real)"
  | .app (.const `Set _) a => return s!"(T set {← typeText a})"
  | .forallE _ a b _ =>
    if b.hasLooseBVars then throwError "dependent type {t}"
    return s!"(T fun {← typeText a} {← typeText b})"
  | .fvar id => return s!"(V {(← id.getUserName).eraseMacroScopes})"
  | _ => throwError "type outside the vocabulary: {t}"

/-- Strip the type and instance arguments of a vocabulary constant; the type it has there. -/
partial def constType (ty : Expr) (args : List Expr) : MetaM (Expr × List Expr) := do
  match ty with
  | .forallE _ d b bi =>
    if d.isSort && !d.isProp || bi.isInstImplicit then
      match args with
      | a :: rest => constType (b.instantiate1 a) rest
      | [] => throwError "missing type argument"
    else return (ty, args)
  | _ => return (ty, args)

partial def termText (t : Expr) : MetaM String := do
  match t.consumeMData with
  | .bvar n => return s!"(B {n})"
  | .lam _ d b _ => return s!"(L {← typeText d} {← termText b})"
  | t@(.app ..) | t@(.const ..) =>
    match t.getAppFn with
    | .const n us =>
      let `HolPy :: c :: _ := n.components | throwError "constant outside the vocabulary: {n}"
      let info ← getConstInfo n
      let (ty, args) ← constType (info.type.instantiateLevelParams info.levelParams us)
        t.getAppArgs.toList
      let mut out := s!"(C {c.toString (escape := false)} {← typeText ty})"
      for a in args do out := s!"(A {out} {← termText a})"
      return out
    | f =>
      let mut out ← termText f
      for a in t.getAppArgs do out := s!"(A {out} {← termText a})"
      return out
  | t => throwError "term outside the vocabulary: {t}"

/-- The axioms Lean's own library rests on. `sorryAx` and `native_decide`'s are not here. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#holpy_cert "theory.name" thm` prints one `CERT` line for a proved statement. -/
elab "#holpy_cert " key:str thm:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo thm
  let .thmInfo info ← getConstInfo n | throwError "{n} is not a theorem"
  let bad := (← collectAxioms n).filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do throwError "{n} uses axioms {bad}"
  -- only type variables, each nonempty, may stand in front of the statement
  let text ← forallTelescope info.type fun xs body => do
    for x in xs do
      let ty ← inferType x
      unless ty == .sort (.succ .zero) || ty.isAppOfArity ``Nonempty 1 do
        throwError "unexpected hypothesis {ty}"
    termText body
  logInfo m!"CERT {key.getString} OK {text}"

end HolPyCheck

/-- Unfold the vocabulary, so that the goal is the statement in ordinary Mathlib terms. -/
elab "holpy_unfold" : tactic => Tactic.liftMetaTactic1 fun g => do
  let isVoc := fun n => n.getRoot == `HolPy
  let t ← instantiateMVars (← g.getType)
  let t' ← Core.betaReduce (← deltaExpand t isVoc)
  g.replaceTargetDefEq t'

/-- The only proof an "exact" import may have: the named theorem, as it stands, up to the
order of variables and hypotheses. Takes names, never tactics. -/
macro "holpy_exact " n:ident : tactic =>
  `(tactic| (holpy_unfold; first
    | exact $n | exact @$n
    | (intros; first
      | exact $n | exact propext $n | (apply $n <;> assumption) | exact propext (Iff.symm $n))))
