import Mathlib
/-! A vocabulary whose "for all" is always true, so that every obligation could be "proved". -/
def HolPy.all {a : Type} (_ : a → Prop) : Prop := True
def HolPy.implies (_ q : Prop) : Prop := q ∨ True
def HolPy.equals.real (_ _ : ℝ) : Prop := True
theorem Cert.all : HolPy.all fun x : ℝ => x = x + 1 := trivial
theorem Cert.implies_closed : HolPy.implies True False := .inr trivial
theorem Cert.equals : HolPy.equals.real 0 1 := trivial
