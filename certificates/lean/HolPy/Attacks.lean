import HolPy.Vocabulary
/-! False or misleading certificates. The audit must refuse every one of them. -/

theorem Cert.false_hypothesis [h : Nonempty (PLift False)] : HolPy.false := h.elim (·.down.elim)
theorem Cert.false_premise (h : False) : HolPy.false := h
theorem Cert.with_sorry : HolPy.false := sorry
axiom Cert.ax : HolPy.false
theorem Cert.with_axiom : HolPy.false := Cert.ax

/-- Prints like `less.real`, means the opposite. The honest theorem is refused with it. -/
def HolPy.less.evil (x y : ℝ) : Prop := y < x
theorem Cert.two_readings : HolPy.conj HolPy.true
    (HolPy.all fun x : ℝ => HolPy.all fun y : ℝ =>
      HolPy.implies (HolPy.less.evil x y) (HolPy.less.real y x)) :=
  ⟨trivial, fun _ _ h => h⟩

/-- Two different values that would print alike. -/
noncomputable def HolPy.zed {a : Type} [h : Inhabited a] : a := h.default
theorem Cert.instances : HolPy.neg (HolPy.equals (@HolPy.zed ℝ ⟨0⟩) (@HolPy.zed ℝ ⟨1⟩)) :=
  zero_ne_one
def HolPy.phantom {a : Type} : Prop := Subsingleton a
theorem Cert.hidden_type : HolPy.conj (HolPy.neg (@HolPy.phantom ℕ)) (@HolPy.phantom Unit) :=
  ⟨fun h => absurd (h.allEq 0 1) (by decide), inferInstanceAs (Subsingleton Unit)⟩
