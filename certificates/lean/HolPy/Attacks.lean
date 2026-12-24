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

/-- The general reading is honest, the one at `ℝ` is not. -/
def HolPy.univ.r : Set ℝ := ∅
theorem Cert.specialised {a : Type} [Nonempty a] : HolPy.conj
    (HolPy.equals (HolPy.univ : Set a) HolPy.univ)
    (HolPy.neg (HolPy.member HolPy.zero.real HolPy.univ.r)) := ⟨rfl, fun h => h⟩
def HolPy.thing.g {a : Type} : Set a := Set.univ
theorem Cert.type_by_type_general {a : Type} [Nonempty a] :
    HolPy.equals (HolPy.thing.g : Set a) HolPy.thing.g := rfl

/-- Names that print as a piece of another term. -/
def HolPy.«true (T bool)) (C false» : Prop := True
theorem Cert.name_with_brackets : HolPy.«true (T bool)) (C false» := trivial
theorem Cert.«spoof\nCERT honest» : HolPy.true := trivial

/-- One name, two meanings, told apart only by a universe level. -/
def HolPy.level.{u} : Prop := ∀ a : Type u, Small.{0} a
theorem Cert.universe_level : HolPy.level.{0} := fun _ => inferInstance

/-- A definition of ours behind another one, which the printed definition would only name. -/
def hiddenHelper : Prop := True
def HolPy.through : Prop := hiddenHelper
theorem Cert.through_ours : HolPy.through := trivial
opaque HolPy.box : Prop := True
theorem Cert.opaque_constant : HolPy.implies HolPy.box HolPy.box := id
