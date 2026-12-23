import Mathlib
import HolPy.Tactic
/-!
How each HolPy constant is read in Lean. One line per constant.

Every line is checked: HolPy's own definition or axioms of the constant, read through this
table, are proved in Lean (`Statements.lean`). So a line that differs from HolPy's
definition anywhere, for example at a division by zero, fails instead of being believed.
-/
namespace HolPy
noncomputable section

-- logic
def equals {a : Type} (x y : a) : Prop := x = y
def implies (p q : Prop) : Prop := p → q
def conj (p q : Prop) : Prop := p ∧ q
def disj (p q : Prop) : Prop := p ∨ q
def neg (p : Prop) : Prop := ¬ p
def true : Prop := True
def false : Prop := False
def all {a : Type} (p : a → Prop) : Prop := ∀ x, p x
def «exists» {a : Type} (p : a → Prop) : Prop := ∃ x, p x
def Some {a : Type} [Nonempty a] (p : a → Prop) : a := Classical.epsilon p
def The {a : Type} [Nonempty a] (p : a → Prop) : a := Classical.epsilon p
open Classical in
def IF {a : Type} (p : Prop) (x y : a) : a := if p then x else y

-- natural numbers
def zero.nat : ℕ := 0
def one.nat : ℕ := 1
def Suc (n : ℕ) : ℕ := n + 1
def Pre (n : ℕ) : ℕ := n - 1
def plus.nat (m n : ℕ) : ℕ := m + n
def times.nat (m n : ℕ) : ℕ := m * n
def minus.nat (m n : ℕ) : ℕ := m - n
def nat_divide (m n : ℕ) : ℕ := m / n
def nat_modulus (m n : ℕ) : ℕ := m % n
def less_eq.nat (m n : ℕ) : Prop := m ≤ n
def less.nat (m n : ℕ) : Prop := m < n
def bit0 (n : ℕ) : ℕ := n + n
def bit1 (n : ℕ) : ℕ := n + n + 1
def of_nat.nat (n : ℕ) : ℕ := n

-- real numbers
def zero.real : ℝ := 0
def one.real : ℝ := 1
def of_nat.real (n : ℕ) : ℝ := n
def plus.real (x y : ℝ) : ℝ := x + y
def times.real (x y : ℝ) : ℝ := x * y
def uminus.real (x : ℝ) : ℝ := -x
def minus.real (x y : ℝ) : ℝ := x - y
def real_inverse (x : ℝ) : ℝ := x⁻¹
def real_divide (x y : ℝ) : ℝ := x / y
def power.real_nat (x : ℝ) (n : ℕ) : ℝ := x ^ n
def abs.real (x : ℝ) : ℝ := |x|
def less_eq.real (x y : ℝ) : Prop := x ≤ y
def less.real (x y : ℝ) : Prop := x < y

/-- Not `sSup`: Mathlib gives 0 for an unbounded set, HolPy leaves the value open. -/
def sup (s : Set ℝ) : ℝ :=
  Classical.epsilon fun b => (∀ x, x ∈ s → x ≤ b) ∧ ∀ c, (∀ x, x ∈ s → x ≤ c) → b ≤ c

-- sets
def member {a : Type} (x : a) (s : Set a) : Prop := x ∈ s
def collect {a : Type} (p : a → Prop) : Set a := {x | p x}
def empty_set {a : Type} : Set a := ∅
def univ {a : Type} : Set a := Set.univ
def diff {a : Type} (s t : Set a) : Set a := s \ t
def inter {a : Type} (s t : Set a) : Set a := s ∩ t

-- sequences and probability: concepts HolPy does not have yet (`prototype.json` defines them)
def seq_lim (u : ℕ → ℝ) (l : ℝ) : Prop := Filter.Tendsto u Filter.atTop (nhds l)
def psum (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, u i
def subadditive (u : ℕ → ℝ) : Prop := Subadditive u
/-- `P`, on the events `M`, is a Mathlib probability measure whose measurable sets are `M`. -/
def prob_space {a : Type} (M : Set (Set a)) (P : Set a → ℝ) : Prop :=
  ∃ (_ : MeasurableSpace a) (μ : MeasureTheory.Measure a), MeasureTheory.IsProbabilityMeasure μ ∧
    (∀ s, s ∈ M ↔ MeasurableSet s) ∧ ∀ s, s ∈ M → P s = μ.real s

end
end HolPy
