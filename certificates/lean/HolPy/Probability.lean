import HolPy.Process
/-!
Results of probability theory in HolPy's form, from Mathlib's.
-/
open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace HolPyBridge

variable {a : Type} (M : Set (Set a)) (P : Set a → ℝ)

/-! ### Martingales -/
theorem submartingale_convergence (F : ℕ → Set (Set a)) (X : ℕ → a → ℝ) (b : ℝ)
    (h : HolPy.submartingale M P F X)
    (hb : ∀ n p, HolPy.has_expect M P (fun w => |X n w|) p → p ≤ b) :
    P {w | ∃ l, Tendsto (fun n => X n w) atTop (nhds l)} = 1 := by
  obtain ⟨m, μ, G, hμ, hM, hP, hF, h⟩ := h
  have hX k : Measurable (X k) := (h.stronglyMeasurable k).measurable.mono (G.le k) le_rfl
  rw [hP _ ((hM _).2 (measurableSet_exists_tendsto hX))]
  have := h.exists_ae_tendsto_of_bdd (lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := b)))
  · rw [measureReal_def, (prob_compl_eq_zero_iff (measurableSet_exists_tendsto hX)).1 this,
      ENNReal.toReal_one]
  · rw [eLpNorm_one_eq_lintegral_eNorm (hX n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable n)]
    exact ENNReal.ofReal_le_ofReal (hb n _ ((has_expect_iff hμ hM hP).2
      ⟨(hX n).norm, (h.integrable n).norm, rfl⟩))

end HolPyBridge
