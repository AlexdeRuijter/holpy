import HolPy.Bridge
/-!
Expectation: HolPy's definition by lower sums is Mathlib's integral, and the theorems about it.
-/
open MeasureTheory Filter Finset
open scoped ENNReal NNReal

namespace HolPyBridge

theorem sigma_algebra {a : Type} [Nonempty a] (M : Set (Set a)) :
    HolPy.sigma_algebra M =
      (Set.univ ∈ M ∧ (∀ A, A ∈ M → Set.univ \ A ∈ M) ∧
       ∀ A : ℕ → Set a, (∀ n, A n ∈ M) → {x | ∃ n, x ∈ A n} ∈ M) := by
  have iU (A : ℕ → Set a) : {x | ∃ n, x ∈ A n} = ⋃ n, A n := by ext; simp
  apply propext; constructor
  · rintro ⟨m, hM⟩
    exact ⟨(hM _).2 .univ, fun A hA => (hM _).2 (.diff .univ ((hM _).1 hA)),
      fun A hA => (hM _).2 (iU A ▸ .iUnion fun n => (hM _).1 (hA n))⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{ MeasurableSet' := (· ∈ M)
             measurableSet_empty := by simpa using h2 _ h1
             measurableSet_compl := fun A hA => by simpa [Set.compl_eq_univ_sdiff] using h2 A hA
             measurableSet_iUnion := fun A hA => iU A ▸ h3 A hA }, fun _ => Iff.rfl⟩

/-- `M` and `P` determine the Mathlib space. -/
theorem space_unique {a : Type} {M : Set (Set a)} {P : Set a → ℝ} {m m' : MeasurableSpace a}
    {μ : @Measure a m} {μ' : @Measure a m'} (hμ : IsProbabilityMeasure μ)
    (hμ' : IsProbabilityMeasure μ') (hM : ∀ s, s ∈ M ↔ MeasurableSet[m] s)
    (hM' : ∀ s, s ∈ M ↔ MeasurableSet[m'] s) (hP : ∀ s, s ∈ M → P s = μ.real s)
    (hP' : ∀ s, s ∈ M → P s = μ'.real s) : ∃ h : m' = m, h ▸ μ' = μ := by
  obtain rfl : m' = m := MeasurableSpace.ext fun s => (hM' s).symm.trans (hM s)
  refine ⟨rfl, Measure.ext fun s hs => ?_⟩
  have h := (hP' s ((hM s).2 hs)).symm.trans (hP s ((hM s).2 hs))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

theorem expect_pos {a : Type} (M : Set (Set a)) (P : Set a → ℝ) (X : a → ℝ) (r : ℝ) :
    HolPy.expect_pos M P X r = ((∀ s, HolPy.lower_sum M P X s → s ≤ r) ∧
      ∀ b, (∀ s, HolPy.lower_sum M P X s → s ≤ b) → r ≤ b) := rfl

section Core
variable {a : Type} {M : Set (Set a)} {P : Set a → ℝ} {m : MeasurableSpace a} {μ : Measure a}
  [IsProbabilityMeasure μ]

theorem random_var_iff (hM : ∀ s, s ∈ M ↔ MeasurableSet s) (X : a → ℝ) :
    HolPy.random_var M X ↔ Measurable X :=
  ⟨fun h => measurable_of_Iic fun c => (hM _).1 (h c), fun h _ => (hM _).2 (h measurableSet_Iic)⟩

theorem lower_sum_le (hM : ∀ s, s ∈ M ↔ MeasurableSet s) (hP : ∀ s, s ∈ M → P s = μ.real s)
    {X : a → ℝ} {s : ℝ} (h : HolPy.lower_sum M P X s) :
    ENNReal.ofReal s ≤ ∫⁻ w, ENNReal.ofReal (X w) ∂μ := by
  classical
  obtain ⟨n, c, A, hc, hA, hX, rfl⟩ := h
  have hA' i := (hM _).1 (hA i)
  calc ENNReal.ofReal (∑ i ∈ range n, c i * P (A i))
      = ∑ i ∈ range n, ENNReal.ofReal (c i) * μ (A i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hc i) (hP _ (hA i) ▸ measureReal_nonneg)]
        refine sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (hc i), hP _ (hA i), ofReal_measureReal (measure_ne_top _ _)]
    _ = ∫⁻ w, ∑ i ∈ range n, (A i).indicator (fun _ => ENNReal.ofReal (c i)) w ∂μ := by
        rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA' i)]
        exact sum_congr rfl fun i _ => (lintegral_indicator_const (hA' i) _).symm
    _ ≤ _ := lintegral_mono fun w => by
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hX w))
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp [hc i]]
        exact sum_congr rfl fun i _ => by by_cases h : w ∈ A i <;> simp [h]

theorem le_of_lower_sum (hM : ∀ s, s ∈ M ↔ MeasurableSet s) (hP : ∀ s, s ∈ M → P s = μ.real s)
    {X : a → ℝ} (h0 : ∀ w, 0 ≤ X w) {b : ℝ} (h : ∀ s, HolPy.lower_sum M P X s → s ≤ b) :
    ∫⁻ w, ENNReal.ofReal (X w) ∂μ ≤ ENNReal.ofReal b := by
  classical
  rw [lintegral_eq_nnreal]
  refine iSup₂_le fun φ hφ => ?_
  let e := φ.range.equivFin
  let c (i : ℕ) : ℝ≥0 := if h : i < #φ.range then (e.symm ⟨i, h⟩ : ℝ≥0) else 0
  have hs {β : Type} [AddCommMonoid β] (f : ℝ≥0 → β) :
      ∑ i ∈ range #φ.range, f (c i) = ∑ y ∈ φ.range, f y := by
    rw [Finset.sum_range, ← Finset.sum_coe_sort φ.range, ← e.symm.sum_comp]
    exact sum_congr rfl fun i _ => by simp [c]
  have hn (i : ℕ) : 0 ≤ (c i : ℝ) * P (φ ⁻¹' {c i}) :=
    mul_nonneg (c i).coe_nonneg (hP _ ((hM _).2 (φ.measurableSet_fiber _)) ▸ measureReal_nonneg)
  have hl : (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)).lintegral μ
      = ENNReal.ofReal (∑ i ∈ range #φ.range, (c i : ℝ) * P (φ ⁻¹' {c i})) := by
    rw [SimpleFunc.map_lintegral, ← hs fun y => (y : ℝ≥0∞) * μ (φ ⁻¹' {y}),
      ENNReal.ofReal_sum_of_nonneg fun i _ => hn i]
    refine sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (c i).coe_nonneg, hP _ ((hM _).2 (φ.measurableSet_fiber _)),
      ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_coe_nnreal]
  rw [hl]
  refine ENNReal.ofReal_le_ofReal (h _ ⟨_, fun i => c i, fun i => φ ⁻¹' {c i}, fun i => (c i).2,
    fun i => (hM _).2 (φ.measurableSet_fiber _), fun w => ?_, rfl⟩)
  have := hs fun y => if w ∈ φ ⁻¹' {y} then (y : ℝ) else 0
  rw [this]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_ite_eq, φ.mem_range_self, ite_true]
  have h1 := hφ w
  rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (h0 w)] at h1

theorem expect_pos_iff (hM : ∀ s, s ∈ M ↔ MeasurableSet s) (hP : ∀ s, s ∈ M → P s = μ.real s)
    {X : a → ℝ} (hX : Measurable X) (h0 : ∀ w, 0 ≤ X w) (r : ℝ) :
    HolPy.expect_pos M P X r ↔ Integrable X μ ∧ ∫ w, X w ∂μ = r := by
  have hz : HolPy.lower_sum M P X 0 :=
    ⟨0, fun _ => 0, fun _ => ∅, by simp, fun _ => (hM _).2 .empty, by simpa using h0, by simp⟩
  have key (hi : Integrable X μ) := ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)
  have hle (hi : Integrable X μ) s (hs : HolPy.lower_sum M P X s) : s ≤ ∫ w, X w ∂μ := by
    have := lower_sum_le hM hP hs
    rw [← key hi] at this
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h0)).1 this
  rw [expect_pos]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := le_of_lower_sum hM hP h0 h1
    have hi : Integrable X μ := by
      refine ⟨hX.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
      exact h3.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hi, le_antisymm ?_ (h2 _ (hle hi))⟩
    rwa [← key hi, ENNReal.ofReal_le_ofReal_iff (h1 _ hz)] at h3
  · rintro ⟨hi, rfl⟩
    refine ⟨hle hi, fun b hb => ?_⟩
    have h3 := le_of_lower_sum hM hP h0 hb
    rwa [← key hi, ENNReal.ofReal_le_ofReal_iff (hb _ hz)] at h3

end Core

open Classical in
/-- HolPy's definition of expectation: the positive part minus the negative part. -/
theorem has_expect {a : Type} [Nonempty a] (M : Set (Set a)) (P : Set a → ℝ) (X : a → ℝ) (r : ℝ) :
    HolPy.has_expect M P X r = (HolPy.prob_space M P ∧ HolPy.random_var M X ∧
      ∃ p q, HolPy.expect_pos M P (fun w => if 0 ≤ X w then X w else 0) p ∧
        HolPy.expect_pos M P (fun w => if 0 ≤ X w then 0 else -X w) q ∧ r = p - q) := by
  have e1 w : (if 0 ≤ X w then X w else 0) = max (X w) 0 := by split_ifs with h <;> simp_all [le_of_lt]
  have e2 w : (if 0 ≤ X w then 0 else -X w) = max (-X w) 0 := by split_ifs with h <;> simp_all [le_of_lt]
  simp only [e1, e2]
  apply propext; constructor
  · rintro ⟨m, μ, hμ, hM, hP, hX, hi, rfl⟩
    refine ⟨⟨m, μ, hμ, hM, hP⟩, (random_var_iff hM X).2 hX, _, _,
      (expect_pos_iff hM hP (hX.max measurable_const) (by simp) _).2 ⟨hi.pos_part, rfl⟩,
      (expect_pos_iff hM hP (hX.neg.max measurable_const) (by simp) _).2 ⟨hi.neg_part, rfl⟩, ?_⟩
    exact (integral_congr_ae (.of_forall fun w => by simp)).trans
      (integral_sub hi.pos_part hi.neg_part)
  · rintro ⟨⟨m, μ, hμ, hM, hP⟩, hX, p, q, hp, hq, rfl⟩
    replace hX := (random_var_iff hM X).1 hX
    obtain ⟨ip, rfl⟩ := (expect_pos_iff hM hP (hX.max measurable_const) (by simp) _).1 hp
    obtain ⟨iq, rfl⟩ := (expect_pos_iff hM hP (hX.neg.max measurable_const) (by simp) _).1 hq
    have e : X = fun w => max (X w) 0 - max (-X w) 0 := by ext w; simp
    refine ⟨m, μ, hμ, hM, hP, hX, ?_, ?_⟩
    · rw [e]; exact ip.sub iq
    · exact (integral_congr_ae (.of_forall fun w => by simp)).trans (integral_sub ip iq)

end HolPyBridge
