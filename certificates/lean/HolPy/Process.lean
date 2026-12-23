import HolPy.Expectation
/-!
Independence, filtrations, martingales and joint measurability: HolPy's definitions are Mathlib's.
-/
open MeasureTheory Filter Finset ProbabilityTheory

namespace HolPyBridge

theorem sigma_iff {a : Type} (M : Set (Set a)) :
    HolPy.sigma_algebra M ↔ ∃ _ : MeasurableSpace a, ∀ s, s ∈ M ↔ MeasurableSet s := Iff.rfl

open Classical in
theorem indep {a : Type} [Nonempty a] (M : Set (Set a)) (P : Set a → ℝ) (X : ℕ → a → ℝ) :
    HolPy.indep M P X = (HolPy.prob_space M P ∧ (∀ i, HolPy.random_var M (X i)) ∧
      ∀ (S : Set ℕ) (n : ℕ) (c : ℕ → ℝ), P {w | ∀ i, i < n → i ∈ S → X i w ≤ c i} =
        ∏ i ∈ range n, if i ∈ S then P {w | X i w ≤ c i} else 1) := by
  have key {m : MeasurableSpace a} {μ : Measure a} (_ : IsProbabilityMeasure μ)
      (hM : ∀ s, s ∈ M ↔ MeasurableSet s) (hP : ∀ s, s ∈ M → P s = μ.real s)
      (hX : ∀ i, Measurable (X i)) (S : Set ℕ) (n : ℕ) (c : ℕ → ℝ) :
      (P {w | ∀ i, i < n → i ∈ S → X i w ≤ c i} =
        ∏ i ∈ range n, if i ∈ S then P {w | X i w ≤ c i} else 1) ↔
      μ (⋂ i ∈ (range n).filter (· ∈ S), X i ⁻¹' Set.Iic (c i)) =
        ∏ i ∈ (range n).filter (· ∈ S), μ (X i ⁻¹' Set.Iic (c i)) := by
    have hs i : MeasurableSet (X i ⁻¹' Set.Iic (c i)) := hX i measurableSet_Iic
    have e : {w | ∀ i, i < n → i ∈ S → X i w ≤ c i} =
        ⋂ i ∈ (range n).filter (· ∈ S), X i ⁻¹' Set.Iic (c i) := by ext; simp
    rw [e, hP _ ((hM _).2 (Finset.measurableSet_biInter _ fun i _ => hs i)), ← prod_filter,
      prod_congr rfl fun i _ => show P {w | X i w ≤ c i} = (μ (X i ⁻¹' Set.Iic (c i))).toReal from
        hP _ ((hM _).2 (hs i)), measureReal_def, ← ENNReal.toReal_prod]
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)
  apply propext; constructor
  · rintro ⟨m, μ, hμ, hM, hP, hX, hi⟩
    refine ⟨⟨m, μ, hμ, hM, hP⟩, fun i => (random_var_iff hM _).2 (hX i), fun S n c => ?_⟩
    exact (key hμ hM hP hX S n c).2
      ((iIndepFun_iff_measure_inter_preimage_eq_mul.1 hi) _ fun i _ => measurableSet_Iic)
  · rintro ⟨⟨m, μ, hμ, hM, hP⟩, hX, h⟩
    replace hX i := (random_var_iff hM _).1 (hX i)
    refine ⟨m, μ, hμ, hM, hP, hX, ?_⟩
    refine iIndepSets.iIndep (m := fun i => MeasurableSpace.comap (X i) inferInstance)
      (fun i => (hX i).comap_le) (fun i => Set.preimage (X i) '' Set.range Set.Iic)
      (fun i => isPiSystem_Iic.comap (X i)) (fun i => ?_) ((iIndepSets_iff _ _).2 fun s f hf => ?_)
    · rw [← MeasurableSpace.comap_generateFrom, ← borel_eq_generateFrom_Iic,
        BorelSpace.measurable_eq (α := ℝ)]
    · have hc i : ∃ c, i ∈ s → X i ⁻¹' Set.Iic c = f i := by
        by_cases hi : i ∈ s
        · obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hf i hi
          exact ⟨c, fun _ => hc⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose c hc using hc
      have hk := (key hμ hM hP hX ↑s (s.sup id + 1) c).1 (h ↑s _ c)
      have e (d : DecidablePred (· ∈ (↑s : Set ℕ))) :
          @filter ℕ (· ∈ (↑s : Set ℕ)) d (range (s.sup id + 1)) = s := by
        ext i
        simp only [mem_filter, mem_range, mem_coe, and_iff_right_iff_imp]
        exact fun hi => Nat.lt_succ_of_le (le_sup (f := id) hi)
      rw [e] at hk
      rwa [prod_congr rfl fun i hi => by rw [hc i hi], Set.iInter₂_congr hc] at hk

theorem filtration {a : Type} [Nonempty a] (M : Set (Set a)) (F : ℕ → Set (Set a)) :
    HolPy.filtration M F = (HolPy.sigma_algebra M ∧ (∀ n, HolPy.sigma_algebra (F n)) ∧
      (∀ n A, A ∈ F n → A ∈ M) ∧ ∀ n A, A ∈ F n → A ∈ F (n + 1)) := by
  apply propext; constructor
  · rintro ⟨m, G, hM, hF⟩
    exact ⟨⟨m, hM⟩, fun n => ⟨G n, hF n⟩, fun n A h => (hM _).2 (G.le n _ ((hF _ _).1 h)),
      fun n A h => (hF _ _).2 (G.mono n.le_succ _ ((hF _ _).1 h))⟩
  · rintro ⟨⟨m, hM⟩, hF, hle, hs⟩
    choose G hG using hF
    exact ⟨m, ⟨G, monotone_nat_of_le_succ fun n s h => (hG _ _).1 (hs _ _ ((hG _ _).2 h)),
      fun n s h => (hM _).1 (hle _ _ ((hG _ _).2 h))⟩, hM, hG⟩

section Core
variable {a : Type} {M : Set (Set a)} {P : Set a → ℝ} {m : MeasurableSpace a} {μ : Measure a}

/-- On a given Mathlib space, HolPy's expectation is the integral. -/
theorem has_expect_iff (hμ : IsProbabilityMeasure μ) (hM : ∀ s, s ∈ M ↔ MeasurableSet s)
    (hP : ∀ s, s ∈ M → P s = μ.real s) {X : a → ℝ} {r : ℝ} :
    HolPy.has_expect M P X r ↔ Measurable X ∧ Integrable X μ ∧ ∫ w, X w ∂μ = r := by
  refine ⟨?_, fun h => ⟨m, μ, hμ, hM, hP, h⟩⟩
  rintro ⟨m', μ', hμ', hM', hP', h⟩
  obtain ⟨rfl, rfl⟩ := space_unique hμ hμ' hM hM' hP hP'
  exact h

open Classical in
theorem has_expect_on (hμ : IsProbabilityMeasure μ) (hM : ∀ s, s ∈ M ↔ MeasurableSet s)
    (hP : ∀ s, s ∈ M → P s = μ.real s) {X : a → ℝ} (hX : Measurable X) (hi : Integrable X μ)
    {A : Set a} (hA : MeasurableSet A) (r : ℝ) :
    HolPy.has_expect M P (fun w => if w ∈ A then X w else 0) r ↔ ∫ w in A, X w ∂μ = r := by
  have e : (fun w => if w ∈ A then X w else 0) = A.indicator X := by ext; simp [Set.indicator]
  rw [has_expect_iff hμ hM hP, e, integral_indicator hA]
  exact ⟨fun h => h.2.2, fun h => ⟨hX.indicator hA, hi.indicator hA, h⟩⟩

theorem adapted_iff {F : ℕ → Set (Set a)} {G : Filtration ℕ m}
    (hF : ∀ n s, s ∈ F n ↔ MeasurableSet[G n] s) (X : ℕ → a → ℝ) :
    (∀ n, HolPy.random_var (F n) (X n)) ↔ StronglyAdapted G X :=
  forall_congr' fun n => (random_var_iff (hF n) (X n)).trans
    (stronglyMeasurable_iff_measurable (mα := G n)).symm

end Core

open Classical in
theorem martingale {a : Type} [Nonempty a] (M : Set (Set a)) (P : Set a → ℝ)
    (F : ℕ → Set (Set a)) (X : ℕ → a → ℝ) :
    HolPy.martingale M P F X = (HolPy.filtration M F ∧ (∀ n, HolPy.random_var (F n) (X n)) ∧
      (∀ n, ∃ r, HolPy.has_expect M P (X n) r) ∧
      ∀ n A r, A ∈ F n → HolPy.has_expect M P (fun w => if w ∈ A then X n w else 0) r →
        HolPy.has_expect M P (fun w => if w ∈ A then X (n + 1) w else 0) r) := by
  apply propext; constructor
  · rintro ⟨m, μ, G, hμ, hM, hP, hF, h⟩
    have hX n : Measurable (X n) := (h.stronglyMeasurable n).measurable.mono (G.le n) le_rfl
    refine ⟨⟨m, G, hM, hF⟩, (adapted_iff hF X).2 h.1, fun n =>
      ⟨_, (has_expect_iff hμ hM hP).2 ⟨hX n, h.integrable n, rfl⟩⟩, fun n A r hA hr => ?_⟩
    have hA' := (hF _ _).1 hA
    rw [has_expect_on hμ hM hP (hX _) (h.integrable _) (G.le n _ hA')] at hr ⊢
    rw [← hr, h.setIntegral_eq n.le_succ hA']
  · rintro ⟨⟨m, G, hM, hF⟩, hX, hi, h⟩
    obtain ⟨_, m', μ, hμ, hM', hP, -⟩ := hi 0
    obtain rfl : m' = m := MeasurableSpace.ext fun s => (hM' s).symm.trans (hM s)
    simp only [has_expect_iff hμ hM hP] at hi
    choose r hi using hi
    refine ⟨_, μ, G, hμ, hM, hP, hF, martingale_of_setIntegral_eq_succ ((adapted_iff hF X).1 hX)
      (fun n => (hi n).2.1) fun n A hA => ?_⟩
    have := h n A _ ((hF _ _).2 hA)
      ((has_expect_on hμ hM hP (hi n).1 (hi n).2.1 (G.le n _ hA) _).2 rfl)
    exact ((has_expect_on hμ hM hP (hi _).1 (hi _).2.1 (G.le n _ hA) _).1 this).symm

open Classical in
theorem submartingale {a : Type} [Nonempty a] (M : Set (Set a)) (P : Set a → ℝ)
    (F : ℕ → Set (Set a)) (X : ℕ → a → ℝ) :
    HolPy.submartingale M P F X = (HolPy.filtration M F ∧ (∀ n, HolPy.random_var (F n) (X n)) ∧
      (∀ n, ∃ r, HolPy.has_expect M P (X n) r) ∧
      ∀ n A r s, A ∈ F n → HolPy.has_expect M P (fun w => if w ∈ A then X n w else 0) r →
        HolPy.has_expect M P (fun w => if w ∈ A then X (n + 1) w else 0) s → r ≤ s) := by
  apply propext; constructor
  · rintro ⟨m, μ, G, hμ, hM, hP, hF, h⟩
    have hX n : Measurable (X n) := (h.stronglyMeasurable n).measurable.mono (G.le n) le_rfl
    refine ⟨⟨m, G, hM, hF⟩, (adapted_iff hF X).2 h.1, fun n =>
      ⟨_, (has_expect_iff hμ hM hP).2 ⟨hX n, h.integrable n, rfl⟩⟩, fun n A r s hA hr hs => ?_⟩
    have hA' := (hF _ _).1 hA
    rw [has_expect_on hμ hM hP (hX _) (h.integrable _) (G.le n _ hA')] at hr hs
    exact hr ▸ hs ▸ h.setIntegral_le n.le_succ hA'
  · rintro ⟨⟨m, G, hM, hF⟩, hX, hi, h⟩
    obtain ⟨_, m', μ, hμ, hM', hP, -⟩ := hi 0
    obtain rfl : m' = m := MeasurableSpace.ext fun s => (hM' s).symm.trans (hM s)
    simp only [has_expect_iff hμ hM hP] at hi
    choose r hi using hi
    exact ⟨_, μ, G, hμ, hM, hP, hF, submartingale_of_setIntegral_le_succ
      ((adapted_iff hF X).1 hX) (fun n => (hi n).2.1) fun n A hA => h n A _ _ ((hF _ _).2 hA)
        ((has_expect_on hμ hM hP (hi n).1 (hi n).2.1 (G.le n _ hA) _).2 rfl)
        ((has_expect_on hμ hM hP (hi _).1 (hi _).2.1 (G.le n _ hA) _).2 rfl)⟩

theorem joint_event {a b : Type} [Nonempty a] [Nonempty b] (M : Set (Set a)) (N : Set (Set b))
    (R : a → b → Prop) :
    HolPy.joint_event M N R = (HolPy.sigma_algebra M ∧ HolPy.sigma_algebra N ∧
      ∀ C : (a → b → Prop) → Prop,
        (∀ A B, A ∈ M → B ∈ N → C fun x y => x ∈ A ∧ y ∈ B) →
        (∀ S, C S → C fun x y => ¬ S x y) →
        (∀ S : ℕ → a → b → Prop, (∀ n, C (S n)) → C fun x y => ∃ n, S n x y) → C R) := by
  apply propext; constructor
  · rintro ⟨m, k, hM, hN, hR⟩
    refine ⟨⟨m, hM⟩, ⟨k, hN⟩, fun C h1 h2 h3 => ?_⟩
    rw [← generateFrom_prod] at hR
    refine MeasurableSpace.generateFrom_induction _ (fun s _ => C fun x y => (x, y) ∈ s)
      ?_ ?_ ?_ ?_ _ hR
    · rintro _ ⟨A, hA, B, hB, rfl⟩ _
      exact h1 A B ((hM _).2 hA) ((hN _).2 hB)
    · simpa using h1 ∅ ∅ ((hM _).2 .empty) ((hN _).2 .empty)
    · exact fun s _ hs => h2 _ hs
    · intro f _ hf
      simpa using h3 _ hf
  · rintro ⟨⟨m, hM⟩, ⟨k, hN⟩, h⟩
    refine ⟨m, k, hM, hN, h (fun S => MeasurableSet {p : a × b | S p.1 p.2}) ?_ ?_ ?_⟩
    · exact fun A B hA hB => ((hM _).1 hA).prod ((hN _).1 hB)
    · exact fun S hS => hS.compl
    · intro S hS
      simpa [Set.ofPred_exists] using MeasurableSet.iUnion hS

end HolPyBridge
