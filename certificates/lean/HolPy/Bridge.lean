import HolPy.Vocabulary
/-!
Lean proofs written for HolPy, for statements Mathlib does not have word for word. Lean checks
them like any other proof; they are kept apart because a statement proved here must not be
reported as "this is Mathlib's theorem X".
-/
open MeasureTheory Filter

namespace HolPyBridge

/-! ### Small mismatches of form -/
theorem real_add_assoc (x y z : ℝ) : x + (y + z) = x + y + z := (add_assoc x y z).symm
theorem real_mul_assoc (x y z : ℝ) : x * (y * z) = x * y * z := (mul_assoc x y z).symm
theorem real_le_trans (x y z : ℝ) (h : x ≤ y ∧ y ≤ z) : x ≤ z := h.1.trans h.2
theorem real_mul_nonneg (x y : ℝ) (h : 0 ≤ x ∧ 0 ≤ y) : 0 ≤ x * y := mul_nonneg h.1 h.2
theorem real_of_nat_add (m n : ℕ) : (m : ℝ) + n = ((m + n : ℕ) : ℝ) := (Nat.cast_add m n).symm
theorem real_of_nat_mul (m n : ℕ) : (m : ℝ) * n = ((m * n : ℕ) : ℝ) := (Nat.cast_mul m n).symm
theorem real_zero : (0 : ℝ) = ((0 : ℕ) : ℝ) := Nat.cast_zero.symm
theorem real_one : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
theorem real_lt (x y : ℝ) : (x < y) = ¬ y ≤ x := propext not_le.symm
theorem real_abs (x : ℝ) : |x| = @ite _ (0 ≤ x) (Classical.propDecidable _) x (-x) := by
  split_ifs with h
  · exact abs_of_nonneg h
  · exact abs_of_neg (not_le.1 h)
theorem nat_succ_mul (m n : ℕ) : (m + 1) * n = n + m * n := by ring
theorem nat_le_succ (m n : ℕ) : (m ≤ n + 1) = (m = n + 1 ∨ m ≤ n) := propext (by omega)
theorem nat_lt_zero (m : ℕ) : (m < 0) = False := eq_false (Nat.not_lt_zero m)
theorem nat_lt_succ (m n : ℕ) : (m < n + 1) = (m = n ∨ m < n) := propext (by omega)
theorem division (m n : ℕ) : @ite _ (n = 0) (Classical.propDecidable _)
    (m / n = 0 ∧ m % n = m) (m = m / n * n + m % n ∧ m % n < n) := by
  split_ifs with h
  · simp [h]
  · exact ⟨(Nat.div_add_mod' m n).symm, Nat.mod_lt m (Nat.pos_of_ne_zero h)⟩
theorem nat_induct (P : ℕ → Prop) (x : ℕ) (h0 : P 0) (h : ∀ n, P n → P (n + 1)) : P x :=
  Nat.rec h0 h x

theorem some_ax {a : Type} [Nonempty a] (P : a → Prop) (x : a) (h : P x) :
    P (Classical.epsilon P) := Classical.epsilon_spec ⟨x, h⟩
theorem member_ext {a : Type} (A B : Set a) (h : ∀ x, (x ∈ A) = (x ∈ B)) : A = B :=
  Set.ext fun x => iff_of_eq (h x)

/-- Completeness of the reals, for HolPy's `sup`. -/
theorem sup_spec (s : Set ℝ) (h : ¬ s = ∅ ∧ ∃ b, ∀ x, x ∈ s → x ≤ b) :
    (∀ x, x ∈ s → x ≤ HolPy.sup s) ∧ ∀ b, (∀ x, x ∈ s → x ≤ b) → HolPy.sup s ≤ b :=
  have ⟨hne, b, hb⟩ := h
  have l := isLUB_csSup (Set.ne_empty_iff_nonempty.1 hne) ⟨b, fun x hx => hb x hx⟩
  Classical.epsilon_spec (p := fun b => (∀ x, x ∈ s → x ≤ b) ∧ ∀ c, (∀ x, x ∈ s → x ≤ c) → b ≤ c)
    ⟨sSup s, fun _ hx => l.1 hx, fun _ hc => l.2 fun _ hx => hc _ hx⟩

/-! ### Why Mathlib's `sqrt` is not HolPy's -/
/-- HolPy's definition gives `sqrt (-4) = -2`; Mathlib's gives 0. -/
theorem sqrt_differs : ¬ ∀ x : ℝ, Real.sqrt x =
    Classical.epsilon fun y => SignType.sign y = SignType.sign x ∧ y ^ 2 = |x| := fun h => by
  have e : ∃ y : ℝ, SignType.sign y = SignType.sign (-4 : ℝ) ∧ y ^ 2 = |(-4 : ℝ)| :=
    ⟨-2, by norm_num [sign_neg], by norm_num⟩
  have h2 := (Classical.epsilon_spec e).2
  rw [← h (-4), Real.sqrt_eq_zero_of_nonpos (by norm_num)] at h2
  norm_num at h2

/-! ### Fekete's lemma -/
theorem fekete (u : ℕ → ℝ) (h : Subadditive u) (hb : ∃ b, ∀ n : ℕ, b ≤ u n / n) :
    ∃ l, Tendsto (fun n : ℕ => u n / n) atTop (nhds l) :=
  have ⟨b, hb⟩ := hb
  ⟨_, h.tendsto_lim ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩⟩

/-! ### Probability spaces: HolPy's axioms on events and their probabilities are Mathlib's -/
theorem prob_space {a : Type} [Nonempty a] (M : Set (Set a)) (P : Set a → ℝ) :
    HolPy.prob_space M P =
      (Set.univ ∈ M ∧ (∀ A, A ∈ M → Set.univ \ A ∈ M) ∧
       (∀ A : ℕ → Set a, (∀ n, A n ∈ M) → {x | ∃ n, x ∈ A n} ∈ M) ∧
       (∀ A, A ∈ M → 0 ≤ P A) ∧ P Set.univ = 1 ∧
       ∀ A : ℕ → Set a, (∀ n, A n ∈ M) → (∀ m n, ¬ m = n → A m ∩ A n = ∅) →
        Tendsto (fun n => ∑ i ∈ Finset.range n, P (A i)) atTop (nhds (P {x | ∃ n, x ∈ A n}))) := by
  have iU (A : ℕ → Set a) : {x | ∃ n, x ∈ A n} = ⋃ n, A n := by ext; simp
  apply propext; constructor
  · rintro ⟨m, μ, hμ, hM, hP⟩
    have hu (A : ℕ → Set a) (hA : ∀ n, A n ∈ M) : MeasurableSet (⋃ n, A n) :=
      .iUnion fun n => (hM _).1 (hA n)
    refine ⟨(hM _).2 .univ, fun A hA => (hM _).2 (.diff .univ ((hM _).1 hA)),
      fun A hA => (hM _).2 (iU A ▸ hu A hA), fun A hA => hP A hA ▸ measureReal_nonneg,
      by rw [hP _ ((hM _).2 .univ)]; simp, fun A hA hd => ?_⟩
    have hd' : Pairwise (Function.onFun Disjoint A) :=
      fun m n hmn => Set.disjoint_iff_inter_eq_empty.2 (hd m n hmn)
    have hU := measure_iUnion (μ := μ) hd' fun n => (hM _).1 (hA n)
    have hs : ∑' n, μ (A n) ≠ ⊤ := hU ▸ measure_ne_top μ _
    have h := (ENNReal.hasSum_toReal hs).tendsto_sum_nat
    rw [← ENNReal.tsum_toReal_eq fun n => measure_ne_top μ _, ← hU] at h
    rw [iU, hP _ ((hM _).2 (hu A hA))]
    simp only [fun i => hP _ (hA i)]
    exact h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have he : ∅ ∈ M := by simpa using h2 _ h1
    have hP0 : P ∅ = 0 := by
      have h := h6 (fun _ => ∅) (fun _ => he) (by simp)
      have h' := ((tendsto_add_atTop_iff_nat 1).2 h).sub h
      simp only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] at h'
      exact tendsto_nhds_unique tendsto_const_nhds h'
    let m : MeasurableSpace a :=
      { MeasurableSet' := (· ∈ M)
        measurableSet_empty := he
        measurableSet_compl := fun A hA => by simpa [Set.compl_eq_univ_sdiff] using h2 A hA
        measurableSet_iUnion := fun A hA => iU A ▸ h3 A hA }
    have mU ⦃f : ℕ → Set a⦄ (hf : ∀ i, MeasurableSet (f i))
        (hd : Pairwise (Function.onFun Disjoint f)) :
        ENNReal.ofReal (P (⋃ i, f i)) = ∑' i, ENNReal.ofReal (P (f i)) := by
      have h := h6 f hf fun m n hmn => Set.disjoint_iff_inter_eq_empty.1 (hd hmn)
      have hs := (hasSum_iff_tendsto_nat_of_nonneg (fun i => h4 _ (hf i)) _).2 h
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => h4 _ (hf i)) hs.summable, hs.tsum_eq, iU]
    let μ : Measure a := .ofMeasurable (fun s _ => ENNReal.ofReal (P s)) (by simp [hP0]) mU
    have hμ (s : Set a) (hs : s ∈ M) : μ s = ENNReal.ofReal (P s) :=
      Measure.ofMeasurable_apply s hs
    exact ⟨m, μ, ⟨by simp [hμ _ h1, h5]⟩, fun s => Iff.rfl, fun s hs => by
      rw [measureReal_def, hμ s hs, ENNReal.toReal_ofReal (h4 s hs)]⟩

theorem borel_cantelli {a : Type} [Nonempty a] (M : Set (Set a)) (P : Set a → ℝ)
    (A : ℕ → Set a) (b : ℝ) (h : HolPy.prob_space M P) (hA : ∀ n, A n ∈ M)
    (hb : ∀ n, ∑ i ∈ Finset.range n, P (A i) ≤ b) :
    P {x | ∀ N, ∃ n, N ≤ n ∧ x ∈ A n} = 0 := by
  obtain ⟨m, μ, hμ, hM, hP⟩ := h
  have hs : Summable fun n => μ.real (A n) :=
    summable_of_sum_range_le (fun _ => measureReal_nonneg) (c := b)
      (by simpa only [fun i => hP _ (hA i)] using hb)
  have hs' : ∑' n, μ {x | x ∈ A n} ≠ ⊤ := by
    have := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
    exact (tsum_congr fun n => (ofReal_measureReal (measure_ne_top μ _)).symm).trans this.symm ▸
      ENNReal.ofReal_ne_top
  have h0 := measure_setOfPred_frequently_eq_zero (p := fun n x => x ∈ A n) hs'
  simp only [frequently_atTop] at h0
  have hm : MeasurableSet {x | ∀ N, ∃ n, N ≤ n ∧ x ∈ A n} := by
    have : {x | ∀ N, ∃ n, N ≤ n ∧ x ∈ A n} = ⋂ N, ⋃ n, ⋃ (_ : N ≤ n), A n := by ext; simp
    exact this ▸ .iInter fun N => .iUnion fun n => .iUnion fun _ => (hM _).1 (hA n)
  rw [hP _ ((hM _).2 hm), measureReal_def]
  rw [h0, ENNReal.toReal_zero]

end HolPyBridge
