import HolPy.Process
/-!
Results of probability theory in HolPy's form, from Mathlib's.
-/
open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace HolPyBridge

/-- Two expectations on the same HolPy space, on one Mathlib space. -/
theorem two {a : Type} {M : Set (Set a)} {P : Set a → ℝ} {X Y : a → ℝ} {p q : ℝ}
    (h : HolPy.has_expect M P X p) (h' : HolPy.has_expect M P Y q) :
    ∃ (_ : MeasurableSpace a) (μ : Measure a), IsProbabilityMeasure μ ∧
      (∀ s, s ∈ M ↔ MeasurableSet s) ∧ (∀ s, s ∈ M → P s = μ.real s) ∧
      (Measurable X ∧ Integrable X μ ∧ ∫ w, X w ∂μ = p) ∧
      (Measurable Y ∧ Integrable Y μ ∧ ∫ w, Y w ∂μ = q) := by
  obtain ⟨m, μ, hμ, hM, hP, h⟩ := h
  exact ⟨m, μ, hμ, hM, hP, h, (has_expect_iff hμ hM hP).1 h'⟩

/-! ### Rules for expectations -/
variable {a : Type} (M : Set (Set a)) (P : Set a → ℝ)

open Classical in
theorem expect_indicator (A : Set a) (h : HolPy.prob_space M P) (hA : A ∈ M) :
    HolPy.has_expect M P (fun w => if w ∈ A then 1 else 0) (P A) := by
  obtain ⟨m, μ, hμ, hM, hP⟩ := h
  have hA' := (hM _).1 hA
  have e : (fun w => if w ∈ A then (1 : ℝ) else 0) = A.indicator 1 := by ext; simp [Set.indicator]
  rw [e]
  exact ⟨m, μ, hμ, hM, hP, measurable_one.indicator hA', (integrable_const 1).indicator hA',
    (integral_indicator_one hA').trans (hP _ hA).symm⟩

theorem expect_add (X Y : a → ℝ) (p q : ℝ) (h : HolPy.has_expect M P X p)
    (h' : HolPy.has_expect M P Y q) : HolPy.has_expect M P (fun w => X w + Y w) (p + q) := by
  obtain ⟨m, μ, hμ, hM, hP, ⟨h1, h2, rfl⟩, h1', h2', rfl⟩ := two h h'
  exact ⟨m, μ, hμ, hM, hP, h1.add h1', h2.add h2', integral_add h2 h2'⟩

theorem expect_scale (X : a → ℝ) (p c : ℝ) (h : HolPy.has_expect M P X p) :
    HolPy.has_expect M P (fun w => c * X w) (c * p) := by
  obtain ⟨m, μ, hμ, hM, hP, h1, h2, rfl⟩ := h
  exact ⟨m, μ, hμ, hM, hP, h1.const_mul c, h2.const_mul c, integral_const_mul c X⟩

theorem expect_mono (X Y : a → ℝ) (p q : ℝ) (h : HolPy.has_expect M P X p)
    (h' : HolPy.has_expect M P Y q) (hl : ∀ w, X w ≤ Y w) : p ≤ q := by
  obtain ⟨m, μ, hμ, hM, hP, ⟨-, h2, rfl⟩, -, h2', rfl⟩ := two h h'
  exact integral_mono h2 h2' hl

theorem jensen (X : a → ℝ) (g : ℝ → ℝ) (p q : ℝ)
    (hg : ∀ x y u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → g (u * x + v * y) ≤ u * g x + v * g y)
    (h : HolPy.has_expect M P X p) (h' : HolPy.has_expect M P (fun w => g (X w)) q) : g p ≤ q := by
  obtain ⟨m, μ, hμ, hM, hP, ⟨-, h2, rfl⟩, -, h2', rfl⟩ := two h h'
  have hc : ConvexOn ℝ Set.univ g :=
    ⟨convex_univ, fun x _ y _ u v hu hv huv => hg x y u v hu hv huv⟩
  exact hc.map_integral_le (hc.continuousOn isOpen_univ) isClosed_univ (by simp) h2 h2'

/-! ### Concentration -/
/-- HolPy has `exp` in a later theory, so the bounds are stated with the limit of its series. -/
theorem exp_of_series {x e : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ range n, x ^ k / (k.factorial : ℝ)) atTop (nhds e)) :
    e = Real.exp x := by
  refine tendsto_nhds_unique h ?_
  have := (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  rwa [← Real.exp_eq_exp_ℝ] at this

theorem hoeffding (X : ℕ → a → ℝ) (p b c : ℕ → ℝ) (n : ℕ) (t e : ℝ) (hi : HolPy.indep M P X)
    (hX : ∀ i w, b i ≤ X i w ∧ X i w ≤ c i) (hp : ∀ i, HolPy.has_expect M P (X i) (p i))
    (ht : 0 ≤ t) (he : Tendsto (fun N => ∑ k ∈ range N,
      (-(2 * t ^ 2 / ∑ i ∈ range n, (c i - b i) ^ 2)) ^ k / (k.factorial : ℝ)) atTop (nhds e)) :
    P {w | t ≤ ∑ i ∈ range n, (X i w - p i)} ≤ e := by
  obtain ⟨m, μ, hμ, hM, hP, hm, hi⟩ := hi
  have hp' i : ∫ w, X i w ∂μ = p i := ((has_expect_iff hμ hM hP).1 (hp i)).2.2
  have hs i : HasSubgaussianMGF (fun w => X i w - p i) ((‖c i - b i‖₊ / 2) ^ 2) μ := by
    rw [← hp' i]
    exact hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (.of_forall fun w => hX i w)
  have hi' : iIndepFun (fun i w => X i w - p i) μ :=
    hi.comp (fun i x => x - p i) fun i => measurable_id.sub_const _
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi' (s := range n) (fun i _ => hs i) ht
  have hS : MeasurableSet {w | t ≤ ∑ i ∈ range n, (X i w - p i)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (hm i).sub_const _)
  rw [hP _ ((hM _).2 hS), exp_of_series he]
  refine h.trans (le_of_eq (congrArg _ ?_))
  have e2 : (2 * ((∑ i ∈ range n, (‖c i - b i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (∑ i ∈ range n, (c i - b i) ^ 2) / 2 := by
    push_cast
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by
      rw [div_pow, Real.norm_eq_abs, sq_abs]; ring
  push_cast at e2 ⊢
  rw [e2, div_div_eq_mul_div, neg_mul, neg_div, mul_comm]

/-- For `|d| ≤ c`, `exp (l d)` lies below its chord. -/
theorem exp_chord (l : ℝ) {c d : ℝ} (h : |d| ≤ c) :
    Real.exp (l * d) ≤ Real.cosh (l * c) + d * (Real.sinh (l * c) / c) := by
  have hc := (abs_nonneg d).trans h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : d = 0 := by linarith
    simp
  have h3 : -1 ≤ d / c := by rw [le_div_iff₀ hc]; linarith
  have h4 : d / c ≤ 1 := by rw [div_le_one hc]; exact h2
  have h5 : 0 ≤ (1 + d / c) / 2 := by linarith
  have h6 : 0 ≤ (1 - d / c) / 2 := by linarith
  have := convexOn_exp.2 (Set.mem_univ (l * c)) (Set.mem_univ (-(l * c))) h5 h6 (by ring)
  simp only [smul_eq_mul] at this
  have e1 : (1 + d / c) / 2 * (l * c) + (1 - d / c) / 2 * -(l * c) = l * d := by field_simp; ring
  rw [e1] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.cosh_eq, Real.sinh_eq]; ring

/-- The bound on the moment generating function in the Azuma–Hoeffding inequality. -/
theorem azuma_mgf {m : MeasurableSpace a} {μ : Measure a} [IsProbabilityMeasure μ]
    {G : Filtration ℕ m} {X : ℕ → a → ℝ} (h : Martingale X G μ) {c : ℕ → ℝ}
    (hc : ∀ n w, |X (n + 1) w - X n w| ≤ c n) (l : ℝ) (n : ℕ) :
    Integrable (fun w => Real.exp (l * (X n w - X 0 w))) μ ∧
      ∫ w, Real.exp (l * (X n w - X 0 w)) ∂μ ≤ Real.exp (l ^ 2 * (∑ k ∈ range n, c k ^ 2) / 2) := by
  have hX k : StronglyMeasurable[G k] (X k) := h.1 k
  have hZ k : StronglyMeasurable[G k] fun w => Real.exp (l * (X k w - X 0 w)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((hX k).sub ((hX 0).mono (G.mono k.zero_le))).const_mul l)
  have hb k w : |X k w - X 0 w| ≤ ∑ i ∈ range k, c i := by
    rw [← Finset.sum_range_sub (fun i => X i w)]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hc i w)
  have hZb k w : ‖Real.exp (l * (X k w - X 0 w))‖ ≤ Real.exp (|l| * ∑ i ∈ range k, c i) := by
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb k w) (abs_nonneg l)
  have hi k : Integrable (fun w => Real.exp (l * (X k w - X 0 w))) μ :=
    .of_bound ((hZ k).mono (G.le k)).aestronglyMeasurable _ (.of_forall (hZb k))
  refine ⟨hi n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    let Z w := Real.exp (l * (X n w - X 0 w))
    let D := X (n + 1) - X n
    have hD : Integrable D μ := (h.integrable _).sub (h.integrable _)
    have hZD : Integrable (Z * D) μ :=
      hD.bdd_mul ((hZ n).mono (G.le n)).aestronglyMeasurable (.of_forall (hZb n))
    have h0 : ∫ w, Z w * D w ∂μ = 0 := by
      have h1 : μ[Z * D | G n] =ᵐ[μ] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hZ n) hZD hD,
          condExp_sub (h.integrable (n + 1)) (h.integrable n) (G n), h.2 n (n + 1) n.le_succ,
          h.2 n n le_rfl] with w h1 h2 h3 h4
        rw [h1, Pi.mul_apply, h2, Pi.sub_apply, h3, h4, sub_self, mul_zero]; rfl
      have := integral_condExp (μ := μ) (f := Z * D) (G.le n)
      rw [integral_congr_ae h1] at this
      simpa using this.symm
    have hle w : Real.exp (l * (X (n + 1) w - X 0 w)) ≤
        Real.cosh (l * c n) * Z w + Real.sinh (l * c n) / c n * (Z w * D w) := by
      have e : l * (X (n + 1) w - X 0 w) = l * (X n w - X 0 w) + l * D w := by
        simp only [D, Pi.sub_apply]; ring
      rw [e, Real.exp_add]
      refine (mul_le_mul_of_nonneg_left (exp_chord l (hc n w)) (Real.exp_nonneg _)).trans
        (le_of_eq ?_)
      rw [show D w = X (n + 1) w - X n w from rfl]; ring
    calc ∫ w, Real.exp (l * (X (n + 1) w - X 0 w)) ∂μ
        ≤ ∫ w, Real.cosh (l * c n) * Z w + Real.sinh (l * c n) / c n * (Z w * D w) ∂μ :=
          integral_mono (hi _) (((hi n).const_mul _).add (hZD.const_mul _)) hle
      _ = Real.cosh (l * c n) * ∫ w, Z w ∂μ := by
          refine (integral_add ((hi n).const_mul _) (hZD.const_mul _)).trans ?_
          rw [integral_const_mul, integral_const_mul]
          change _ + _ * ∫ w, Z w * D w ∂μ = _
          rw [h0, mul_zero, add_zero]
      _ ≤ Real.exp ((l * c n) ^ 2 / 2) * Real.exp (l ^ 2 * (∑ k ∈ range n, c k ^ 2) / 2) :=
          mul_le_mul (Real.cosh_le_exp_half_sq _) ih (integral_nonneg fun _ => (Real.exp_nonneg _))
            (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, sum_range_succ]; ring_nf

theorem azuma (F : ℕ → Set (Set a)) (X : ℕ → a → ℝ) (c : ℕ → ℝ) (n : ℕ) (t e : ℝ)
    (h : HolPy.martingale M P F X) (hc : ∀ n w, |X (n + 1) w - X n w| ≤ c n) (ht : 0 ≤ t)
    (he : Tendsto (fun N => ∑ k ∈ range N,
      (-(t ^ 2 / (2 * ∑ i ∈ range n, c i ^ 2))) ^ k / (k.factorial : ℝ)) atTop (nhds e)) :
    P {w | t ≤ X n w - X 0 w} ≤ e := by
  obtain ⟨m, μ, G, hμ, hM, hP, hF, h⟩ := h
  have hX k : Measurable (X k) := (h.stronglyMeasurable k).measurable.mono (G.le k) le_rfl
  have hS : MeasurableSet {w | t ≤ X n w - X 0 w} :=
    measurableSet_le measurable_const ((hX n).sub (hX 0))
  rw [hP _ ((hM _).2 hS), exp_of_series he]
  set s := ∑ i ∈ range n, c i ^ 2
  have hs : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨hi, hb⟩ := azuma_mgf h hc (t / s) n
  refine (measure_ge_le_exp_mul_mgf t (div_nonneg ht hs) hi).trans ?_
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  rcases eq_or_ne s 0 with h | h
  · simp [h]
  · field_simp; ring

/-! ### Martingales -/
theorem optional_stopping (F : ℕ → Set (Set a)) (X : ℕ → a → ℝ) (T : a → ℕ) (N : ℕ) (p : ℝ)
    (h : HolPy.martingale M P F X) (hT : ∀ n, {w | T w ≤ n} ∈ F n) (hN : ∀ w, T w ≤ N)
    (hp : HolPy.has_expect M P (X 0) p) : HolPy.has_expect M P (fun w => X (T w) w) p := by
  obtain ⟨m, μ, G, hμ, hM, hP, hF, h⟩ := h
  obtain ⟨-, -, rfl⟩ := (has_expect_iff hμ hM hP).1 hp
  have hX k : Measurable (X k) := (h.stronglyMeasurable k).measurable.mono (G.le k) le_rfl
  let T' : a → WithTop ℕ := fun w => T w
  have hT' : IsStoppingTime G T' := fun n => by simpa [T'] using (hF _ _).1 (hT n)
  have h0 : IsStoppingTime G (fun _ => ((0 : ℕ) : WithTop ℕ)) := isStoppingTime_const G 0
  have hN' w : T' w ≤ N := by simpa [T'] using hN w
  have e : stoppedValue X T' = fun w => X (T w) w := rfl
  have e0 : stoppedValue X (fun _ => ((0 : ℕ) : WithTop ℕ)) = X 0 := rfl
  have hle : (fun _ => ((0 : ℕ) : WithTop ℕ)) ≤ T' := fun w => by simp [T']
  have h1 := h.submartingale.expected_stoppedValue_mono h0 hT' hle hN'
  have h2 := h.neg.submartingale.expected_stoppedValue_mono h0 hT' hle hN'
  have hTm : Measurable T := measurable_to_countable' fun n => by
    have e : {w | T' w = n} = T ⁻¹' {n} := by ext; simp [T']
    exact e ▸ G.le n _ (hT'.measurableSet_eq n)
  refine (has_expect_iff hμ hM hP).2 ⟨?_, ?_, ?_⟩
  · exact (measurable_from_prod_countable_right (f := fun p : ℕ × a => X p.1 p.2) hX).comp
      (hTm.prodMk measurable_id)
  · exact e ▸ integrable_stoppedValue ℕ hT' h.integrable hN'
  · rw [e, e0] at h1
    refine le_antisymm ?_ h1
    have : ∫ w, -X 0 w ∂μ ≤ ∫ w, -X (T w) w ∂μ := h2
    rw [integral_neg, integral_neg] at this
    linarith

theorem doob_maximal (F : ℕ → Set (Set a)) (X : ℕ → a → ℝ) (n : ℕ) (c p : ℝ)
    (h : HolPy.submartingale M P F X) (h0 : ∀ n w, 0 ≤ X n w) (hc : 0 ≤ c)
    (hp : HolPy.has_expect M P (X n) p) : c * P {w | ∃ k, k ≤ n ∧ c ≤ X k w} ≤ p := by
  obtain ⟨c, rfl⟩ : ∃ e : ℝ≥0, (e : ℝ) = c := ⟨⟨c, hc⟩, rfl⟩
  obtain ⟨m, μ, G, hμ, hM, hP, hF, h⟩ := h
  obtain ⟨-, -, rfl⟩ := (has_expect_iff hμ hM hP).1 hp
  have hX k : Measurable (X k) := (h.stronglyMeasurable k).measurable.mono (G.le k) le_rfl
  have hS : MeasurableSet {w | ∃ k, k ≤ n ∧ c ≤ X k w} := by
    have : {w | ∃ k, k ≤ n ∧ c ≤ X k w} = ⋃ k, ⋃ (_ : k ≤ n), {w | c ≤ X k w} := by ext; simp
    exact this ▸ .iUnion fun k => .iUnion fun _ => measurableSet_le measurable_const (hX k)
  have := maximal_ineq h (fun n w => h0 n w) (ε := c) n
  have e : {w | (c : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => X k w}
      = {w | ∃ k, k ≤ n ∧ c ≤ X k w} := by
    ext w; simp [Finset.le_sup'_iff]
  rw [e] at this
  rw [hP _ ((hM _).2 hS)]
  have h2 := (this.trans (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral (h.integrable n) (.of_forall (h0 n)))))
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg (h0 n))] at h3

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

/-! ### Fubini -/
theorem fubini [Nonempty a] {b : Type} (N : Set (Set b)) (Q : Set b → ℝ) (f : a → b → ℝ)
    (g G : a → ℝ) (H : b → ℝ) (c : ℝ)
    (hf : ∀ r, HolPy.joint_event M N fun x y => f x y ≤ r)
    (hg : ∀ x, HolPy.has_expect N Q (fun y => |f x y|) (g x)) (hc : HolPy.has_expect M P g c)
    (hG : ∀ x, HolPy.has_expect N Q (fun y => f x y) (G x))
    (hH : ∀ y, HolPy.has_expect M P (fun x => f x y) (H y)) :
    ∃ r, HolPy.has_expect M P G r ∧ HolPy.has_expect N Q H r := by
  obtain ⟨m, μ, hμ, hM, hP, -, hgi, -⟩ := hc
  obtain ⟨k, ν, hν, hN, hQ, -⟩ := hG (Classical.arbitrary a)
  simp only [has_expect_iff hμ hM hP, has_expect_iff hν hN hQ] at hg hG hH ⊢
  have hm : Measurable fun p : a × b => f p.1 p.2 := measurable_of_Iic fun r => by
    obtain ⟨m', k', hM', hN', h⟩ := hf r
    obtain rfl : m' = m := MeasurableSpace.ext fun s => (hM' s).symm.trans (hM s)
    obtain rfl : k' = k := MeasurableSpace.ext fun s => (hN' s).symm.trans (hN s)
    exact h
  obtain rfl : g = fun x => ∫ y, ‖f x y‖ ∂ν := funext fun x => (hg x).2.2.symm
  obtain rfl : G = fun x => ∫ y, f x y ∂ν := funext fun x => (hG x).2.2.symm
  obtain rfl : H = fun y => ∫ x, f x y ∂μ := funext fun y => (hH y).2.2.symm
  have hi : Integrable (fun p : a × b => f p.1 p.2) (μ.prod ν) :=
    (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun x => (hG x).2.1, hgi⟩
  exact ⟨_, ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, hi.integral_prod_left, rfl⟩,
    hm.stronglyMeasurable.integral_prod_left'.measurable, hi.integral_prod_right,
    (integral_integral_swap hi).symm⟩

end HolPyBridge
