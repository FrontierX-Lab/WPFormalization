import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRelaxedCoarea

/-! A two-sided distance-band bound for the original relaxed perimeter. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.DenseCheeger

open Set Filter MeasureTheory RelativeGeodesic
open WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open scoped ENNReal NNReal _root_.Topology

variable {X : Type*} [MetricSpace X]

private theorem clippedRamp_bounds (t ε s : ℝ) : clippedRamp t ε s ∈ Icc 0 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

omit [MetricSpace X] in
private theorem bounded_product_diff (p q : X → ℝ) (hp : ∀ x, p x ∈ Icc 0 1)
    (hq : ∀ x, q x ∈ Icc 0 1) (x y : X) :
    |p x * q x - p y * q y| ≤ |q x - q y| + |p x - p y| := by
  calc
    _ = |p x * (q x - q y) + (p x - p y) * q y| := by congr 1; ring
    _ ≤ |p x * (q x - q y)| + |(p x - p y) * q y| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hp x).1, abs_of_nonneg (hq y).1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hp x).2)
        (mul_le_of_le_one_right (abs_nonneg _) (hq y).2)

private theorem bounded_product_lipschitz (p q : X → ℝ) {K L : ℝ≥0}
    (hp : ∀ x, p x ∈ Icc 0 1) (hq : ∀ x, q x ∈ Icc 0 1)
    (hK : LipschitzWith K p) (hL : LipschitzWith L q) :
    LipschitzWith (K + L) (fun x => p x * q x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ := hK.dist_le_mul x y
  have h₂ := hL.dist_le_mul x y
  rw [Real.dist_eq] at h₁ h₂ ⊢
  exact (bounded_product_diff p q hp hq x y).trans
    (by simpa only [NNReal.coe_add, add_mul, add_comm] using add_le_add h₂ h₁)

private theorem bounded_product_slope (p q : X → ℝ) {K : ℝ≥0}
    (hp : ∀ x, p x ∈ Icc 0 1) (hq : ∀ x, q x ∈ Icc 0 1)
    (hK : LipschitzWith K p) (x : X) :
    localSlope (fun y => p y * q y) x ≤ localSlope q x + K := by
  unfold localSlope
  rw [ENNReal.iInf_add]
  refine le_iInf fun r => (iInf_le _ r).trans (iSup_le fun y => ?_)
  have hL := hK.dist_le_mul y.val x
  rw [Real.dist_eq] at hL
  have hd : 0 < dist y.val x := dist_pos.2 y.property.1
  calc
    _ ≤ ENNReal.ofReal ((|q y.val - q x| + |p y.val - p x|) / dist y.val x) :=
      ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
        (bounded_product_diff p q hp hq y.val x) hd.le))
    _ = ENNReal.ofReal (|q y.val - q x| / dist y.val x) +
        ENNReal.ofReal (|p y.val - p x| / dist y.val x) := by
      rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      refine add_le_add (le_iSup_of_le y le_rfl) ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd).2 hL)

private def radialMask (x₀ : X) (n : ℕ) : X → ℝ :=
  clippedRamp (-(2 * ((n : ℝ) + 1))) ((n : ℝ) + 1) ∘ fun x => -dist x x₀

private theorem radialMask_lipschitz (x₀ : X) (n : ℕ) :
    LipschitzWith (Real.toNNReal ((n : ℝ) + 1)⁻¹) (radialMask x₀ n) := by
  have h : LipschitzWith 1 (fun x : X => -dist x x₀) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul]
    rw [abs_le]
    have h₁ := dist_triangle x y x₀
    have h₂ := dist_triangle y x x₀
    rw [dist_comm y x] at h₂
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  unfold radialMask
  simpa only [mul_one] using (lipschitzWith_clippedRamp _ (by positivity : 0 < (n : ℝ) + 1)).comp h

private theorem radialMask_compact [ProperSpace X] (x₀ : X) (n : ℕ) :
    HasCompactSupport (radialMask x₀ n) := by
  apply (isCompact_closedBall x₀ (2 * ((n : ℝ) + 1))).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  apply hx
  exact clippedRamp_eq_zero (by positivity) (by
    have hn : 2 * ((n : ℝ) + 1) < dist x x₀ := lt_of_not_ge h
    linarith)

private theorem radialMask_eventually_one (x₀ x : X) :
    ∀ᶠ n : ℕ in atTop, radialMask x₀ n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (dist x x₀)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact clippedRamp_eq_one (by positivity) (by linarith)

/-- A symmetric ramp uses both sides of the cut but has slope at most
`1/(2ε)` in that band. A second cutoff dispatches the actual cusp tails. -/
theorem perimeter_le_of_signed_band [MeasurableSpace X] [ProperSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X)
    (f : X → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (hslope : ∀ᵐ x ∂μ, localSlope f x ≤ 1) (hzero : μ {x | f x = 0} = 0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (B : ℕ → ℝ≥0∞) (L : ℝ≥0∞)
    (hband : ∀ᶠ n in atTop, ENNReal.ofReal (2 * ε n)⁻¹ * μ {x | |f x| ≤ ε n} ≤ B n)
    (hlim : Tendsto B atTop (𝓝 L)) :
    perimeter μ {x | 0 < f x} (measurableSet_lt measurable_const hf.continuous.measurable)
      (measure_ne_top μ _) ≤ L := by
  let D : Set X := {x | 0 < f x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf.continuous.measurable
  let ramp (n : ℕ) := clippedRamp (-ε n) (2 * ε n) ∘ f
  let G (n : ℕ) (x : X) := radialMask x₀ n x * ramp n x
  have hp n x : radialMask x₀ n x ∈ Icc 0 1 := clippedRamp_bounds _ _ _
  have hq n x : ramp n x ∈ Icc 0 1 := clippedRamp_bounds _ _ _
  have hg n x : G n x ∈ Icc 0 1 := ⟨mul_nonneg (hp n x).1 (hq n x).1,
    (mul_le_mul_of_nonneg_left (hq n x).2 (hp n x).1).trans (by simpa using (hp n x).2)⟩
  have hlip n := bounded_product_lipschitz (radialMask x₀ n) (ramp n) (hp n) (hq n)
    (radialMask_lipschitz x₀ n) ((lipschitzWith_clippedRamp _ (mul_pos two_pos (hε n))).comp hf)
  have hmeas n : Measurable (G n) := (hlip n).continuous.measurable
  have hLp n : MemLp (G n) 1 μ := MemLp.of_bound (hmeas n).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg n x).1]; exact (hg n x).2)
  let U : ℕ → CompactLipschitzL1 μ := fun n =>
    ⟨G n, (radialMask_compact x₀ n).mul_right, ⟨_, hlip n⟩, hLp n⟩
  let I : X → ℝ := D.indicator fun _ => 1
  have hI : MemLp I 1 μ := (memLp_const (1 : ℝ)).indicator hD
  have hmI : Measurable I := measurable_const.indicator hD
  have hIbound x : I x ∈ Icc 0 1 := by by_cases h : x ∈ D <;> simp [I, h]
  have hPoint : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, G n x = I x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with x hx
    have hx' : f x ≠ 0 := hx
    rcases lt_or_gt_of_ne hx' with hn | hp'
    · filter_upwards [hεlim.eventually_lt_const (neg_pos.mpr hn)] with n he
      have hD' : x ∉ D := hn.not_gt
      have hr : ramp n x = 0 := clippedRamp_eq_zero (mul_pos two_pos (hε n)) (by linarith)
      simp [G, hr, I, hD']
    · filter_upwards [hεlim.eventually_lt_const hp', radialMask_eventually_one x₀ x] with n he hm
      have hD' : x ∈ D := hp'
      have hr : ramp n x = 1 := clippedRamp_eq_one (mul_pos two_pos (hε n)) (by linarith)
      simp [G, hr, hm, I, hD']
  have hDCT : Tendsto (fun n => ∫⁻ x, ‖G n x - I x‖ₑ ∂μ) atTop (𝓝 0) := by
    have hm n : Measurable (fun x => ‖G n x - I x‖ₑ) := ((hmeas n).sub hmI).enorm
    have hb n x : ‖G n x - I x‖ₑ ≤ (1 : ℝ≥0∞) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [(hg n x).1, (hIbound x).2],
        by linarith [(hg n x).2, (hIbound x).1]⟩)
    have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => ‖G n x - I x‖ₑ) atTop (𝓝 0) := by
      filter_upwards [hPoint] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hx] with n hn
      simp [hn]
    simpa using tendsto_lintegral_filter_of_dominated_convergence
      (μ := μ) (f := fun _ => 0) (fun _ => 1) (Eventually.of_forall hm)
      (Eventually.of_forall fun n => Eventually.of_forall (hb n)) (by simp) hpt
  have hLpConv : Tendsto (fun n => (U n).toL1) atTop
      (𝓝 (indicatorConstLp 1 hD (measure_ne_top μ D) (1 : ℝ))) := by
    have heq : hI.toLp I = indicatorConstLp 1 hD (measure_ne_top μ D) (1 : ℝ) := by
      apply Lp.ext
      exact hI.coeFn_toLp.trans indicatorConstLp_coeFn.symm
    rw [← heq]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hLp I hI).mpr
    have hm n : AEStronglyMeasurable (G n - I) μ :=
      (hmeas n).aestronglyMeasurable.sub hmI.aestronglyMeasurable
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hm _), Pi.sub_apply]
    exact hDCT
  let err (n : ℕ) := ENNReal.ofReal (((n : ℝ) + 1)⁻¹) * μ univ
  have hVar : ∀ᶠ n in atTop, compactLipschitzVariation μ (U n) ≤ B n + err n := by
    filter_upwards [hband] with n hn
    let C : Set X := {x | |f x| ≤ ε n}
    have hC : MeasurableSet C := measurableSet_le hf.continuous.measurable.abs measurable_const
    let a := ENNReal.ofReal (2 * ε n)⁻¹
    have hle : (∫⁻ x, localSlope (G n) x ∂μ) ≤
        ∫⁻ x, C.indicator (fun _ => a) x + ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hslope] with x hx
      have hprod := bounded_product_slope (radialMask x₀ n) (ramp n) (hp n) (hq n)
        (radialMask_lipschitz x₀ n) x
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at hprod
      apply hprod.trans (add_le_add ?_ le_rfl)
      have hEq : f x ∈ Icc (-ε n) (-ε n + 2 * ε n) ↔ x ∈ C := by
        simp only [C, mem_ofPred_eq, abs_le, mem_Icc]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩
      have hr := localSlope_clippedRamp_le f hf.continuous (-ε n) (mul_pos two_pos (hε n)) x
      by_cases hc : x ∈ C
      · rw [if_pos (hEq.mpr hc)] at hr
        apply hr.trans
        rw [indicator_of_mem hc]
        exact (mul_le_mul_of_nonneg_left hx bot_le).trans_eq (mul_one _)
      · rw [if_neg (fun h => hc (hEq.mp h))] at hr
        rw [indicator_of_notMem hc]
        exact hr
    rw [lintegral_add_right _ measurable_const, lintegral_const, lintegral_indicator hC,
      lintegral_const, Measure.restrict_apply_univ] at hle
    exact hle.trans (add_le_add (show a * μ C ≤ B n from hn) le_rfl)
  have herr : Tendsto err atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [one_div, Function.comp_apply, ENNReal.ofReal_zero, zero_mul, err] using
      ENNReal.Tendsto.mul_const h (Or.inr (measure_ne_top μ univ))
  calc
    _ ≤ liminf (fun n => compactLipschitzVariation μ (U n)) atTop :=
      iInf_le_of_le U (iInf_le_of_le hLpConv le_rfl)
    _ ≤ liminf (fun n => B n + err n) atTop := liminf_le_liminf hVar
    _ = L := by simpa only [add_zero] using (hlim.add herr).liminf_eq

end WP.Spectral.DenseCheeger
