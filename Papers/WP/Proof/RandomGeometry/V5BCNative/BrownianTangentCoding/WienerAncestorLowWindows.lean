import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw
import Papers.WP.Proof.Probability.StandardWiener
import Math.Probability.BrownianMinimumReflection

/-! Brownian scaling and the small lower-window threshold needed for the
three low ancestor labels of Curien–Le Gall (9). -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

/-- Multiply time by `a²` and divide Brownian heights by `a`. -/
def wienerRescale (a : ℝ≥0) (B : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => (a : ℝ)⁻¹ * B (a ^ 2 * t),
    continuous_const.mul (B.continuous.comp (continuous_const.mul continuous_id))⟩

theorem measurable_wienerRescale (a : ℝ≥0) : Measurable (wienerRescale a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => measurable_const.mul (ContinuousMap.measurable_eval (a ^ 2 * t))

theorem standardWienerPathLaw_map_rescale (a : ℝ≥0) (ha : 0 < a) :
    standardWienerPathLaw.toMeasure.map (wienerRescale a) = standardWienerPathLaw.toMeasure := by
  have hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  refine (gaussian_continuous_readout_law_eq _ _ (wienerRescale a) id (measurable_wienerRescale a)
    measurable_id ?_ hW.isGaussianProcess ?_ ?_).trans Measure.map_id
  · exact (hW.isGaussianProcess.comp_right (fun t => a ^ 2 * t)).smul (fun _ => (a : ℝ)⁻¹)
  · intro t
    change (∫ B : C(ℝ≥0, ℝ), (a : ℝ)⁻¹ * B (a ^ 2 * t) ∂standardWienerPathLaw.toMeasure) =
      ∫ B : C(ℝ≥0, ℝ), B t ∂standardWienerPathLaw.toMeasure
    rw [integral_const_mul, hW.integral_eval, mul_zero, hW.integral_eval]
  · intro s t
    change cov[fun B : C(ℝ≥0, ℝ) => (a : ℝ)⁻¹ * B (a ^ 2 * s),
      fun B => (a : ℝ)⁻¹ * B (a ^ 2 * t); standardWienerPathLaw.toMeasure] =
      cov[fun B : C(ℝ≥0, ℝ) => B s, fun B => B t; standardWienerPathLaw.toMeasure]
    have hMin : min ((a : ℝ) ^ 2 * (s : ℝ)) ((a : ℝ) ^ 2 * (t : ℝ)) =
        (a : ℝ) ^ 2 * min (s : ℝ) (t : ℝ) := by
      rcases le_total (s : ℝ) (t : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (sq_nonneg _))]
      · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))]
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_fun_eval, hW.covariance_fun_eval,
      NNReal.coe_min, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, hMin]
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp

private def wienerLowWindow (u v : ℝ≥0) (c : ℝ) : Set C(ℝ≥0, ℝ) :=
  {B | ∃ t ∈ Icc u v, B t < -c}

private theorem measurableSet_wienerLowWindow (u v : ℝ≥0) (c : ℝ) :
    MeasurableSet (wienerLowWindow u v c) := by
  have hEq : (wienerLowWindow u v c)ᶜ = ⋂ t : Icc u v, {B : C(ℝ≥0, ℝ) | -c ≤ B t} := by
    ext B
    simp only [wienerLowWindow, mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt, mem_iInter, Subtype.forall]
  apply MeasurableSet.of_compl
  rw [hEq]
  exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet

private theorem ae_wiener_negative_unit :
    ∀ᵐ B : C(ℝ≥0, ℝ) ∂standardWienerPathLaw.toMeasure, ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧ B t < 0 := by
  let μ := standardWienerPathLaw.toMeasure
  let F : Set C(ℝ≥0, ℝ) := {B | ∀ t : ℝ≥0, t ≤ 1 → 0 ≤ B t}
  have hReflect := (WP.Probability.BrownianReflection.minimum_reflection μ
    (fun t (B : C(ℝ≥0, ℝ)) => B t) coordinate_isBrownian_standardWienerPathLaw 0 le_rfl).2
  have hReal : μ.real F = 0 := le_antisymm (by simpa only [F, neg_zero, mul_zero] using hReflect)
    ENNReal.toReal_nonneg
  have hF : μ F = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hReal
  have hNeg : ∀ᵐ B ∂μ, B ∉ F := ae_iff.mpr (by simpa using hF)
  filter_upwards [hNeg, coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero]
    with B hB h0
  simp only [F, mem_ofPred_eq, not_forall, not_le] at hB
  obtain ⟨t, ht, hlow⟩ := hB
  refine ⟨t, pos_of_ne_zero ?_, ht, hlow⟩
  intro h
  rw [h, h0] at hlow
  exact (lt_irrefl (0 : ℝ)) hlow

private theorem wienerLowWindow_unit_high_probability {p : ℝ≥0∞} (hp : p < 1) :
    ∃ θ : ℝ≥0, 0 < θ ∧ θ ≤ 1 ∧ p < standardWienerPathLaw.toMeasure (wienerLowWindow θ 1 θ) := by
  let μ := standardWienerPathLaw.toMeasure
  let θ (n : ℕ) : ℝ≥0 := 1 / (n + 1)
  let E (n : ℕ) := wienerLowWindow (θ n) 1 (θ n)
  have hθpos (n : ℕ) : 0 < θ n := by dsimp [θ]; positivity
  have hθle (n : ℕ) : θ n ≤ 1 := by
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hMono : Monotone E := by
    intro n m hnm B hB
    obtain ⟨t, ht, hlow⟩ := hB
    have hθ : θ m ≤ θ n := by
      dsimp only [θ]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    exact ⟨t, ⟨hθ.trans ht.1, ht.2⟩, hlow.trans_le (neg_le_neg (NNReal.coe_le_coe.mpr hθ))⟩
  have hFull : ∀ᵐ B ∂μ, B ∈ ⋃ n, E n := by
    filter_upwards [ae_wiener_negative_unit] with B hB
    obtain ⟨t, ht, h1, hneg⟩ := hB
    have hPos : 0 < min (t : ℝ) (-B t) := lt_min (by exact_mod_cast ht) (neg_pos.mpr hneg)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hPos
    have hBound : (θ n : ℝ) < min (t : ℝ) (-B t) := by
      simpa only [θ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using hn
    apply mem_iUnion.mpr
    refine ⟨n, t, ⟨?_, h1⟩, ?_⟩
    · exact_mod_cast (hBound.trans_le (min_le_left _ _)).le
    · linarith only [hBound.trans_le (min_le_right _ _)]
  have hMeasure : μ (⋃ n, E n) = 1 := by
    have hEq : (⋃ n, E n) =ᵐ[μ] univ := hFull.mono (fun B hB => propext ⟨fun _ => mem_univ _, fun _ => hB⟩)
    exact (measure_congr hEq).trans measure_univ
  have hLimit := tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hMeasure] at hLimit
  obtain ⟨n, hn⟩ := (hLimit.eventually (lt_mem_nhds hp)).exists
  exact ⟨θ n, hθpos n, hθle n, hn⟩

private theorem wienerLowWindow_of_rescale {θ a u : ℝ≥0} (ha : 0 < a) {c : ℝ}
    (hu : u ≤ a ^ 2 * θ) (hc : c ≤ (a : ℝ) * θ) :
    standardWienerPathLaw.toMeasure (wienerLowWindow θ 1 θ) ≤
      standardWienerPathLaw.toMeasure (wienerLowWindow u (a ^ 2) c) := by
  nth_rw 1 [← standardWienerPathLaw_map_rescale a ha]
  rw [Measure.map_apply (measurable_wienerRescale a)
    (measurableSet_wienerLowWindow _ _ _)]
  apply measure_mono
  intro B hB
  obtain ⟨t, ht, hLow⟩ := hB
  refine ⟨a ^ 2 * t, ⟨hu.trans (by gcongr; exact ht.1), ?_⟩, ?_⟩
  · calc
      a ^ 2 * t ≤ a ^ 2 * 1 := by gcongr; exact ht.2
      _ = a ^ 2 := mul_one _
  · have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    change (a : ℝ)⁻¹ * B (a ^ 2 * t) < -(θ : ℝ) at hLow
    have hScaled := (div_lt_iff₀ ha').1 (show B (a ^ 2 * t) / (a : ℝ) < -(θ : ℝ) by rw [div_eq_inv_mul]; exact hLow)
    exact hScaled.trans_le (by linarith only [hc])

/-- The three actual ancestor-height intervals of (9) have simultaneous
strict low labels under standard Wiener law with arbitrarily high probability. -/
theorem wiener_three_low_ancestor_windows (c δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A : ℝ≥0, 1 < A ∧ 1 - δ < standardWienerPathLaw.toMeasure.real
      {B | (∃ t ∈ Icc 0 A, B t < -c) ∧ (∃ t ∈ Icc A (A ^ 2), B t < -c) ∧
        (∃ t ∈ Icc (A ^ 2) (A ^ 4), B t < -c)} := by
  let μ := standardWienerPathLaw.toMeasure
  let p := ENNReal.ofReal (1 - δ / 4)
  have hp : p < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨θ, hθ, _, hGood⟩ := wienerLowWindow_unit_high_probability hp
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (1 / (θ : ℝ)) (c / (θ : ℝ))))
  let a : ℝ≥0 := n
  have haR : (1 : ℝ) < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have ha : 1 < a := by change 1 < (n : ℝ≥0); exact_mod_cast haR
  have hθa : 1 ≤ (a : ℝ) * θ := (div_le_iff₀ hθR).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn.le))
  have hca : c ≤ (a : ℝ) * θ := (div_le_iff₀ hθR).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn.le))
  let A : ℝ≥0 := a ^ 2
  have haA : a ≤ A := by calc
    a = a * 1 := (mul_one _).symm
    _ ≤ a * a := by gcongr
    _ = A := (pow_two a).symm
  have hAA : A ≤ A ^ 2 := by calc
    A = A * 1 := (mul_one _).symm
    _ ≤ A * A := by gcongr; exact ha.le.trans haA
    _ = A ^ 2 := (pow_two A).symm
  have hScale (s : ℝ≥0) (hs : a ≤ s) : c ≤ (s : ℝ) * θ :=
    hca.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) θ.property)
  have hLower (s : ℝ≥0) (hs : a ≤ s) : s ≤ s ^ 2 * θ := by
    have hOne : 1 ≤ s * θ := by
      exact_mod_cast hθa.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) θ.property)
    have h : s * 1 ≤ s * (s * θ) := by gcongr
    simpa only [mul_one, ← mul_assoc, ← pow_two] using h
  let E₁ := wienerLowWindow 0 A c
  let E₂ := wienerLowWindow A (A ^ 2) c
  let E₃ := wienerLowWindow (A ^ 2) (A ^ 4) c
  have h₁ : p < μ E₁ := hGood.trans_le (wienerLowWindow_of_rescale (lt_trans zero_lt_one ha)
    (by positivity) hca)
  have h₂ : p < μ E₂ := hGood.trans_le (wienerLowWindow_of_rescale (lt_trans zero_lt_one (ha.trans_le haA))
    (hLower A haA) (hScale A haA))
  have h₃ : p < μ E₃ := hGood.trans_le (by
    simpa only [← pow_mul, Nat.reduceMul] using
      wienerLowWindow_of_rescale (lt_trans zero_lt_one (ha.trans_le (haA.trans hAA)))
        (hLower (A ^ 2) (haA.trans hAA)) (hScale (A ^ 2) (haA.trans hAA)))
  have hReal (E : Set C(ℝ≥0, ℝ)) (hE : p < μ E) : 1 - δ / 4 < μ.real E := by
    change 1 - δ / 4 < (μ E).toReal
    have h := ENNReal.toReal_strict_mono (measure_ne_top μ E) hE
    simpa only [p, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ / 4)] using h
  have hm₁ : MeasurableSet E₁ := measurableSet_wienerLowWindow _ _ _
  have hm₂ : MeasurableSet E₂ := measurableSet_wienerLowWindow _ _ _
  have hm₃ : MeasurableSet E₃ := measurableSet_wienerLowWindow _ _ _
  have hUnion : μ.real (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ)) ≤ μ.real E₁ᶜ + (μ.real E₂ᶜ + μ.real E₃ᶜ) := by
    calc
      _ ≤ μ.real E₁ᶜ + μ.real (E₂ᶜ ∪ E₃ᶜ) := measureReal_union_le _ _
      _ ≤ _ := by gcongr; exact measureReal_union_le _ _
  rw [← compl_inter, ← compl_inter, probReal_compl_eq_one_sub (hm₁.inter (hm₂.inter hm₃)),
    probReal_compl_eq_one_sub hm₁, probReal_compl_eq_one_sub hm₂, probReal_compl_eq_one_sub hm₃] at hUnion
  refine ⟨A, ha.trans_le haA, ?_⟩
  change 1 - δ < μ.real (E₁ ∩ (E₂ ∩ E₃))
  linarith only [hδ, hUnion, hReal E₁ h₁, hReal E₂ h₂, hReal E₃ h₃]

end WP.V5.Brownian.TangentCoding
