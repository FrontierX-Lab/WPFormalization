import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformExcursionHeight

/-! The original scalar bridge depth equals the uniform excursion height in distribution. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The negative minimum of the literal ordinary unit Wiener bridge has the same distribution
as the height at a uniform time of the literal normalized radial excursion. -/
theorem original_wienerBridge_depth_eq_uniformExcursionHeight_lintegral
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f (-a) ∂(ordinaryScalarBridgeMeasure 1 0 0).map (compactWienerMinimum 1)) =
      ∫⁻ r in Ioo 0 1, ∫⁻ e, f (e r) ∂normalizedExcursionRadialBridgeLaw.toMeasure := by
  rw [original_normalizedExcursion_uniformHeight_lintegral f hf,
    ordinaryScalarBridgeMinimum_law 1 zero_lt_one 0 0, min_self]
  let ρ (a : ℝ) := ENNReal.ofReal (positiveBridgeMinimumRawDensity 1 0 0 a)
  have hρ : Measurable ρ := by
    unfold ρ positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
    fun_prop
  have hTest : Measurable (fun a => f (-a)) := hf.comp measurable_neg
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hTest]
  let K (x : ℝ) := ρ (-x) * f x
  have hK : Measurable K := (hρ.comp measurable_neg).mul hf
  have hInv : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hSet : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  have hChange := hInv.setLIntegral_comp_preimage (measurableSet_Ioi (a := (0 : ℝ))) hK
  rw [hSet] at hChange
  simp only [K, neg_neg] at hChange
  change (∫⁻ a in Iio 0, ρ a * f (-a)) = _
  rw [hChange]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x _
  have hDensity : positiveBridgeMinimumRawDensity 1 0 0 (-x) =
      4 * x * Real.exp (-2 * x ^ 2) := by
    unfold positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
    simp only [add_zero, zero_sub, neg_neg, NNReal.coe_one, div_one]
    rw [show -2 * x * x = -2 * x ^ 2 by ring]
    ring
  exact congrArg (fun y : ℝ => ENNReal.ofReal y * f x) hDensity

end WP.V5.Brownian.MeasuredReroot
