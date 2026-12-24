import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarRadialSampleExpectations
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformRotatedAnchoredClock

/-! The exact finite sample comparison on the genuine original continuous paths,
using prefixes of a common infinite iid physical clock source. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev Time := Icc (0 : ℝ) 1

theorem isProbability_originalUnitScalarPathLaw :
    IsProbabilityMeasure originalUnitScalarPathLaw := by
  apply (Measure.isProbabilityMeasure_map_iff
    (measurable_originalScalarUnitPath 1 rfl).aemeasurable).2
  unfold ordinaryScalarBridgeMeasure
  have hf : Measurable (fun g : C(Iic (1 : ℝ≥0), ℝ) =>
      attachScalarBridgeEndpoints 1 0 (0, g)) :=
    (measurable_attachScalarBridgeEndpoints 1 0).comp measurable_prodMk_left
  apply (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
  exact (Measure.isProbabilityMeasure_map_iff (measurable_wienerCompactBridge 1).aemeasurable).2
    inferInstance

private theorem measurable_radialGridHeights_for_expectation (n : ℕ) :
    Measurable (radialGridHeights n) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd.fst

/-- The scalar path observations use its actual rotated sorted physical samples and
the radial path observations use the original unrotated sorted independent samples. -/
theorem originalScalarRadial_infiniteSampleHeights_lintegral (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s, ∫⁻ e, F (observeOriginalRootedScalarHeights n
        (e, sortedOriginalUniformTimes n (prefixOriginalUniformClock n s)))
      ∂originalUnitScalarPathLaw ∂originalUniformClockSequence) =
    ∫⁻ s, ∫⁻ e, F (fun i => e (sortedOriginalUniformTimes (n + 1)
        (prefixOriginalUniformClock (n + 1) s) i))
      ∂normalizedExcursionRadialBridgeLaw.toMeasure ∂originalUniformClockSequence := by
  let S (v : Fin n → ℝ) := ∫⁻ e, F (observeOriginalRootedScalarHeights n (e, v))
    ∂originalUnitScalarPathLaw
  let R (v : Fin (n + 1) → ℝ) := ∫⁻ e, F (fun i => e (v i))
    ∂normalizedExcursionRadialBridgeLaw.toMeasure
  let G := F ∘ radialGridHeights n
  have hG : Measurable G := hF.comp (measurable_radialGridHeights_for_expectation n)
  let := isProbability_originalUnitScalarPathLaw
  have hS : Measurable S := by
    exact (hF.comp ((measurable_observeOriginalRootedScalarHeights n).comp
      measurable_swap)).lintegral_prod_right' (ν := originalUnitScalarPathLaw)
  have hR : Measurable R := by
    have hV : Measurable (fun p : (Fin (n + 1) → ℝ) × C(ℝ, ℝ) => fun i => p.2 (p.1 i)) :=
      measurable_pi_iff.mpr fun i => continuous_eval.measurable.comp
        (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    exact (hF.comp hV).lintegral_prod_right' (ν := normalizedExcursionRadialBridgeLaw.toMeasure)
  change (∫⁻ s, (S ∘ sortedOriginalUniformTimes n) (prefixOriginalUniformClock n s)
    ∂originalUniformClockSequence) =
    ∫⁻ s, (R ∘ sortedOriginalUniformTimes (n + 1)) (prefixOriginalUniformClock (n + 1) s)
      ∂originalUniformClockSequence
  rw [(originalUniformClockSequence_prefix_measurePreserving n).lintegral_comp
      (hS.comp (measurable_sortedOriginalUniformTimes n)),
    (originalUniformClockSequence_prefix_measurePreserving (n + 1)).lintegral_comp
      (hR.comp (measurable_sortedOriginalUniformTimes (n + 1)))]
  change (∫⁻ v, S (sortedOriginalUniformTimes n v)
      ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1))) =
    ∫⁻ v, R (sortedOriginalUniformTimes (n + 1) v)
      ∂Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1))
  rw [original_sortedUniformTimes_lintegral n S hS,
    original_sortedUniformTimes_lintegral (n + 1) R hR]
  have hScalar : (∫⁻ v in originalOrderedUniformTimes n, S v) =
      originalUniformRootedScalarGrid n G := by
    unfold originalUniformRootedScalarGrid
    exact setLIntegral_congr_fun (measurableSet_originalOrderedUniformTimes n)
      (fun v hv => (originalFixedScalarGridRootedHeights_lintegral n v hv F hF).symm)
  have hRadial : (∫⁻ v in originalOrderedUniformTimes (n + 1), R v) =
      originalUniformPinnedRadialGrid n G := by
    unfold originalUniformPinnedRadialGrid
    exact setLIntegral_congr_fun (measurableSet_originalOrderedUniformTimes (n + 1))
      (fun v hv => (originalFixedRadialGridHeights_lintegral n v hv F hF).symm)
  rw [hScalar, hRadial]
  exact original_uniformRootedScalarGrid_eq_pinnedRadialGrid n G hG

end WP.V5.Brownian.MeasuredReroot
