import Papers.WP.Proof.Local.AngularRowVariance
import Papers.WP.Proof.Local.AngularEnergyLimit

/-! Integrate the angular tail against the stationary parent law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open ProbabilityTheory

theorem stationary_integral_real {f : SpineType → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂actualStationaryMeasure) =
      ∫ t in 0..Real.pi, stationaryTypeDensity t * f (validAngle t) := by
  have h : (∫ x, f x ∂actualStationaryMeasure) =
      ∫ t, f (validAngle t) ∂stationaryTypeMeasure := by
    rw [← actualStationaryMeasure_map, integral_map (f := fun t => f (validAngle t))
      measurable_subtype_coe.aemeasurable
      (hf.comp measurable_validAngle).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    rw [validAngle_of_valid x x.property]
  rw [h,stationaryTypeMeasure,integral_withDensity_eq_integral_toReal_smul
    actual_stationary_density_continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le Real.pi_pos.le,← restrict_Ico_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [ENNReal.toReal_ofReal (actual_stationary_density_nonneg t (Ico_subset_Icc_self ht)),
    smul_eq_mul]

theorem stationary_kernel_integral {f : SpineType → ℝ}
    (hi : Integrable f actualStationaryMeasure) :
    Integrable (fun x => ∫ y, f y ∂actualSpineKernel x) actualStationaryMeasure ∧
    (∫ x, ∫ y, f y ∂actualSpineKernel x ∂actualStationaryMeasure) =
      ∫ x, f x ∂actualStationaryMeasure := by
  have hμ : actualSpineKernel ∘ₘ actualStationaryMeasure = actualStationaryMeasure :=
    actualSpineKernel_invariant
  have hw : Integrable f (actualSpineKernel ∘ₘ actualStationaryMeasure) := hμ.symm ▸ hi
  have hj : Integrable (fun p : SpineType × SpineType => f p.2)
      (actualStationaryMeasure ⊗ₘ actualSpineKernel) :=
    (Measure.integrable_compProd_snd_iff hw.aestronglyMeasurable).mpr hw
  refine ⟨hj.integral_compProd, ?_⟩
  have hs : (actualStationaryMeasure ⊗ₘ actualSpineKernel).map Prod.snd =
      actualStationaryMeasure :=
    (Measure.snd_compProd actualStationaryMeasure actualSpineKernel).trans hμ
  rw [← Measure.integral_compProd hj]
  have hi' : Integrable f ((actualStationaryMeasure ⊗ₘ actualSpineKernel).map Prod.snd) :=
    hs.symm ▸ hi
  have he := integral_map measurable_snd.aemeasurable hi'.aestronglyMeasurable
  rw [hs] at he
  exact he.symm

theorem measurable_tailEnergy {e : ℝ} (he : 0 < e) : Measurable (tailEnergy e) := by
  have h := (actualRegularizedPoissonNumerator_continuous he).mul
    (continuous_actualRegularizedCotangent he)
  have ht : Continuous (fun x => ∫ t in x..Real.pi,
      actualRegularizedPoissonNumerator e t * actualRegularizedCotangent e t) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable x Real.pi)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt
  exact ((ht.measurable.comp measurable_subtype_coe).const_mul _).div
    (actual_H_continuous.measurable.comp measurable_subtype_coe)

theorem stationary_tailEnergy {e : ℝ} (he : 0 < e) :
    (∫ x, tailEnergy e x ∂actualStationaryMeasure) =
      2 * angularEnergy e / |Real.cos firstJ₀Zero| := by
  have h := (actualRegularizedPoissonNumerator_continuous he).mul
    (continuous_actualRegularizedCotangent he)
  have ht : angularEnergy e =
      ∫ x in 0..Real.pi, -(deriv H (Real.pi-x)) * (∫ t in x..Real.pi,
        actualRegularizedPoissonNumerator e t * actualRegularizedCotangent e t) :=
    (actual_reflected_H_deriv_tail_integral h).symm
  rw [stationary_integral_real (measurable_tailEnergy he),ht,abs_of_neg actual_cos_first_zero_neg,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
    intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le,
    ← restrict_Ico_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [validAngle_of_valid t ht,stationaryTypeDensity,tailEnergy]
  dsimp only
  field_simp [(criticalH_native_pos t ht).ne',actual_cos_first_zero_neg.ne]

end WP.V5.Brownian.BC.StationaryLabelPair
