import Papers.WP.Proof.Analysis.Cohomology.ComplexInversionIntegral
import Papers.WP.Proof.Geometry.FubiniStudyCurvature
import Papers.WP.Proof.Geometry.FubiniStudyMeasure

/-! The original smooth Fubini–Study measure agrees across the finite and
infinite charts of the projective line. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal WP.Geometry.FubiniStudy

namespace WP.Geometry.FubiniStudy

theorem planarFSMeasure_singleton (z : ℂ) : planarFSMeasure {z} = 0 := by
  rw [planarFSMeasure, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_eq_zero.mpr (measure_singleton z), lintegral_zero_measure]

theorem projectiveFSMeasure_finite_singleton (z : ℂ) :
    projectiveFSMeasure {OnePoint.some z} = 0 := by
  rw [projectiveFSMeasure, Measure.map_apply onePoint_some_measurable (measurableSet_singleton _)]
  have h : (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' {OnePoint.some z} = {z} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff]
    exact OnePoint.coe_injective.eq_iff
  rw [h, planarFSMeasure_singleton]

theorem planarFSMeasure_map_inv : planarFSMeasure.map (fun z : ℂ => z⁻¹) = planarFSMeasure := by
  ext s hs
  have hInv : Measurable (fun z : ℂ => z⁻¹) := measurable_inv
  have hPre := hInv hs
  have hNonneg (μ : Measure ℂ) : 0 ≤ᵐ[μ] fsDensity :=
    Filter.Eventually.of_forall fun z => (fsDensity_pos z).le
  have h₁ : IntegrableOn fsDensity ((fun z : ℂ => z⁻¹) ⁻¹' s) :=
    fsDensity_integrable.integrableOn
  have h₂ : IntegrableOn fsDensity s := fsDensity_integrable.integrableOn
  rw [Measure.map_apply hInv hs, planarFSMeasure, withDensity_apply _ hPre,
    withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal h₁ (hNonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h₂ (hNonneg _)]
  congr 1
  rw [← integral_indicator hPre, ← integral_indicator hs]
  calc
    _ = ∫ z : ℂ, (‖z‖⁻¹ ^ 4 : ℝ) • s.indicator fsDensity z⁻¹ := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
      have hDensity : (‖z‖⁻¹ ^ 4 : ℝ) * fsDensity z⁻¹ = fsDensity z := by
        rw [mul_comm]
        simpa only [norm_neg, norm_inv, norm_pow, ← inv_pow, ← pow_mul] using
          fsDensity_inverse_chart z hz
      by_cases hx : z⁻¹ ∈ s
      · simpa only [mem_preimage, indicator_of_mem, hx, smul_eq_mul] using hDensity.symm
      · simp [hx]
    _ = _ := WP.Geometry.ComplexInversion.integral_inverse (s.indicator fsDensity)

/-- Coordinate inclusion of the reciprocal chart, including its point at
infinity. -/
def onePointReciprocalChart (z : ℂ) : OnePoint ℂ :=
  if z = 0 then OnePoint.infty else OnePoint.some z⁻¹

theorem measurable_onePointReciprocalChart : Measurable onePointReciprocalChart :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (onePoint_some_measurable.comp measurable_inv)

theorem planarFSMeasure_map_onePointReciprocalChart :
    planarFSMeasure.map onePointReciprocalChart = projectiveFSMeasure := by
  have h₀ : ∀ᵐ z ∂planarFSMeasure, z ≠ (0 : ℂ) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using planarFSMeasure_singleton 0
  have hEq : onePointReciprocalChart =ᵐ[planarFSMeasure]
      (fun z : ℂ => OnePoint.some z⁻¹) := by
    filter_upwards [h₀] with z hz
    simp only [onePointReciprocalChart, ite_eq_right hz]
  have hInv : Measurable (fun z : ℂ => z⁻¹) := measurable_inv
  rw [Measure.map_congr hEq]
  change Measure.map ((OnePoint.some : ℂ → OnePoint ℂ) ∘ (fun z : ℂ => z⁻¹))
    planarFSMeasure = projectiveFSMeasure
  rw [← Measure.map_map onePoint_some_measurable hInv,
    planarFSMeasure_map_inv, projectiveFSMeasure]

end WP.Geometry.FubiniStudy
