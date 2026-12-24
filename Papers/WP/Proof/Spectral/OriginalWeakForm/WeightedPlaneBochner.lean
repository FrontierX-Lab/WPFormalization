import Papers.WP.Proof.Spectral.OriginalWeakForm.PhysicalPlaneMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Original real plane integration of a locally supported measurable
pairing is hyperbolic integration with the actual y² weight. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Stage1.FermiCollar.ClassicalTargets

private def heightSquaredNNReal (z : ℍ) : ℝ≥0 := Real.toNNReal (z.im ^ 2)

private theorem measurable_heightSquaredNNReal : Measurable heightSquaredNNReal :=
  (UpperHalfPlane.continuous_im.pow 2).measurable.real_toNNReal

private theorem coe_heightSquaredNNReal : (fun z => (heightSquaredNNReal z : ℝ≥0∞)) = heightSquared := by
  rfl

/-- Integrability of a plane pairing implies integrability on the actual
hyperbolic plane with its y²-cancelling factor. -/
theorem integrable_weighted_planeCoordinates {f : Plane → ℂ} (hf : Integrable f) :
    Integrable (fun z : ℍ => z.im ^ 2 • f (planeCoordinates z)) := by
  have hI := measurePreserving_planeCoordinates.integrable_comp_of_integrable hf.restrict
  rw [← coe_heightSquaredNNReal, integrable_withDensity_iff_integrable_smul measurable_heightSquaredNNReal] at hI
  simpa only [NNReal.smul_def, heightSquaredNNReal, Real.coe_toNNReal _ (sq_nonneg _),
    Function.comp_apply] using hI

/-- Cancel the physical y² factor for a compactly localized plane pairing. -/
theorem integral_weighted_planeCoordinates {f : Plane → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict upperPlane))
    (hS : ∀ x ∉ upperPlane, f x = 0) :
    (∫ z : ℍ, z.im ^ 2 • f (planeCoordinates z)) = ∫ p, f p := by
  calc
    _ = ∫ z : ℍ, f (planeCoordinates z) ∂((volume : Measure ℍ).withDensity heightSquared) := by
      rw [← coe_heightSquaredNNReal, integral_withDensity_eq_integral_smul measurable_heightSquaredNNReal]
      simp only [NNReal.smul_def, heightSquaredNNReal, Real.coe_toNNReal _ (sq_nonneg _)]
    _ = ∫ p in upperPlane, f p := by
      rw [← measurePreserving_planeCoordinates.map_eq] at hf ⊢
      exact (integral_map measurePreserving_planeCoordinates.measurable.aemeasurable hf).symm
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hS

end WP.V5.Spectral.OriginalWeakForm
