import Papers.WP.Proof.Analysis.Cohomology.ExactTopForms
import Papers.WP.Proof.Analysis.Cohomology.RealCurvature

/-! The genuine complex-valued H2 quotient is identified by actual integration.
The inverse uses the same already proved normalized intrinsic curvature. -/
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open ProjectiveDeRham ProjectiveWedge ProjectiveStokes ProjectiveRealCohomology MeasureTheory

 theorem integral_constant_product (c : ℂ) (w : atlasForms 2) :
    projectiveIntegral (scalarProduct (constantFunction c) w) = c * projectiveIntegral w := by
  rw [projectiveIntegral_eq_finite_chart, projectiveIntegral_eq_finite_chart]
  change (∫ z : ℂ, c * formDensity w false z) = c * (∫ z : ℂ, formDensity w false z)
  exact integral_const_mul c _

 theorem projectivePairing_surjective : Function.Surjective projectivePairing := by
  intro c
  refine ⟨twoClass (scalarProduct (constantFunction c) normalizedCurvatureForm), ?_⟩
  change projectiveIntegral (scalarProduct (constantFunction c) normalizedCurvatureForm) = c
  rw [integral_constant_product, normalizedCurvatureForm_actual_integral, mul_one]

/-- Actual integration is a bijection on the previously constructed actual
H2, not just a nonzero functional or a newly selected model of its quotient. -/
 def projectiveH2IntegralEquiv : ProjectiveH2 ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective projectivePairing ⟨projectivePairing_injective, projectivePairing_surjective⟩

@[simp] theorem projectiveH2IntegralEquiv_apply (x : ProjectiveH2) :
    projectiveH2IntegralEquiv x = projectivePairing x := rfl

 theorem twoClass_eq_integral_curvature (w : atlasForms 2) :
    twoClass w = twoClass (scalarProduct (constantFunction (projectiveIntegral w)) normalizedCurvatureForm) := by
  apply projectivePairing_injective
  change projectiveIntegral w = projectiveIntegral (scalarProduct (constantFunction (projectiveIntegral w)) normalizedCurvatureForm)
  rw [integral_constant_product, normalizedCurvatureForm_actual_integral, mul_one]

end WP.Geometry.ProjectiveH2Construction
