import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualPlaneSnakeScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialLaw

/-! Exact scale invariance and fixed-radius continuity for the original
proper Brownian plane with the actual independent BES(3) lifetime. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian.TangentCoding

/-- The original proper plane law is invariant under its joint lifetime
and label dilation, with the genuine BES(3) lifetime marginal. -/
theorem actual_originalPlaneSnakeProperLaw_dilation (hEscape : ClassicalRadialWienerEscapes)
    (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hPlane : μP.toMeasure.map (fun w => w.val.val) =
      (planeSnakeLifetimeLabelLaw (originalPlaneTransientLifetimeLaw hEscape)).toMeasure.map
        (fun w => (w.1.val.val, w.2))) (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    μP.toMeasure.map (dilatedProperPlane Λ hΛ) = μP.toMeasure :=
  actual_planeSnakeProperLaw_dilation Λ hΛ (originalPlaneTransientLifetimeLaw hEscape) μP
    (originalPlaneTransientLifetimeLaw_dilation hEscape Λ hΛ) hPlane

/-- Every prescribed positive radius has zero boundary area almost surely
under the same original proper plane law. -/
theorem actual_originalPlaneSnakeProperLaw_ae_zero_sphere_area (hEscape : ClassicalRadialWienerEscapes)
    (μP : ProbabilityMeasure NonnegativeProperPlanePaths)
    (hPlane : μP.toMeasure.map (fun w => w.val.val) =
      (planeSnakeLifetimeLabelLaw (originalPlaneTransientLifetimeLaw hEscape)).toMeasure.map
        (fun w => (w.1.val.val, w.2))) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂μP.toMeasure, planeSphereArea w r = 0 :=
  planeSphereArea_zero_ae_of_coded_scaling μP.toMeasure
    (actual_originalPlaneSnakeProperLaw_dilation hEscape μP hPlane) hr

end WP.V5.Brownian.BC.WPQStarClassCoupling
