import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedMetric

/-! The normalized Hermitian gauge form equals the one-coordinate power connection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


def coord : Model 1 →L[ℝ] ℂ := ContinuousLinearMap.proj 0

private theorem gauge_coord (h : ℂ → ℝ) (x : Model 1) (v : Fin 1 → Model 1)
    (he : DifferentiableAt ℝ h (coord x)) (hp : 0 < h (coord x)) :
    complexLineGaugeForm (fun y => (h (coord y) : ℂ)) x v =
      (fderiv ℝ (fun w => Real.log (h w)) (coord x) (coord (v 0)) : ℂ) := by
  have h₁ : HasFDerivAt (fun y => (h (coord y) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ h (coord x)).comp coord)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (he.hasFDerivAt.comp x coord.hasFDerivAt)
  simp only [complexLineGaugeForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    h₁.fderiv, (he.hasFDerivAt.log hp.ne').fderiv]
  change (h (coord x) : ℂ)⁻¹ * (fderiv ℝ h (coord x) (coord (v 0)) : ℂ) =
    ((h (coord x))⁻¹ * fderiv ℝ h (coord x) (coord (v 0)) : ℝ)
  rw [Complex.ofReal_mul,Complex.ofReal_inv]

theorem chartMetric_form (b : Bool) (x : Model 1) :
    Hermitian.form (chartMetric b) x =
      (cotangentPowerConnection (if b then 2 else 3) (coord x)).compContinuousLinearMap coord := by
  let m : ℕ := if b then 2 else 3
  let h := normalizedCotangentPowerFrameMetric m
  have he := ((powerMetric_smooth m).differentiable (by simp)) (coord x)
  have hp := powerMetric_pos m (coord x)
  apply ContinuousAlternatingMap.ext
  intro v
  change Hermitian.form (fun y => h (coord y)) x v =
    cotangentPowerConnection m (coord x) (coord ∘ v)
  rw [Hermitian.form, Hermitian.project_apply, gauge_coord h x v he hp,
    gauge_coord h x _ he hp, cotangentPowerConnection_apply, logarithmicConnection]
  rw [div_eq_mul_inv, mul_comm]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
