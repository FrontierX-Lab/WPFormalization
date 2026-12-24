import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedGauge

/-! The Chern connection on the first affine patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces
open OneMarked WeierstrassProjective WP.Geometry.FubiniStudy
open scoped ComplexConjugate

private theorem logarithmicFrameWeightDerivative (z v : ℂ) :
    fderiv ℝ (fun w => Real.log (frameWeight w)) z v =
      (-2 / denominator z) * (conj z * v).re := by
  rw [((frameWeight_hasFDerivAt z).log (frameWeight_pos z).ne').fderiv]
  simp only [smul_apply, smul_eq_mul, frameWeight, inv_inv,
    innerSL_apply_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply', RCLike.re_eq_complex_re]
  field_simp [(denominator_pos z).ne']
  ring

private theorem logarithmicConnection_frameWeight (z v : ℂ) :
    logarithmicConnection frameWeight z v = connectionCoeff z * v := by
  have hRe : (conj z * (Complex.I * v)).re = -(conj z * v).im := by
    rw [← mul_assoc, mul_comm (conj z) Complex.I, mul_assoc]
    simp [Complex.mul_re]
  have hParts : ((conj z * v).re : ℂ) + Complex.I * ((conj z * v).im : ℂ) = conj z * v := by
    rw [mul_comm Complex.I]
    exact Complex.re_add_im _
  simp only [logarithmicConnection, logarithmicFrameWeightDerivative, hRe,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
  calc
    _ = -(((conj z * v).re : ℂ) + Complex.I * ((conj z * v).im : ℂ)) /
        (denominator z : ℂ) := by ring
    _ = _ := by rw [hParts, connectionCoeff, denominator_complex]; ring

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


theorem first_form (x : Model 1) :
    Hermitian.form (fun y : Model 1 => frameWeight (y 0)) x =
      (connectionForm (coord x)).compContinuousLinearMap coord := by
  have he := (frameWeight_contDiff.differentiable (by simp)) (coord x)
  have hp := frameWeight_pos (coord x)
  apply ContinuousAlternatingMap.ext
  intro v
  change Hermitian.form (fun y => frameWeight (coord y)) x v =
    connectionForm (coord x) (coord ∘ v)
  rw [Hermitian.form, Hermitian.project_apply, gauge_coord frameWeight x v he hp,
    gauge_coord frameWeight x _ he hp, connectionForm_apply, ← logarithmicConnection_frameWeight,
    logarithmicConnection]
  rw [div_eq_mul_inv,mul_comm]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
