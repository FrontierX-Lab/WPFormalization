import Papers.WP.Proof.Geometry.TwoIdealTriangleArea
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Proof transported from the already verified finite-triangle Mobius-angle module;
the old module's unqualified foundation imports cannot be mixed with current canonical ones. -/
theorem twoIdeal_angle_complex_mul (c v w : ℂ) (hc : c ≠ 0) :
    angle (c * v) (c * w) = angle v w := by
  have hi : inner ℝ (c * v) (c * w) = ‖c‖ ^ 2 * inner ℝ v w := by
    simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [angle, angle, hi, norm_mul, norm_mul]
  congr 1
  rw [show ‖c‖ * ‖v‖ * (‖c‖ * ‖w‖) = ‖c‖ ^ 2 * (‖v‖ * ‖w‖) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))

theorem twoIdeal_angle_mobius_fderiv (g : GL (Fin 2) ℝ) (z : ℍ) (v w : ℂ) :
    angle (UpperHalfPlane.smulFDeriv g (z : ℂ) v)
      (UpperHalfPlane.smulFDeriv g (z : ℂ) w) = angle v w := by
  have hc : (g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr g.det.ne_zero)
      (pow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z))
  by_cases hg : 0 < g.val.det
  · simpa [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, hg, mul_comm] using
      twoIdeal_angle_complex_mul ((g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2) v w hc
  · have h := (Complex.conjLIE.toLinearIsometry.angle_map
        (((g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2) * v)
        (((g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2) * w)).trans
      (twoIdeal_angle_complex_mul ((g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2) v w hc)
    simpa [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, hg, mul_comm] using h

/-- The genuine SL action on the original complex curve, locally in ℍ at each stated point. -/
def slTwoIdealCurve (S : SL(2, ℝ)) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Matrix.SpecialLinearGroup.mapGL ℝ S • UpperHalfPlane.ofComplex (f t) : ℍ) : ℂ)

theorem hasDerivAt_slTwoIdealCurve (S : SL(2, ℝ)) (p : ℍ) (f : ℝ → ℂ)
    (t : ℝ) (v : ℂ) (hf : HasDerivAt f v t) (hfp : f t = (p : ℂ)) :
    HasDerivAt (slTwoIdealCurve S f)
      (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ S) (p : ℂ) v) t := by
  have h := (UpperHalfPlane.hasStrictFDerivAt_smul
    (Matrix.SpecialLinearGroup.mapGL ℝ S) p).hasFDerivAt
  rw [← hfp] at h
  simpa only [Function.comp_def, hfp, slTwoIdealCurve] using! h.comp_hasDerivAt t hf

/-- Both transported curves pass through the same actual finite vertex S•p. -/
theorem slTwoIdealCurve_at_vertex (S : SL(2, ℝ)) (p : ℍ) (f : ℝ → ℂ)
    (t : ℝ) (hfp : f t = (p : ℂ)) : slTwoIdealCurve S f t = ((S • p : ℍ) : ℂ) := by
  simp only [slTwoIdealCurve, hfp, UpperHalfPlane.ofComplex_apply]
  rfl

def slTwoIdealInteriorAngle (S : SL(2, ℝ)) (p : ℍ) : ℝ :=
  angle ((1 / (S • p).im) • deriv (slTwoIdealCurve S (zeroInfinityVerticalCurve p)) 0)
    ((1 / (S • p).im) • deriv (slTwoIdealCurve S
      (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p))) (zeroInfinityAngle p))

/-- Actual derivatives, not a conformal-angle interface: Mathlib's real Mobius
derivative is the chain rule for the two transported original boundary curves. -/
theorem slTwoIdealInteriorAngle_eq (S : SL(2, ℝ)) (p : ℍ) (hp : 0 < p.re) :
    slTwoIdealInteriorAngle S p = zeroInfinityInteriorAngle p := by
  have hv := hasDerivAt_slTwoIdealCurve S p (zeroInfinityVerticalCurve p) 0
    (p.im • Complex.I)
    (by simpa only [Real.exp_zero, mul_one] using hasDerivAt_zeroInfinityVerticalCurve p 0)
    (zeroInfinityVerticalCurve_zero p)
  have hc := hasDerivAt_slTwoIdealCurve S p
    (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p)) (zeroInfinityAngle p)
    (zeroInfinityRadius p • circleTangent (zeroInfinityAngle p))
    (hasDerivAt_circleCurve _ _ _) (circleCurve_zeroInfinity_finite_vertex p hp)
  rw [slTwoIdealInteriorAngle, poincare_tangent_angle, hv.deriv, hc.deriv,
    twoIdeal_angle_mobius_fderiv _ p, angle_smul_left_of_pos _ _ p.im_pos,
    angle_smul_right_of_pos _ _ (zeroInfinityRadius_pos p hp)]
  rw [zeroInfinityInteriorAngle_eq p hp]
  exact angle_vertical_circleTangent _ (zeroInfinityAngle_mem p hp).1.le
    (zeroInfinityAngle_mem p hp).2.le

theorem slTwoIdeal_geodesic_transport (S : SL(2, ℝ)) (γ : ℝ → ℍ) (hγ : Isometry γ) :
    Isometry (fun t => S • γ t) := (isometry_smul ℍ S).comp hγ

end WP.Geometry.HyperbolicGaussBonnet
