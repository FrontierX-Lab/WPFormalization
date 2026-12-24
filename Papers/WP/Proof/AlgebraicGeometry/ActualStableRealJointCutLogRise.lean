import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogSlope

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



theorem rise_slope {s y : ℝ} (hs : 0 < s) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B) :
    |deriv (rise s) y| * s ≤ B := by
  have hd := (((Real.smoothTransition.contDiff (n := 1)).differentiable
    one_ne_zero) (y / s - 1)).hasDerivAt
  have hh := hd.comp y (((hasDerivAt_id' y).div_const s).sub_const 1)
  have he : deriv (rise s) y = deriv Real.smoothTransition (y / s - 1) * (1 / s) := hh.deriv
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 1 / s),mul_assoc,
    div_mul_cancel₀ _ hs.ne',mul_one,deriv,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ 1).trans ?_
  simpa only [norm_one,mul_one] using
    (show ‖fderiv ℝ Real.smoothTransition (y / s - 1)‖ * ‖(1 : ℝ)‖ ≤ B by
      rw [norm_one,mul_one]
      exact hB _)

theorem rise_lift {ρ : E → ℝ} {x : E} (h : DifferentiableAt ℝ ρ x) (s : ℝ) :
    fderiv ℝ (rise s ∘ ρ) x = deriv (rise s) (ρ x) • fderiv ℝ ρ x := by
  have hh := ((rise_smooth s).differentiable one_ne_zero (ρ x)).hasDerivAt.hasFDerivAt.comp
    x h.hasFDerivAt
  rw [hh.fderiv]
  ext v
  simp [mul_comm]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
