import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOneDensity

/-! Dependence of the correction on the width contributes a bounded coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

def widthSlope (s : ℝ) := ramp s - s * deriv ramp s

theorem slope_continuous : Continuous widthSlope :=
  ramp_smooth.continuous.sub (continuous_id.mul (ramp_smooth.continuous_deriv (by simp)))

theorem slope_left {s : ℝ} (h : s ≤ 0) : widthSlope s = 0 := by
  rw [widthSlope, (ramp_left h).1, (ramp_left h).2, mul_zero, sub_zero]

theorem slope_right {s : ℝ} (h : 1 < s) : widthSlope s = 0 := by
  rw [widthSlope, (ramp_right h).1, (ramp_right h).2, mul_one, sub_self]

theorem slope_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖widthSlope s‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    slope_continuous.continuousOn
  refine ⟨|B|, abs_nonneg _, fun s => ?_⟩
  rcases le_or_gt s 0 with h | h
  · rw [slope_left h, norm_zero]
    exact abs_nonneg _
  rcases le_or_gt s 1 with l | l
  · exact (hB _ ⟨h.le, l⟩).trans (le_abs_self _)
  rw [slope_right l, norm_zero]
  exact abs_nonneg _

theorem taper_rule {μ δ : V → ℝ} {x : V} (a : ℝ)
    (h : DifferentiableAt ℝ μ x) (hd : DifferentiableAt ℝ δ x) (hp : 0 < δ x) :
    HasFDerivAt (fun y => correction a (δ y) (μ y))
      ((factor a (δ x) (μ x) - 1) • fderiv ℝ μ x +
        widthSlope ((a - μ x) / δ x) • fderiv ℝ δ x) x := by
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt x hd.hasFDerivAt
  have hu := (h.hasFDerivAt.const_sub a).mul hi
  have hr := (ramp_smooth.differentiable (by simp) ((a - μ x) * (δ x)⁻¹)).hasDerivAt
  have he := hd.hasFDerivAt.mul (hr.comp_hasFDerivAt x hu)
  simp only [correction, div_eq_mul_inv]
  refine he.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [factor, widthSlope, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    _root_.neg_apply, Function.comp_apply, Pi.mul_apply]
  simp only [div_eq_mul_inv]
  field_simp
  ring

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
