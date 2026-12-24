import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentVariation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentFirst

/-! Combine the zeroth and first flux coefficients with the signed volume derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d


theorem cap_stationary_error (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (τ : E) (hQ : ∀ v, Q ![τ, v] = -ξ v) :
    bendCoeff Q T β ξ 0 - liouville Q = (β ![τ] - 1) * liouville Q := by
  rw [bendCoeff_zero, cap_stationary Q β ξ τ hQ, sub_mul, one_mul]

theorem cap_variation_error (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (τ : E) (hQ : ∀ v, Q ![τ, v] = -ξ v) (w : ℝ) :
    -(w * deriv (fun z : ℝ => liouville (Q + z • T)) 0) + 2 * w * bendCoeff Q T β ξ 1 =
      w * ((β ![τ] - 1) * deriv (fun z : ℝ => liouville (Q + z • T)) 0 +
        flux Q 0 β (capSlot T τ)) := by
  rw [mul_comm (2 : ℝ) w, mul_assoc w, cap_bend_variation Q T β ξ τ hQ]
  ring

theorem cap_weighted_error (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ)
    (τ : E) (hQ : ∀ v, Q ![τ, v] = -ξ v) (w u v : ℝ) :
    -(v * (w * liouville Q)) + w * (v * bendCoeff Q T β ξ 0) -
      u * (w * -deriv (fun z : ℝ => liouville (Q + z • T)) 0) -
      2 * (w * (u * bendCoeff Q T β ξ 1)) =
    w * ((β ![τ] - 1) * (v * liouville Q -
      u * deriv (fun z : ℝ => liouville (Q + z • T)) 0) -
      u * flux Q 0 β (capSlot T τ)) := by
  rw [bendCoeff_zero, cap_stationary Q β ξ τ hQ]
  linear_combination -w * u * cap_bend_variation Q T β ξ τ hQ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
