import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderScale

/-! The coefficient difference can be estimated without choosing a global comparison field. -/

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

def orderGap (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (j : ℕ) :=
  ((j : ℝ) + 1) * bendCoeff Q T β ξ j - orderVolume Q T j

theorem orderGap_eq (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E) (j : ℕ) :
    orderGap Q T β ξ j = orderRemainder Q T β ξ Y j := by
  rw [orderGap,orderRemainder,order_contraction Q T β ξ Y]
  ring

theorem orderGap_bound (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E)
    (j : ℕ) {W w C M D B : ℝ} (hw : ‖w‖ ≤ W) (he : ‖β ![Y] - 1‖ ≤ C * M)
    (hd : ‖bendCoeff Q T β (ξ + capSlot Q Y) j‖ ≤ M * D)
    (hb : ‖bendCoeff Q T β (capSlot T Y) (j - 1)‖ ≤ M * B) :
    ‖w * orderGap Q T β ξ j‖ ≤ M *
      (C * ‖w * orderVolume Q T j‖ + W * (((j : ℝ) + 1) * D + (j : ℝ) * B)) := by
  rw [orderGap_eq Q T β ξ Y,orderRemainder,add_assoc,mul_add,mul_left_comm w,
    mul_add M,mul_left_comm M W,mul_add M,mul_left_comm M ((j : ℝ) + 1),
    mul_left_comm M (j : ℝ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,mul_left_comm M C,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  rw [norm_mul]
  refine mul_le_mul hw ?_ (norm_nonneg _) ((norm_nonneg _).trans hw)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ))]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
