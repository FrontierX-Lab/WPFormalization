import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderContraction

/-! The off-axis flux has no diagonal volume term. -/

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

theorem crossCoeff_bound (Q T : Alt d 2) (β : Alt d 1) (ξ : E →L[ℝ] ℝ) (Y : E)
    (j : ℕ) {W w C M D B : ℝ} (hw : ‖w‖ ≤ W) (he : ‖β ![Y]‖ ≤ C * M)
    (hd : ‖bendCoeff Q T β (ξ + capSlot Q Y) j‖ ≤ M * D)
    (hb : ‖bendCoeff Q T β (capSlot T Y) (j - 1)‖ ≤ M * B) :
    ‖w * bendCoeff Q T β ξ j‖ ≤ M *
      (C * ‖w * orderVolume Q T j‖ + W * (((j : ℝ) + 1) * D + (j : ℝ) * B)) := by
  have hp : 0 ≤ (j : ℝ) + 1 := by positivity
  refine (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ (j : ℝ) + 1 by simp)).trans ?_
  rw [← Real.norm_of_nonneg hp,← norm_mul,Real.norm_of_nonneg hp,mul_left_comm _ w,
    order_contraction Q T β ξ Y,
    add_assoc,mul_add,mul_left_comm w,mul_add M,mul_left_comm M W,mul_add M,
    mul_left_comm M ((j : ℝ) + 1),mul_left_comm M (j : ℝ)]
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
