import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCylinder

/-! A scalar entropy estimate using the stronger of two independent area bounds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Real Filter MeasureTheory Set Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cylinder


theorem exponential_majorant {B t h : ℝ} (hB : 0 ≤ B) (hh : -B ≤ h) (ht : 1 ≤ t) :
    |h| * t ^ (3 / 2 : ℝ) ≤ exp h + (B + 3) * t ^ 2 := by
  have ht' := zero_lt_one.trans_le ht
  let u := log t / 2
  have hu : 0 ≤ u := div_nonneg (log_nonneg ht) (by norm_num)
  have ha : |h| ≤ exp (h - 3 * u) + (B + 3) * exp u := by
    have he : 1 ≤ exp u := one_le_exp hu
    have hg : B + 3 ≤ (B + 3) * exp u := le_mul_of_one_le_right (by linarith) he
    apply abs_le.mpr
    constructor
    · linarith [exp_pos (h - 3 * u)]
    nlinarith [add_one_le_exp (h - 3 * u),add_one_le_exp u,exp_pos u]
  have h₁ : t ^ (3 / 2 : ℝ) = exp (3 * u) := by
    rw [rpow_def_of_pos ht']
    unfold u
    congr 1
    ring
  have h₂ : t ^ 2 = exp (u + 3 * u) := by
    rw [show u + 3 * u = 2 * log t by unfold u; ring,two_mul,exp_add,exp_log ht',sq]
  rw [h₁,h₂,exp_add]
  refine (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans_eq ?_
  rw [add_mul,← exp_add,sub_add_cancel,mul_assoc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cylinder
