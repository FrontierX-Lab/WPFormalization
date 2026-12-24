import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticJet
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticTables

/-! The homogeneous coefficients of the measured kernel over a line. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

set_option maxHeartbeats 2400000 in
-- Compute the degree-2 coefficient along a line of arbitrary slope.
set_option maxRecDepth 8192 in
theorem eq42 (P : PsiTheory) (a : ℝ) :
    (15120 * defect P 4 [10] - 720 * defect P 4 [8,3] - 240 * defect P 4 [7,4] -
      144 * defect P 4 [6,5]) +
    a * (-35280 * defect P 4 [10] + 5040 * defect P 4 [9,2] + 1440 * defect P 4 [8,3] +
      480 * defect P 4 [7,4] + 288 * defect P 4 [6,5]) +
    a ^ 2 * (-5040 * defect P 4 [9,2] - 720 * defect P 4 [8,3] - 240 * defect P 4 [7,4] -
      144 * defect P 4 [6,5]) = 0 := by
  have h := table4 P 2 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz] at h
  norm_num [pick,init_mul,next_mul,factor_init,factor_next,factor_two,initial,next,
    Nat.factorial] at h
  linear_combination h + (15120 + a * -35280) * hz

set_option maxHeartbeats 2400000 in
-- Compute the degree-3 coefficient along a line of arbitrary slope.
set_option maxRecDepth 8192 in
theorem eq43 (P : PsiTheory) (a : ℝ) :
    (-1200 * defect P 4 [10] + 240 * defect P 4 [8,3] + 72 * defect P 4 [7,4] +
      60 * defect P 4 [6,5] - 12 * defect P 4 [6,3,3] - 12 * defect P 4 [5,4,3] -
      4 / 3 * defect P 4 [4,4,4]) +
    a * (5400 * defect P 4 [10] - 1800 * defect P 4 [9,2] - 840 * defect P 4 [8,3] -
      384 * defect P 4 [7,4] + 120 * defect P 4 [7,3,2] - 264 * defect P 4 [6,5] +
      48 * defect P 4 [6,4,2] + 36 * defect P 4 [6,3,3] + 18 * defect P 4 [5,5,2] +
      36 * defect P 4 [5,4,3] + 4 * defect P 4 [4,4,4]) +
    a ^ 2 * (4320 * defect P 4 [9,2] + 600 * defect P 4 [8,3] - 360 * defect P 4 [8,2,2] +
      312 * defect P 4 [7,4] - 240 * defect P 4 [7,3,2] + 204 * defect P 4 [6,5] -
      96 * defect P 4 [6,4,2] - 36 * defect P 4 [6,3,3] - 36 * defect P 4 [5,5,2] -
      36 * defect P 4 [5,4,3] - 4 * defect P 4 [4,4,4]) +
    a ^ 3 * (360 * defect P 4 [8,2,2] + 120 * defect P 4 [7,3,2] + 48 * defect P 4 [6,4,2] +
      12 * defect P 4 [6,3,3] + 18 * defect P 4 [5,5,2] + 12 * defect P 4 [5,4,3] +
      4 / 3 * defect P 4 [4,4,4]) = 0 := by
  have h := table4 P 3 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz] at h
  norm_num [pick,init_mul,next_mul,factor_init,factor_next,factor_two,initial,next,
    Nat.factorial] at h
  linear_combination h + (-1200 + a * 5400) * hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
