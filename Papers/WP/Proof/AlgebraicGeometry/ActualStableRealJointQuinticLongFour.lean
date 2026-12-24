import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongTables

/-! The fourth homogeneous coefficient along a line in the two kernel variables. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

set_option maxHeartbeats 7200000 in
-- Compute the degree-4 coefficient along a line of arbitrary slope.
set_option maxRecDepth 8192 in
theorem eq44 (P : PsiTheory) (a : ℝ) :
    (20 * defect P 4 [10] - 12 * defect P 4 [8,3] - 2 * defect P 4 [7,4] -
      6 * defect P 4 [6,5] + 3 * defect P 4 [6,3,3] + 2 * defect P 4 [5,4,3] -
      1 / 3 * defect P 4 [4,3,3,3]) +
    a * (-200 * defect P 4 [10] + 120 * defect P 4 [9,2] + 84 * defect P 4 [8,3] +
      56 * defect P 4 [7,4] - 36 * defect P 4 [7,3,2] + 48 * defect P 4 [6,5] -
      12 * defect P 4 [6,4,2] - 15 * defect P 4 [6,3,3] - 6 * defect P 4 [5,5,2] -
      18 * defect P 4 [5,4,3] + 3 * defect P 4 [5,3,3,2] - 2 * defect P 4 [4,4,4] +
      2 * defect P 4 [4,4,3,2] + 4 / 3 * defect P 4 [4,3,3,3]) +
    a ^ 2 * (-600 * defect P 4 [9,2] - 72 * defect P 4 [8,3] + 120 * defect P 4 [8,2,2] -
      114 * defect P 4 [7,4] + 132 * defect P 4 [7,3,2] - 78 * defect P 4 [6,5] +
      72 * defect P 4 [6,4,2] + 21 * defect P 4 [6,3,3] - 12 * defect P 4 [6,3,2,2] +
      30 * defect P 4 [5,5,2] + 30 * defect P 4 [5,4,3] - 6 * defect P 4 [5,4,2,2] -
      9 * defect P 4 [5,3,3,2] + 4 * defect P 4 [4,4,4] - 6 * defect P 4 [4,4,3,2] -
      2 * defect P 4 [4,3,3,3]) +
    a ^ 3 * (-300 * defect P 4 [8,2,2] - 96 * defect P 4 [7,3,2] + 20 * defect P 4 [7,2,2,2] -
      60 * defect P 4 [6,4,2] - 9 * defect P 4 [6,3,3] + 24 * defect P 4 [6,3,2,2] -
      24 * defect P 4 [5,5,2] - 14 * defect P 4 [5,4,3] + 12 * defect P 4 [5,4,2,2] +
      9 * defect P 4 [5,3,3,2] - 2 * defect P 4 [4,4,4] + 6 * defect P 4 [4,4,3,2] +
      4 / 3 * defect P 4 [4,3,3,3]) +
    a ^ 4 * (-20 * defect P 4 [7,2,2,2] - 12 * defect P 4 [6,3,2,2] - 6 * defect P 4 [5,4,2,2] -
      3 * defect P 4 [5,3,3,2] - 2 * defect P 4 [4,4,3,2] - 1 / 3 * defect P 4 [4,3,3,3]) = 0 := by
  have h := big4 P a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz] at h
  norm_num [pick,init_mul,next_mul,factor_init,factor_next,factor_two,initial,next,
    second_mul,second,factor_three,factor_second,factor_second_two,Nat.factorial] at h
  linear_combination h + (20 + a * -200) * hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
