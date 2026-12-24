import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFullTables

/-! Higher homogeneous coefficients along a line in the two kernel variables. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

set_option maxHeartbeats 9800000 in
-- Compute the degree-6 coefficient along a line of arbitrary slope.
set_option maxRecDepth 16384 in
theorem eq46 (P : PsiTheory) (a : ℝ) :
    (0) +
    a * (0) +
    a ^ 2 * (0) +
    a ^ 3 * (-1 / 2 * defect P 4 [8,2,2] + 1 / 6 * defect P 4 [7,2,2,2] - 1 * defect P 4 [6,4,2] +
      1 / 2 * defect P 4 [6,3,2,2] + 1 / 2 * defect P 4 [5,4,2,2] -
      1 / 6 * defect P 4 [5,3,2,2,2] - 1 / 6 * defect P 4 [4,4,4] +
      1 / 2 * defect P 4 [4,4,3,2] - 1 / 4 * defect P 4 [4,3,3,2,2] +
      1 / 36 * defect P 4 [3,3,3,2,2,2]) +
    a ^ 4 * (-3 / 2 * defect P 4 [7,2,2,2] - 1 / 2 * defect P 4 [6,3,2,2] +
      1 / 4 * defect P 4 [6,2,2,2,2] - 2 * defect P 4 [5,4,2,2] +
      5 / 6 * defect P 4 [5,3,2,2,2] - 1 / 2 * defect P 4 [4,4,3,2] +
      1 / 3 * defect P 4 [4,4,2,2,2] + 1 / 2 * defect P 4 [4,3,3,2,2] -
      1 / 12 * defect P 4 [4,3,2,2,2,2] - 1 / 12 * defect P 4 [3,3,3,2,2,2]) +
    a ^ 5 * (-3 / 4 * defect P 4 [6,2,2,2,2] - 2 / 3 * defect P 4 [5,3,2,2,2] +
      1 / 20 * defect P 4 [5,2,2,2,2,2] - 1 / 3 * defect P 4 [4,4,2,2,2] -
      1 / 4 * defect P 4 [4,3,3,2,2] + 1 / 6 * defect P 4 [4,3,2,2,2,2] +
      1 / 12 * defect P 4 [3,3,3,2,2,2]) +
    a ^ 6 * (-1 / 20 * defect P 4 [5,2,2,2,2,2] - 1 / 12 * defect P 4 [4,3,2,2,2,2] -
      1 / 36 * defect P 4 [3,3,3,2,2,2]) = 0 := by
  have h := all4 P 6 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num [init_mul,next_mul,second_mul,leaf_init,leaf_next,leaf_second,initial,next,second,
    third_mul,leaf_third,third,fourth_mul,leaf_fourth,fourth,Nat.factorial] at h
  linear_combination h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
