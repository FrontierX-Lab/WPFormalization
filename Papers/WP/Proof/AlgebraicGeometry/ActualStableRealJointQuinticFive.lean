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
theorem eq52 (P : PsiTheory) (a : ℝ) :
    (-16329600 * defect P 5 [13] + 362880 * defect P 5 [11,3] + 80640 * defect P 5 [10,4] +
      30240 * defect P 5 [9,5] + 17280 * defect P 5 [8,6] + 7200 * defect P 5 [7,7]) +
    a * (36288000 * defect P 5 [13] - 3628800 * defect P 5 [12,2] - 725760 * defect P 5 [11,3] -
      161280 * defect P 5 [10,4] - 60480 * defect P 5 [9,5] - 34560 * defect P 5 [8,6] -
      14400 * defect P 5 [7,7]) +
    a ^ 2 * (3628800 * defect P 5 [12,2] + 362880 * defect P 5 [11,3] + 80640 * defect P 5 [10,4] +
      30240 * defect P 5 [9,5] + 17280 * defect P 5 [8,6] + 7200 * defect P 5 [7,7]) = 0 := by
  have h := table5 P 2 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz] at h
  norm_num [pick,init_mul,next_mul,factor_init,factor_next,factor_two,initial,next,
    Nat.factorial] at h
  linear_combination h + (-16329600 + a * 36288000) * hz

set_option maxHeartbeats 2400000 in
-- Compute the degree-3 coefficient along a line of arbitrary slope.
set_option maxRecDepth 8192 in
theorem eq53 (P : PsiTheory) (a : ℝ) :
    (1693440 * defect P 5 [13] - 141120 * defect P 5 [11,3] - 30240 * defect P 5 [10,4] -
      15840 * defect P 5 [9,5] + 2520 * defect P 5 [9,3,3] - 10080 * defect P 5 [8,6] +
      1440 * defect P 5 [8,4,3] - 4320 * defect P 5 [7,7] + 720 * defect P 5 [7,5,3] +
      240 * defect P 5 [7,4,4] + 288 * defect P 5 [6,6,3] + 288 * defect P 5 [6,5,4] +
      36 * defect P 5 [5,5,5]) +
    a * (-6531840 * defect P 5 [13] + 1451520 * defect P 5 [12,2] + 463680 * defect P 5 [11,3] +
      141120 * defect P 5 [10,4] - 40320 * defect P 5 [10,3,2] + 61920 * defect P 5 [9,5] -
      10080 * defect P 5 [9,4,2] - 7560 * defect P 5 [9,3,3] + 37440 * defect P 5 [8,6] -
      4320 * defect P 5 [8,5,2] - 4320 * defect P 5 [8,4,3] + 15840 * defect P 5 [7,7] -
      2880 * defect P 5 [7,6,2] - 2160 * defect P 5 [7,5,3] - 720 * defect P 5 [7,4,4] -
      864 * defect P 5 [6,6,3] - 864 * defect P 5 [6,5,4] - 108 * defect P 5 [5,5,5]) +
    a ^ 2 * (-3265920 * defect P 5 [12,2] - 322560 * defect P 5 [11,3] +
      181440 * defect P 5 [11,2,2] - 110880 * defect P 5 [10,4] + 80640 * defect P 5 [10,3,2] -
      46080 * defect P 5 [9,5] + 20160 * defect P 5 [9,4,2] + 7560 * defect P 5 [9,3,3] -
      27360 * defect P 5 [8,6] + 8640 * defect P 5 [8,5,2] + 4320 * defect P 5 [8,4,3] -
      11520 * defect P 5 [7,7] + 5760 * defect P 5 [7,6,2] + 2160 * defect P 5 [7,5,3] +
      720 * defect P 5 [7,4,4] + 864 * defect P 5 [6,6,3] + 864 * defect P 5 [6,5,4] +
      108 * defect P 5 [5,5,5]) +
    a ^ 3 * (-181440 * defect P 5 [11,2,2] - 40320 * defect P 5 [10,3,2] -
      10080 * defect P 5 [9,4,2] - 2520 * defect P 5 [9,3,3] - 4320 * defect P 5 [8,5,2] -
      1440 * defect P 5 [8,4,3] - 2880 * defect P 5 [7,6,2] - 720 * defect P 5 [7,5,3] -
      240 * defect P 5 [7,4,4] - 288 * defect P 5 [6,6,3] - 288 * defect P 5 [6,5,4] -
      36 * defect P 5 [5,5,5]) = 0 := by
  have h := table5 P 3 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz] at h
  norm_num [pick,init_mul,next_mul,factor_init,factor_next,factor_two,initial,next,
    Nat.factorial] at h
  linear_combination h + (1693440 + a * -6531840) * hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
