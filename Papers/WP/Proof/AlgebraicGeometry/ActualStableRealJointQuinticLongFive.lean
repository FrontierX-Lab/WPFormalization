import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongTables

/-! The fourth homogeneous coefficient along a line in the two kernel variables. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

set_option maxHeartbeats 7200000 in
-- Compute the degree-4 coefficient along a line of arbitrary slope.
set_option maxRecDepth 8192 in
theorem eq54 (P : PsiTheory) (a : ℝ) :
    (-58800 * defect P 5 [13] + 12600 * defect P 5 [11,3] + 2400 * defect P 5 [10,4] +
      2520 * defect P 5 [9,5] - 900 * defect P 5 [9,3,3] + 1728 * defect P 5 [8,6] -
      480 * defect P 5 [8,4,3] + 768 * defect P 5 [7,7] - 336 * defect P 5 [7,5,3] -
      72 * defect P 5 [7,4,4] + 20 * defect P 5 [7,3,3,3] - 144 * defect P 5 [6,6,3] -
      120 * defect P 5 [6,5,4] + 24 * defect P 5 [6,4,3,3] - 18 * defect P 5 [5,5,5] +
      9 * defect P 5 [5,5,3,3] + 12 * defect P 5 [5,4,4,3] + 2 / 3 * defect P 5 [4,4,4,4]) +
    a * (376320 * defect P 5 [13] - 141120 * defect P 5 [12,2] - 65520 * defect P 5 [11,3] -
      28320 * defect P 5 [10,4] + 15120 * defect P 5 [10,3,2] - 15840 * defect P 5 [9,5] +
      3600 * defect P 5 [9,4,2] + 3960 * defect P 5 [9,3,3] - 10656 * defect P 5 [8,6] +
      2160 * defect P 5 [8,5,2] + 2880 * defect P 5 [8,4,3] - 360 * defect P 5 [8,3,3,2] -
      4656 * defect P 5 [7,7] + 1584 * defect P 5 [7,6,2] + 1728 * defect P 5 [7,5,3] +
      576 * defect P 5 [7,4,4] - 240 * defect P 5 [7,4,3,2] - 80 * defect P 5 [7,3,3,3] +
      720 * defect P 5 [6,6,3] + 792 * defect P 5 [6,5,4] - 144 * defect P 5 [6,5,3,2] -
      48 * defect P 5 [6,4,4,2] - 96 * defect P 5 [6,4,3,3] + 108 * defect P 5 [5,5,5] -
      36 * defect P 5 [5,5,4,2] - 36 * defect P 5 [5,5,3,3] - 48 * defect P 5 [5,4,4,3] -
      8 / 3 * defect P 5 [4,4,4,4]) +
    a ^ 2 * (564480 * defect P 5 [12,2] + 52920 * defect P 5 [11,3] - 70560 * defect P 5 [11,2,2] +
      46080 * defect P 5 [10,4] - 50400 * defect P 5 [10,3,2] + 20880 * defect P 5 [9,5] -
      17280 * defect P 5 [9,4,2] - 5220 * defect P 5 [9,3,3] + 2520 * defect P 5 [9,3,2,2] +
      13248 * defect P 5 [8,6] - 8640 * defect P 5 [8,5,2] - 4320 * defect P 5 [8,4,3] +
      720 * defect P 5 [8,4,2,2] + 1080 * defect P 5 [8,3,3,2] + 5688 * defect P 5 [7,7] -
      6048 * defect P 5 [7,6,2] - 2448 * defect P 5 [7,5,3] + 360 * defect P 5 [7,5,2,2] -
      936 * defect P 5 [7,4,4] + 720 * defect P 5 [7,4,3,2] + 120 * defect P 5 [7,3,3,3] -
      1008 * defect P 5 [6,6,3] + 144 * defect P 5 [6,6,2,2] - 1224 * defect P 5 [6,5,4] +
      432 * defect P 5 [6,5,3,2] + 144 * defect P 5 [6,4,4,2] + 144 * defect P 5 [6,4,3,3] -
      162 * defect P 5 [5,5,5] + 108 * defect P 5 [5,5,4,2] + 54 * defect P 5 [5,5,3,3] +
      72 * defect P 5 [5,4,4,3] + 4 * defect P 5 [4,4,4,4]) +
    a ^ 3 * (161280 * defect P 5 [11,2,2] + 35280 * defect P 5 [10,3,2] -
      6720 * defect P 5 [10,2,2,2] + 13680 * defect P 5 [9,4,2] + 2160 * defect P 5 [9,3,3] -
      5040 * defect P 5 [9,3,2,2] + 6480 * defect P 5 [8,5,2] + 1920 * defect P 5 [8,4,3] -
      1440 * defect P 5 [8,4,2,2] - 1080 * defect P 5 [8,3,3,2] + 4464 * defect P 5 [7,6,2] +
      1056 * defect P 5 [7,5,3] - 720 * defect P 5 [7,5,2,2] + 432 * defect P 5 [7,4,4] -
      720 * defect P 5 [7,4,3,2] - 80 * defect P 5 [7,3,3,3] + 432 * defect P 5 [6,6,3] -
      288 * defect P 5 [6,6,2,2] + 552 * defect P 5 [6,5,4] - 432 * defect P 5 [6,5,3,2] -
      144 * defect P 5 [6,4,4,2] - 96 * defect P 5 [6,4,3,3] + 72 * defect P 5 [5,5,5] -
      108 * defect P 5 [5,5,4,2] - 36 * defect P 5 [5,5,3,3] - 48 * defect P 5 [5,4,4,3] -
      8 / 3 * defect P 5 [4,4,4,4]) +
    a ^ 4 * (6720 * defect P 5 [10,2,2,2] + 2520 * defect P 5 [9,3,2,2] +
      720 * defect P 5 [8,4,2,2] + 360 * defect P 5 [8,3,3,2] + 360 * defect P 5 [7,5,2,2] +
      240 * defect P 5 [7,4,3,2] + 20 * defect P 5 [7,3,3,3] + 144 * defect P 5 [6,6,2,2] +
      144 * defect P 5 [6,5,3,2] + 48 * defect P 5 [6,4,4,2] + 24 * defect P 5 [6,4,3,3] +
      36 * defect P 5 [5,5,4,2] + 9 * defect P 5 [5,5,3,3] + 12 * defect P 5 [5,4,4,3] +
      2 / 3 * defect P 5 [4,4,4,4]) = 0 := by
  have h := big5 P a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz] at h
  norm_num [pick,init_mul,next_mul,factor_init,factor_next,factor_two,initial,next,
    second_mul,second,factor_three,factor_second,factor_second_two,Nat.factorial] at h
  linear_combination h + (-58800 + a * 376320) * hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
