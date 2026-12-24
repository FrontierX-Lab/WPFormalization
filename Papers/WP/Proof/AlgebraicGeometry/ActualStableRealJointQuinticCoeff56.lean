import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFullTables

/-! Higher homogeneous coefficients along a line in the two kernel variables. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

set_option maxHeartbeats 9800000 in
-- Compute the degree-6 coefficient along a line of arbitrary slope.
set_option maxRecDepth 16384 in
theorem eq56 (P : PsiTheory) (a : ℝ) :
    (-1 * defect P 5 [13] + 1 * defect P 5 [11,3] + 1 * defect P 5 [9,5] -
      1 / 2 * defect P 5 [9,3,3] + 1 / 2 * defect P 5 [7,7] - 1 * defect P 5 [7,5,3] +
      1 / 6 * defect P 5 [7,3,3,3] - 1 / 6 * defect P 5 [5,5,5] + 1 / 4 * defect P 5 [5,5,3,3] -
      1 / 24 * defect P 5 [5,3,3,3,3] + 1 / 720 * defect P 5 [3,3,3,3,3,3]) +
    a * (36 * defect P 5 [13] - 30 * defect P 5 [12,2] - 26 * defect P 5 [11,3] -
      22 * defect P 5 [10,4] + 20 * defect P 5 [10,3,2] - 20 * defect P 5 [9,5] +
      2 * defect P 5 [9,4,2] + 9 * defect P 5 [9,3,3] - 18 * defect P 5 [8,6] +
      12 * defect P 5 [8,5,2] + 14 * defect P 5 [8,4,3] - 6 * defect P 5 [8,3,3,2] -
      9 * defect P 5 [7,7] + 6 * defect P 5 [7,6,2] + 14 * defect P 5 [7,5,3] +
      2 * defect P 5 [7,4,4] - 2 * defect P 5 [7,4,3,2] - 2 * defect P 5 [7,3,3,3] +
      6 * defect P 5 [6,6,3] + 8 * defect P 5 [6,5,4] - 6 * defect P 5 [6,5,3,2] -
      4 * defect P 5 [6,4,3,3] + 1 * defect P 5 [6,3,3,3,2] + 2 * defect P 5 [5,5,5] -
      1 * defect P 5 [5,5,4,2] - 5 / 2 * defect P 5 [5,5,3,3] - 2 * defect P 5 [5,4,4,3] +
      1 * defect P 5 [5,4,3,3,2] + 1 / 3 * defect P 5 [5,3,3,3,3] +
      1 / 3 * defect P 5 [4,4,3,3,3] - 1 / 12 * defect P 5 [4,3,3,3,3,2] -
      1 / 120 * defect P 5 [3,3,3,3,3,3]) +
    a ^ 2 * (450 * defect P 5 [12,2] + 25 * defect P 5 [11,3] - 150 * defect P 5 [11,2,2] +
      202 * defect P 5 [10,4] - 220 * defect P 5 [10,3,2] + 64 * defect P 5 [9,5] -
      154 * defect P 5 [9,4,2] - 33 / 2 * defect P 5 [9,3,3] + 60 * defect P 5 [9,3,2,2] +
      90 * defect P 5 [8,6] - 126 * defect P 5 [8,5,2] - 88 * defect P 5 [8,4,3] +
      12 * defect P 5 [8,4,2,2] + 48 * defect P 5 [8,3,3,2] + 81 / 2 * defect P 5 [7,7] -
      108 * defect P 5 [7,6,2] - 49 * defect P 5 [7,5,3] + 21 * defect P 5 [7,5,2,2] -
      38 * defect P 5 [7,4,4] + 58 * defect P 5 [7,4,3,2] + 5 * defect P 5 [7,3,3,3] -
      9 * defect P 5 [7,3,3,2,2] - 24 * defect P 5 [6,6,3] + 9 * defect P 5 [6,6,2,2] -
      58 * defect P 5 [6,5,4] + 54 * defect P 5 [6,5,3,2] + 14 * defect P 5 [6,4,4,2] +
      18 * defect P 5 [6,4,3,3] - 6 * defect P 5 [6,4,3,2,2] - 6 * defect P 5 [6,3,3,3,2] -
      8 * defect P 5 [5,5,5] + 15 * defect P 5 [5,5,4,2] + 33 / 4 * defect P 5 [5,5,3,3] -
      3 * defect P 5 [5,5,3,2,2] + 15 * defect P 5 [5,4,4,3] - 1 * defect P 5 [5,4,4,2,2] -
      10 * defect P 5 [5,4,3,3,2] - 11 / 12 * defect P 5 [5,3,3,3,3] +
      1 / 2 * defect P 5 [5,3,3,3,2,2] + 1 * defect P 5 [4,4,4,4] - 2 * defect P 5 [4,4,4,3,2] -
      4 / 3 * defect P 5 [4,4,3,3,3] + 1 / 2 * defect P 5 [4,4,3,3,2,2] +
      5 / 12 * defect P 5 [4,3,3,3,3,2] + 1 / 48 * defect P 5 [3,3,3,3,3,3]) +
    a ^ 3 * (1200 * defect P 5 [11,2,2] + 200 * defect P 5 [10,3,2] - 200 * defect P 5 [10,2,2,2] +
      632 * defect P 5 [9,4,2] + 8 * defect P 5 [9,3,3] - 360 * defect P 5 [9,3,2,2] +
      294 * defect P 5 [8,5,2] + 74 * defect P 5 [8,4,3] - 204 * defect P 5 [8,4,2,2] -
      78 * defect P 5 [8,3,3,2] + 40 * defect P 5 [8,3,2,2,2] + 258 * defect P 5 [7,6,2] +
      36 * defect P 5 [7,5,3] - 150 * defect P 5 [7,5,2,2] + 66 * defect P 5 [7,4,4] -
      170 * defect P 5 [7,4,3,2] + 12 * defect P 5 [7,4,2,2,2] - 14 / 3 * defect P 5 [7,3,3,3] +
      42 * defect P 5 [7,3,3,2,2] + 18 * defect P 5 [6,6,3] - 66 * defect P 5 [6,6,2,2] +
      86 * defect P 5 [6,5,4] - 126 * defect P 5 [6,5,3,2] + 10 * defect P 5 [6,5,2,2,2] -
      64 * defect P 5 [6,4,4,2] - 24 * defect P 5 [6,4,3,3] + 42 * defect P 5 [6,4,3,2,2] +
      12 * defect P 5 [6,3,3,3,2] - 2 * defect P 5 [6,3,3,2,2,2] + 32 / 3 * defect P 5 [5,5,5] -
      54 * defect P 5 [5,5,4,2] - 10 * defect P 5 [5,5,3,3] + 18 * defect P 5 [5,5,3,2,2] -
      24 * defect P 5 [5,4,4,3] + 12 * defect P 5 [5,4,4,2,2] + 24 * defect P 5 [5,4,3,3,2] -
      2 * defect P 5 [5,4,3,2,2,2] + 7 / 6 * defect P 5 [5,3,3,3,3] -
      2 * defect P 5 [5,3,3,3,2,2] - 2 * defect P 5 [4,4,4,4] + 6 * defect P 5 [4,4,4,3,2] -
      2 / 9 * defect P 5 [4,4,4,2,2,2] + 2 * defect P 5 [4,4,3,3,3] -
      2 * defect P 5 [4,4,3,3,2,2] - 5 / 6 * defect P 5 [4,3,3,3,3,2] -
      1 / 36 * defect P 5 [3,3,3,3,3,3]) +
    a ^ 4 * (900 * defect P 5 [10,2,2,2] + 300 * defect P 5 [9,3,2,2] -
      75 * defect P 5 [9,2,2,2,2] +
      372 * defect P 5 [8,4,2,2] + 36 * defect P 5 [8,3,3,2] - 140 * defect P 5 [8,3,2,2,2] +
      219 * defect P 5 [7,5,2,2] + 114 * defect P 5 [7,4,3,2] - 64 * defect P 5 [7,4,2,2,2] +
      3 / 2 * defect P 5 [7,3,3,3] - 57 * defect P 5 [7,3,3,2,2] +
      5 * defect P 5 [7,3,2,2,2,2] + 93 * defect P 5 [6,6,2,2] + 78 * defect P 5 [6,5,3,2] -
      44 * defect P 5 [6,5,2,2,2] + 50 * defect P 5 [6,4,4,2] + 10 * defect P 5 [6,4,3,3] -
      66 * defect P 5 [6,4,3,2,2] + 2 * defect P 5 [6,4,2,2,2,2] - 10 * defect P 5 [6,3,3,3,2] +
      6 * defect P 5 [6,3,3,2,2,2] + 40 * defect P 5 [5,5,4,2] + 4 * defect P 5 [5,5,3,3] -
      27 * defect P 5 [5,5,3,2,2] + 3 / 4 * defect P 5 [5,5,2,2,2,2] +
      11 * defect P 5 [5,4,4,3] - 21 * defect P 5 [5,4,4,2,2] - 22 * defect P 5 [5,4,3,3,2] +
      6 * defect P 5 [5,4,3,2,2,2] - 17 / 24 * defect P 5 [5,3,3,3,3] +
      3 * defect P 5 [5,3,3,3,2,2] + 1 * defect P 5 [4,4,4,4] - 6 * defect P 5 [4,4,4,3,2] +
      2 / 3 * defect P 5 [4,4,4,2,2,2] - 4 / 3 * defect P 5 [4,4,3,3,3] +
      3 * defect P 5 [4,4,3,3,2,2] + 5 / 6 * defect P 5 [4,3,3,3,3,2] +
      1 / 48 * defect P 5 [3,3,3,3,3,3]) +
    a ^ 5 * (180 * defect P 5 [9,2,2,2,2] + 100 * defect P 5 [8,3,2,2,2] -
      6 * defect P 5 [8,2,2,2,2,2] + 52 * defect P 5 [7,4,2,2,2] + 24 * defect P 5 [7,3,3,2,2] -
      10 * defect P 5 [7,3,2,2,2,2] + 34 * defect P 5 [6,5,2,2,2] +
      30 * defect P 5 [6,4,3,2,2] - 4 * defect P 5 [6,4,2,2,2,2] + 3 * defect P 5 [6,3,3,3,2] -
      6 * defect P 5 [6,3,3,2,2,2] + 12 * defect P 5 [5,5,3,2,2] -
      3 / 2 * defect P 5 [5,5,2,2,2,2] + 10 * defect P 5 [5,4,4,2,2] +
      7 * defect P 5 [5,4,3,3,2] - 6 * defect P 5 [5,4,3,2,2,2] +
      1 / 6 * defect P 5 [5,3,3,3,3] - 2 * defect P 5 [5,3,3,3,2,2] +
      2 * defect P 5 [4,4,4,3,2] - 2 / 3 * defect P 5 [4,4,4,2,2,2] +
      1 / 3 * defect P 5 [4,4,3,3,3] - 2 * defect P 5 [4,4,3,3,2,2] -
      5 / 12 * defect P 5 [4,3,3,3,3,2] - 1 / 120 * defect P 5 [3,3,3,3,3,3]) +
    a ^ 6 * (6 * defect P 5 [8,2,2,2,2,2] + 5 * defect P 5 [7,3,2,2,2,2] +
      2 * defect P 5 [6,4,2,2,2,2] + 2 * defect P 5 [6,3,3,2,2,2] +
      3 / 4 * defect P 5 [5,5,2,2,2,2] + 2 * defect P 5 [5,4,3,2,2,2] +
      1 / 2 * defect P 5 [5,3,3,3,2,2] + 2 / 9 * defect P 5 [4,4,4,2,2,2] +
      1 / 2 * defect P 5 [4,4,3,3,2,2] + 1 / 12 * defect P 5 [4,3,3,3,3,2] +
      1 / 720 * defect P 5 [3,3,3,3,3,3]) = 0 := by
  have h := all5 P 6 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num [init_mul,next_mul,second_mul,leaf_init,leaf_next,leaf_second,initial,next,second,
    third_mul,leaf_third,third,fourth_mul,leaf_fourth,fourth,Nat.factorial] at h
  linear_combination h + (-1 + a * 36) * hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
