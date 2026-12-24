import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedTable

/-! The coefficients of the single marked characteristic along arbitrary lines. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 5.
set_option maxRecDepth 16384 in
theorem marked_eq45
    (hx : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (a : ℝ) :
    a * (-3 * defect P 4 [9,2] - 3 * defect P 4 [8,3] - 3 * defect P 4 [7,4] + 2 * defect P 4
      [7,3,2] - 3 * defect P 4 [6,5] + defect P 4 [6,3,3] + defect P 4 [5,5,2] + 2 * defect P 4
      [5,4,3] - 1 / 2 * defect P 4 [5,3,3,2] - 1 / 6 * defect P 4 [4,3,3,3]) +
    a ^ 2 * (48 * defect P 4 [9,2] + 3 * defect P 4 [8,3] - 12 * defect P 4 [8,2,2] + 27 *
      defect P 4 [7,4] - 20 * defect P 4 [7,3,2] + 12 * defect P 4 [6,5] - 16 * defect P 4
      [6,4,2] - 2 * defect P 4 [6,3,3] + 3 * defect P 4 [6,3,2,2] - 8 * defect P 4 [5,5,2] - 10
      * defect P 4 [5,4,3] + defect P 4 [5,4,2,2] + 3 * defect P 4 [5,3,3,2] - 2 * defect P 4
      [4,4,4] + 2 * defect P 4 [4,4,3,2] + 1 / 2 * defect P 4 [4,3,3,3]) +
    a ^ 3 * (72 * defect P 4 [8,2,2] + 18 * defect P 4 [7,3,2] - 6 * defect P 4 [7,2,2,2] + 40
      * defect P 4 [6,4,2] + defect P 4 [6,3,3] - 12 * defect P 4 [6,3,2,2] + 16 * defect P 4
      [5,5,2] + 8 * defect P 4 [5,4,3] - 8 * defect P 4 [5,4,2,2] - 9 / 2 * defect P 4
      [5,3,3,2] + 2 * defect P 4 [4,4,4] - 4 * defect P 4 [4,4,3,2] - 1 / 2 * defect P 4
      [4,3,3,3]) +
    a ^ 4 * (16 * defect P 4 [7,2,2,2] + 9 * defect P 4 [6,3,2,2] + 7 * defect P 4 [5,4,2,2] +
      2 * defect P 4 [5,3,3,2] + 2 * defect P 4 [4,4,3,2] + 1 / 6 * defect P 4 [4,3,3,3]) = 0
      := by
  have h := marked_table4 hx 5 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num
      [init_mul, next_mul, leaf_init, leaf_next, initial, next, second_mul, leaf_second,
      second, third_mul, leaf_third, third, Nat.factorial] at h
  linear_combination h

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 5.
set_option maxRecDepth 16384 in
theorem marked_eq55
    (hx : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0)
    (a : ℝ) :
    (-900 * defect P 5 [11,3] - 120 * defect P 5 [10,4] - 378 * defect P 5 [9,5] + 120 * defect
      P 5 [9,3,3] - 216 * defect P 5 [8,6] + 48 * defect P 5 [8,4,3] - 108 * defect P 5 [7,7] +
      84 * defect P 5 [7,5,3] + 4 * defect P 5 [7,4,4] - 6 * defect P 5 [7,3,3,3] + 36 * defect
      P 5 [6,6,3] + 24 * defect P 5 [6,5,4] - 6 * defect P 5 [6,4,3,3] + 6 * defect P 5 [5,5,5]
      - 3 * defect P 5 [5,5,3,3] - 2 * defect P 5 [5,4,4,3]) +
    a * (12600 * defect P 5 [12,2] + 8100 * defect P 5 [11,3] + 4920 * defect P 5 [10,4] - 2400
      * defect P 5 [10,3,2] + 3546 * defect P 5 [9,5] - 480 * defect P 5 [9,4,2] - 840 * defect
      P 5 [9,3,3] + 2736 * defect P 5 [8,6] - 624 * defect P 5 [8,5,2] - 864 * defect P 5
      [8,4,3] + 120 * defect P 5 [8,3,3,2] + 1260 * defect P 5 [7,7] - 480 * defect P 5 [7,6,2]
      - 684 * defect P 5 [7,5,3] - 188 * defect P 5 [7,4,4] + 72 * defect P 5 [7,4,3,2] + 34 *
      defect P 5 [7,3,3,3] - 300 * defect P 5 [6,6,3] - 336 * defect P 5 [6,5,4] + 60 * defect
      P 5 [6,5,3,2] + 12 * defect P 5 [6,4,4,2] + 48 * defect P 5 [6,4,3,3] - 54 * defect P 5
      [5,5,5] + 12 * defect P 5 [5,5,4,2] + 21 * defect P 5 [5,5,3,3] + 26 * defect P 5
      [5,4,4,3] + 4 / 3 * defect P 5 [4,4,4,4]) +
    a ^ 2 * (-88200 * defect P 5 [12,2] - 7200 * defect P 5 [11,3] + 12600 * defect P 5
      [11,2,2] - 17400 * defect P 5 [10,4] + 13200 * defect P 5 [10,3,2] - 7488 * defect P 5
      [9,5] + 6480 * defect P 5 [9,4,2] + 1320 * defect P 5 [9,3,3] - 900 * defect P 5
      [9,3,2,2] - 5760 * defect P 5 [8,6] + 4128 * defect P 5 [8,5,2] + 2304 * defect P 5
      [8,4,3] - 240 * defect P 5 [8,4,2,2] - 540 * defect P 5 [8,3,3,2] - 2592 * defect P 5
      [7,7] + 3168 * defect P 5 [7,6,2] + 1476 * defect P 5 [7,5,3] - 168 * defect P 5
      [7,5,2,2] + 724 * defect P 5 [7,4,4] - 456 * defect P 5 [7,4,3,2] - 66 * defect P 5
      [7,3,3,3] + 636 * defect P 5 [6,6,3] - 72 * defect P 5 [6,6,2,2] + 1032 * defect P 5
      [6,5,4] - 324 * defect P 5 [6,5,3,2] - 108 * defect P 5 [6,4,4,2] - 108 * defect P 5
      [6,4,3,3] + 144 * defect P 5 [5,5,5] - 90 * defect P 5 [5,5,4,2] - 45 * defect P 5
      [5,5,3,3] - 66 * defect P 5 [5,4,4,3] - 4 * defect P 5 [4,4,4,4]) +
    a ^ 3 * (-52920 * defect P 5 [11,2,2] - 10800 * defect P 5 [10,3,2] + 2520 * defect P 5
      [10,2,2,2] - 11040 * defect P 5 [9,4,2] - 600 * defect P 5 [9,3,3] + 3060 * defect P 5
      [9,3,2,2] - 5664 * defect P 5 [8,5,2] - 1488 * defect P 5 [8,4,3] + 1200 * defect P 5
      [8,4,2,2] + 720 * defect P 5 [8,3,3,2] - 4128 * defect P 5 [7,6,2] - 876 * defect P 5
      [7,5,3] + 696 * defect P 5 [7,5,2,2] - 540 * defect P 5 [7,4,4] + 696 * defect P 5
      [7,4,3,2] + 54 * defect P 5 [7,3,3,3] - 372 * defect P 5 [6,6,3] + 288 * defect P 5
      [6,6,2,2] - 720 * defect P 5 [6,5,4] + 468 * defect P 5 [6,5,3,2] + 180 * defect P 5
      [6,4,4,2] + 96 * defect P 5 [6,4,3,3] - 96 * defect P 5 [5,5,5] + 144 * defect P 5
      [5,5,4,2] + 39 * defect P 5 [5,5,3,3] + 62 * defect P 5 [5,4,4,3] + 4 * defect P 5
      [4,4,4,4]) +
    a ^ 4 * (-5880 * defect P 5 [10,2,2,2] - 2160 * defect P 5 [9,3,2,2] - 960 * defect P 5
      [8,4,2,2] - 300 * defect P 5 [8,3,3,2] - 528 * defect P 5 [7,5,2,2] - 312 * defect P 5
      [7,4,3,2] - 16 * defect P 5 [7,3,3,3] - 216 * defect P 5 [6,6,2,2] - 204 * defect P 5
      [6,5,3,2] - 84 * defect P 5 [6,4,4,2] - 30 * defect P 5 [6,4,3,3] - 66 * defect P 5
      [5,5,4,2] - 12 * defect P 5 [5,5,3,3] - 20 * defect P 5 [5,4,4,3] - 4 / 3 * defect P 5
      [4,4,4,4]) = 0 := by
  have h := marked_table5 hx 5 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num
      [init_mul, next_mul, leaf_init, leaf_next, initial, next, second_mul, leaf_second,
      second, third_mul, leaf_third, third, Nat.factorial] at h
  linear_combination h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
