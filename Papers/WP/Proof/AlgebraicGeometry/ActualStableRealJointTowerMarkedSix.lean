import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedTable

/-! The coefficients of the single marked characteristic along arbitrary lines. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 6.
set_option maxRecDepth 16384 in
theorem marked_eq46
    (hx : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (a : ℝ) :
    a ^ 3 * (-3 / 2 * defect P 4 [8,2,2] + 1 / 3 * defect P 4 [7,2,2,2] - 3 * defect P 4
      [6,4,2] + defect P 4 [6,3,2,2] + defect P 4 [5,4,2,2] - 1 / 6 * defect P 4 [5,3,2,2,2] -
      1 / 2 * defect P 4 [4,4,4] + defect P 4 [4,4,3,2] - 1 / 4 * defect P 4 [4,3,3,2,2]) +
    a ^ 4 * (-3 * defect P 4 [7,2,2,2] - defect P 4 [6,3,2,2] + 1 / 4 * defect P 4 [6,2,2,2,2]
      - 4 * defect P 4 [5,4,2,2] + 5 / 6 * defect P 4 [5,3,2,2,2] - defect P 4 [4,4,3,2] + 1 /
      3 * defect P 4 [4,4,2,2,2] + 1 / 2 * defect P 4 [4,3,3,2,2]) +
    a ^ 5 * (-3 / 4 * defect P 4 [6,2,2,2,2] - 2 / 3 * defect P 4 [5,3,2,2,2] - 1 / 3 * defect
      P 4 [4,4,2,2,2] - 1 / 4 * defect P 4 [4,3,3,2,2]) = 0 := by
  have h := marked_table4 hx 6 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num
      [init_mul, next_mul, leaf_init, leaf_next, initial, next, second_mul, leaf_second,
      second, third_mul, leaf_third, third, fourth_mul, leaf_fourth, fourth,
      Nat.factorial] at h
  linear_combination h

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 6.
set_option maxRecDepth 16384 in
theorem marked_eq56
    (hx : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0)
    (a : ℝ) :
    (4 * defect P 5 [11,3] + 4 * defect P 5 [9,5] - 3 / 2 * defect P 5 [9,3,3] + 2 * defect P 5
      [7,7] - 3 * defect P 5 [7,5,3] + 1 / 3 * defect P 5 [7,3,3,3] - 1 / 2 * defect P 5
      [5,5,5] + 1 / 2 * defect P 5 [5,5,3,3] - 1 / 24 * defect P 5 [5,3,3,3,3]) +
    a * (-120 * defect P 5 [12,2] - 104 * defect P 5 [11,3] - 88 * defect P 5 [10,4] + 60 *
      defect P 5 [10,3,2] - 80 * defect P 5 [9,5] + 6 * defect P 5 [9,4,2] + 27 * defect P 5
      [9,3,3] - 72 * defect P 5 [8,6] + 36 * defect P 5 [8,5,2] + 42 * defect P 5 [8,4,3] - 12
      * defect P 5 [8,3,3,2] - 36 * defect P 5 [7,7] + 18 * defect P 5 [7,6,2] + 42 * defect P
      5 [7,5,3] + 6 * defect P 5 [7,4,4] - 4 * defect P 5 [7,4,3,2] - 4 * defect P 5 [7,3,3,3]
      + 18 * defect P 5 [6,6,3] + 24 * defect P 5 [6,5,4] - 12 * defect P 5 [6,5,3,2] - 8 *
      defect P 5 [6,4,3,3] + defect P 5 [6,3,3,3,2] + 6 * defect P 5 [5,5,5] - 2 * defect P 5
      [5,5,4,2] - 5 * defect P 5 [5,5,3,3] - 4 * defect P 5 [5,4,4,3] + defect P 5 [5,4,3,3,2]
      + 1 / 3 * defect P 5 [5,3,3,3,3] + 1 / 3 * defect P 5 [4,4,3,3,3]) +
    a ^ 2 * (1800 * defect P 5 [12,2] + 100 * defect P 5 [11,3] - 450 * defect P 5 [11,2,2] +
      808 * defect P 5 [10,4] - 660 * defect P 5 [10,3,2] + 256 * defect P 5 [9,5] - 462 *
      defect P 5 [9,4,2] - 99 / 2 * defect P 5 [9,3,3] + 120 * defect P 5 [9,3,2,2] + 360 *
      defect P 5 [8,6] - 378 * defect P 5 [8,5,2] - 264 * defect P 5 [8,4,3] + 24 * defect P 5
      [8,4,2,2] + 96 * defect P 5 [8,3,3,2] + 162 * defect P 5 [7,7] - 324 * defect P 5 [7,6,2]
      - 147 * defect P 5 [7,5,3] + 42 * defect P 5 [7,5,2,2] - 114 * defect P 5 [7,4,4] + 116 *
      defect P 5 [7,4,3,2] + 10 * defect P 5 [7,3,3,3] - 9 * defect P 5 [7,3,3,2,2] - 72 *
      defect P 5 [6,6,3] + 18 * defect P 5 [6,6,2,2] - 174 * defect P 5 [6,5,4] + 108 * defect
      P 5 [6,5,3,2] + 28 * defect P 5 [6,4,4,2] + 36 * defect P 5 [6,4,3,3] - 6 * defect P 5
      [6,4,3,2,2] - 6 * defect P 5 [6,3,3,3,2] - 24 * defect P 5 [5,5,5] + 30 * defect P 5
      [5,5,4,2] + 33 / 2 * defect P 5 [5,5,3,3] - 3 * defect P 5 [5,5,3,2,2] + 30 * defect P 5
      [5,4,4,3] - defect P 5 [5,4,4,2,2] - 10 * defect P 5 [5,4,3,3,2] - 11 / 12 * defect P 5
      [5,3,3,3,3] + 2 * defect P 5 [4,4,4,4] - 2 * defect P 5 [4,4,4,3,2] - 4 / 3 * defect P 5
      [4,4,3,3,3]) +
    a ^ 3 * (3600 * defect P 5 [11,2,2] + 600 * defect P 5 [10,3,2] - 400 * defect P 5
      [10,2,2,2] + 1896 * defect P 5 [9,4,2] + 24 * defect P 5 [9,3,3] - 720 * defect P 5
      [9,3,2,2] + 882 * defect P 5 [8,5,2] + 222 * defect P 5 [8,4,3] - 408 * defect P 5
      [8,4,2,2] - 156 * defect P 5 [8,3,3,2] + 40 * defect P 5 [8,3,2,2,2] + 774 * defect P 5
      [7,6,2] + 108 * defect P 5 [7,5,3] - 300 * defect P 5 [7,5,2,2] + 198 * defect P 5
      [7,4,4] - 340 * defect P 5 [7,4,3,2] + 12 * defect P 5 [7,4,2,2,2] - 28 / 3 * defect P 5
      [7,3,3,3] + 42 * defect P 5 [7,3,3,2,2] + 54 * defect P 5 [6,6,3] - 132 * defect P 5
      [6,6,2,2] + 258 * defect P 5 [6,5,4] - 252 * defect P 5 [6,5,3,2] + 10 * defect P 5
      [6,5,2,2,2] - 128 * defect P 5 [6,4,4,2] - 48 * defect P 5 [6,4,3,3] + 42 * defect P 5
      [6,4,3,2,2] + 12 * defect P 5 [6,3,3,3,2] + 32 * defect P 5 [5,5,5] - 108 * defect P 5
      [5,5,4,2] - 20 * defect P 5 [5,5,3,3] + 18 * defect P 5 [5,5,3,2,2] - 48 * defect P 5
      [5,4,4,3] + 12 * defect P 5 [5,4,4,2,2] + 24 * defect P 5 [5,4,3,3,2] + 7 / 6 * defect P
      5 [5,3,3,3,3] - 4 * defect P 5 [4,4,4,4] + 6 * defect P 5 [4,4,4,3,2] + 2 * defect P 5
      [4,4,3,3,3]) +
    a ^ 4 * (1800 * defect P 5 [10,2,2,2] + 600 * defect P 5 [9,3,2,2] - 75 * defect P 5
      [9,2,2,2,2] + 744 * defect P 5 [8,4,2,2] + 72 * defect P 5 [8,3,3,2] - 140 * defect P 5
      [8,3,2,2,2] + 438 * defect P 5 [7,5,2,2] + 228 * defect P 5 [7,4,3,2] - 64 * defect P 5
      [7,4,2,2,2] + 3 * defect P 5 [7,3,3,3] - 57 * defect P 5 [7,3,3,2,2] + 186 * defect P 5
      [6,6,2,2] + 156 * defect P 5 [6,5,3,2] - 44 * defect P 5 [6,5,2,2,2] + 100 * defect P 5
      [6,4,4,2] + 20 * defect P 5 [6,4,3,3] - 66 * defect P 5 [6,4,3,2,2] - 10 * defect P 5
      [6,3,3,3,2] + 80 * defect P 5 [5,5,4,2] + 8 * defect P 5 [5,5,3,3] - 27 * defect P 5
      [5,5,3,2,2] + 22 * defect P 5 [5,4,4,3] - 21 * defect P 5 [5,4,4,2,2] - 22 * defect P 5
      [5,4,3,3,2] - 17 / 24 * defect P 5 [5,3,3,3,3] + 2 * defect P 5 [4,4,4,4] - 6 * defect P
      5 [4,4,4,3,2] - 4 / 3 * defect P 5 [4,4,3,3,3]) +
    a ^ 5 * (180 * defect P 5 [9,2,2,2,2] + 100 * defect P 5 [8,3,2,2,2] + 52 * defect P 5
      [7,4,2,2,2] + 24 * defect P 5 [7,3,3,2,2] + 34 * defect P 5 [6,5,2,2,2] + 30 * defect P 5
      [6,4,3,2,2] + 3 * defect P 5 [6,3,3,3,2] + 12 * defect P 5 [5,5,3,2,2] + 10 * defect P 5
      [5,4,4,2,2] + 7 * defect P 5 [5,4,3,3,2] + 1 / 6 * defect P 5 [5,3,3,3,3] + 2 * defect P
      5 [4,4,4,3,2] + 1 / 3 * defect P 5 [4,4,3,3,3]) = 0 := by
  have h := marked_table5 hx 6 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num
      [init_mul, next_mul, leaf_init, leaf_next, initial, next, second_mul, leaf_second,
      second, third_mul, leaf_third, third, fourth_mul, leaf_fourth, fourth,
      Nat.factorial] at h
  linear_combination h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
