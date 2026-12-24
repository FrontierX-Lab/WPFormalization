import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedTable

/-! The coefficients of the single marked characteristic along arbitrary lines. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 3.
set_option maxRecDepth 16384 in
theorem marked_eq43
    (hx : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (a : ℝ) :
    (240 * defect P 4 [8,3] + 72 * defect P 4 [7,4] + 60 * defect P 4 [6,5]) +
    a * (-1800 * defect P 4 [9,2] - 840 * defect P 4 [8,3] - 384 * defect P 4 [7,4] - 264 *
      defect P 4 [6,5]) +
    a ^ 2 * (4320 * defect P 4 [9,2] + 600 * defect P 4 [8,3] + 312 * defect P 4 [7,4] + 204 *
      defect P 4 [6,5]) = 0 := by
  have h := marked_table4 hx 3 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num [init_mul,next_mul,leaf_init,leaf_next,initial,next,Nat.factorial] at h
  linear_combination h

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 3.
set_option maxRecDepth 16384 in
theorem marked_eq53
    (hx : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0)
    (a : ℝ) :
    (-141120 * defect P 5 [11,3] - 30240 * defect P 5 [10,4] - 15840 * defect P 5 [9,5] - 10080
      * defect P 5 [8,6] - 4320 * defect P 5 [7,7]) +
    a * (1451520 * defect P 5 [12,2] + 463680 * defect P 5 [11,3] + 141120 * defect P 5 [10,4]
      + 61920 * defect P 5 [9,5] + 37440 * defect P 5 [8,6] + 15840 * defect P 5 [7,7]) +
    a ^ 2 * (-3265920 * defect P 5 [12,2] - 322560 * defect P 5 [11,3] - 110880 * defect P 5
      [10,4] - 46080 * defect P 5 [9,5] - 27360 * defect P 5 [8,6] - 11520 * defect P 5 [7,7])
      = 0 := by
  have h := marked_table5 hx 3 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num [init_mul,next_mul,leaf_init,leaf_next,initial,next,Nat.factorial] at h
  linear_combination h

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 4.
set_option maxRecDepth 16384 in
theorem marked_eq44
    (hx : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (a : ℝ) :
    (-24 * defect P 4 [8,3] - 4 * defect P 4 [7,4] - 12 * defect P 4 [6,5] + 3 * defect P 4
      [6,3,3] + 2 * defect P 4 [5,4,3]) +
    a * (240 * defect P 4 [9,2] + 168 * defect P 4 [8,3] + 112 * defect P 4 [7,4] - 36 * defect
      P 4 [7,3,2] + 96 * defect P 4 [6,5] - 12 * defect P 4 [6,4,2] - 15 * defect P 4 [6,3,3] -
      6 * defect P 4 [5,5,2] - 18 * defect P 4 [5,4,3] - 2 * defect P 4 [4,4,4]) +
    a ^ 2 * (-1200 * defect P 4 [9,2] - 144 * defect P 4 [8,3] + 120 * defect P 4 [8,2,2] - 228
      * defect P 4 [7,4] + 132 * defect P 4 [7,3,2] - 156 * defect P 4 [6,5] + 72 * defect P 4
      [6,4,2] + 21 * defect P 4 [6,3,3] + 30 * defect P 4 [5,5,2] + 30 * defect P 4 [5,4,3] + 4
      * defect P 4 [4,4,4]) +
    a ^ 3 * (-300 * defect P 4 [8,2,2] - 96 * defect P 4 [7,3,2] - 60 * defect P 4 [6,4,2] - 9
      * defect P 4 [6,3,3] - 24 * defect P 4 [5,5,2] - 14 * defect P 4 [5,4,3] - 2 * defect P 4
      [4,4,4]) = 0 := by
  have h := marked_table4 hx 4 (by decide) a
  have hz : defect P 4 [10] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide))))
  rw [show signed P 4 = _ from funext (reverse P 4)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num
      [init_mul, next_mul, leaf_init, leaf_next, initial, next, second_mul, leaf_second,
      second, Nat.factorial] at h
  linear_combination h

set_option maxHeartbeats 8500000 in
-- Evaluate the remaining terms of the weighted line in degree 4.
set_option maxRecDepth 16384 in
theorem marked_eq54
    (hx : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0)
    (a : ℝ) :
    (25200 * defect P 5 [11,3] + 4800 * defect P 5 [10,4] + 5040 * defect P 5 [9,5] - 900 *
      defect P 5 [9,3,3] + 3456 * defect P 5 [8,6] - 480 * defect P 5 [8,4,3] + 1536 * defect P
      5 [7,7] - 336 * defect P 5 [7,5,3] - 72 * defect P 5 [7,4,4] - 144 * defect P 5 [6,6,3] -
      120 * defect P 5 [6,5,4] - 18 * defect P 5 [5,5,5]) +
    a * (-282240 * defect P 5 [12,2] - 131040 * defect P 5 [11,3] - 56640 * defect P 5 [10,4] +
      15120 * defect P 5 [10,3,2] - 31680 * defect P 5 [9,5] + 3600 * defect P 5 [9,4,2] + 3960
      * defect P 5 [9,3,3] - 21312 * defect P 5 [8,6] + 2160 * defect P 5 [8,5,2] + 2880 *
      defect P 5 [8,4,3] - 9312 * defect P 5 [7,7] + 1584 * defect P 5 [7,6,2] + 1728 * defect
      P 5 [7,5,3] + 576 * defect P 5 [7,4,4] + 720 * defect P 5 [6,6,3] + 792 * defect P 5
      [6,5,4] + 108 * defect P 5 [5,5,5]) +
    a ^ 2 * (1128960 * defect P 5 [12,2] + 105840 * defect P 5 [11,3] - 70560 * defect P 5
      [11,2,2] + 92160 * defect P 5 [10,4] - 50400 * defect P 5 [10,3,2] + 41760 * defect P 5
      [9,5] - 17280 * defect P 5 [9,4,2] - 5220 * defect P 5 [9,3,3] + 26496 * defect P 5 [8,6]
      - 8640 * defect P 5 [8,5,2] - 4320 * defect P 5 [8,4,3] + 11376 * defect P 5 [7,7] - 6048
      * defect P 5 [7,6,2] - 2448 * defect P 5 [7,5,3] - 936 * defect P 5 [7,4,4] - 1008 *
      defect P 5 [6,6,3] - 1224 * defect P 5 [6,5,4] - 162 * defect P 5 [5,5,5]) +
    a ^ 3 * (161280 * defect P 5 [11,2,2] + 35280 * defect P 5 [10,3,2] + 13680 * defect P 5
      [9,4,2] + 2160 * defect P 5 [9,3,3] + 6480 * defect P 5 [8,5,2] + 1920 * defect P 5
      [8,4,3] + 4464 * defect P 5 [7,6,2] + 1056 * defect P 5 [7,5,3] + 432 * defect P 5
      [7,4,4] + 432 * defect P 5 [6,6,3] + 552 * defect P 5 [6,5,4] + 72 * defect P 5 [5,5,5])
      = 0 := by
  have h := marked_table5 hx 4 (by decide) a
  have hz : defect P 5 [13] = 0 := by
    exact sub_eq_zero.mpr (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide))))
  rw [show signed P 5 = _ from funext (reverse P 5)] at h
  norm_num [List.reverse_cons,hz,pick] at h
  simp only [factor,pow_succ,pow_zero] at h
  norm_num
      [init_mul, next_mul, leaf_init, leaf_next, initial, next, second_mul, leaf_second,
      second, Nat.factorial] at h
  linear_combination h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
