import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFive

/-! Measured short-background coefficients in genera four and five. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

theorem row410 (P : PsiTheory) :
    -40320 * defect P 4 [10] = 0 := by
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 10 0 (.inr (by decide)))))

theorem row420 (P : PsiTheory) :
    15120 * defect P 4 [10] - 720 * defect P 4 [8,3] - 240 * defect P 4 [7,4] -
    144 * defect P 4 [6,5] = 0 := by
  simpa using eq42 P 0

theorem row411 (P : PsiTheory) :
    -35280 * defect P 4 [10] + 5040 * defect P 4 [9,2] + 1440 * defect P 4 [8,3] +
    480 * defect P 4 [7,4] + 288 * defect P 4 [6,5] = 0 := by
  linear_combination (eq42 P 1 - eq42 P (-1)) / 2

theorem row430 (P : PsiTheory) :
    -1200 * defect P 4 [10] + 240 * defect P 4 [8,3] + 72 * defect P 4 [7,4] +
    60 * defect P 4 [6,5] - 12 * defect P 4 [6,3,3] - 12 * defect P 4 [5,4,3] -
    4 / 3 * defect P 4 [4,4,4] = 0 := by
  simpa using eq43 P 0

set_option maxHeartbeats 1500000 in
-- Interpolate the linear coefficient at four rational slopes.
theorem row421 (P : PsiTheory) :
    5400 * defect P 4 [10] - 1800 * defect P 4 [9,2] - 840 * defect P 4 [8,3] -
    384 * defect P 4 [7,4] + 120 * defect P 4 [7,3,2] - 264 * defect P 4 [6,5] +
    48 * defect P 4 [6,4,2] + 36 * defect P 4 [6,3,3] + 18 * defect P 4 [5,5,2] +
    36 * defect P 4 [5,4,3] + 4 * defect P 4 [4,4,4] = 0 := by
  linear_combination eq43 P 1 - eq43 P (-1) / 3 - eq43 P 0 / 2 - eq43 P 2 / 6

theorem row412 (P : PsiTheory) :
    4320 * defect P 4 [9,2] + 600 * defect P 4 [8,3] - 360 * defect P 4 [8,2,2] +
    312 * defect P 4 [7,4] - 240 * defect P 4 [7,3,2] + 204 * defect P 4 [6,5] -
    96 * defect P 4 [6,4,2] - 36 * defect P 4 [6,3,3] - 36 * defect P 4 [5,5,2] -
    36 * defect P 4 [5,4,3] - 4 * defect P 4 [4,4,4] = 0 := by
  linear_combination (eq43 P 1 + eq43 P (-1)) / 2 - eq43 P 0

theorem row510 (P : PsiTheory) :
    39916800 * defect P 5 [13] = 0 := by
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr
    (narrow_agree P 5 _ (narrow_twos 13 0 (.inr (by decide)))))

theorem row520 (P : PsiTheory) :
    -16329600 * defect P 5 [13] + 362880 * defect P 5 [11,3] + 80640 * defect P 5 [10,4] +
    30240 * defect P 5 [9,5] + 17280 * defect P 5 [8,6] + 7200 * defect P 5 [7,7] = 0 := by
  simpa using eq52 P 0

theorem row511 (P : PsiTheory) :
    36288000 * defect P 5 [13] - 3628800 * defect P 5 [12,2] - 725760 * defect P 5 [11,3] -
    161280 * defect P 5 [10,4] - 60480 * defect P 5 [9,5] - 34560 * defect P 5 [8,6] -
    14400 * defect P 5 [7,7] = 0 := by
  linear_combination (eq52 P 1 - eq52 P (-1)) / 2

theorem row530 (P : PsiTheory) :
    1693440 * defect P 5 [13] - 141120 * defect P 5 [11,3] - 30240 * defect P 5 [10,4] -
    15840 * defect P 5 [9,5] + 2520 * defect P 5 [9,3,3] - 10080 * defect P 5 [8,6] +
    1440 * defect P 5 [8,4,3] - 4320 * defect P 5 [7,7] + 720 * defect P 5 [7,5,3] +
    240 * defect P 5 [7,4,4] + 288 * defect P 5 [6,6,3] + 288 * defect P 5 [6,5,4] +
    36 * defect P 5 [5,5,5] = 0 := by
  simpa using eq53 P 0

set_option maxHeartbeats 1500000 in
-- Interpolate the linear coefficient at four rational slopes.
theorem row521 (P : PsiTheory) :
    -6531840 * defect P 5 [13] + 1451520 * defect P 5 [12,2] + 463680 * defect P 5 [11,3] +
    141120 * defect P 5 [10,4] - 40320 * defect P 5 [10,3,2] + 61920 * defect P 5 [9,5] -
    10080 * defect P 5 [9,4,2] - 7560 * defect P 5 [9,3,3] + 37440 * defect P 5 [8,6] -
    4320 * defect P 5 [8,5,2] - 4320 * defect P 5 [8,4,3] + 15840 * defect P 5 [7,7] -
    2880 * defect P 5 [7,6,2] - 2160 * defect P 5 [7,5,3] - 720 * defect P 5 [7,4,4] -
    864 * defect P 5 [6,6,3] - 864 * defect P 5 [6,5,4] - 108 * defect P 5 [5,5,5] = 0 := by
  linear_combination eq53 P 1 - eq53 P (-1) / 3 - eq53 P 0 / 2 - eq53 P 2 / 6

set_option maxHeartbeats 1200000 in
-- The even part of the cubic has only two coefficients.
theorem row512 (P : PsiTheory) :
    -3265920 * defect P 5 [12,2] - 322560 * defect P 5 [11,3] + 181440 * defect P 5 [11,2,2] -
    110880 * defect P 5 [10,4] + 80640 * defect P 5 [10,3,2] - 46080 * defect P 5 [9,5] +
    20160 * defect P 5 [9,4,2] + 7560 * defect P 5 [9,3,3] - 27360 * defect P 5 [8,6] +
    8640 * defect P 5 [8,5,2] + 4320 * defect P 5 [8,4,3] - 11520 * defect P 5 [7,7] +
    5760 * defect P 5 [7,6,2] + 2160 * defect P 5 [7,5,3] + 720 * defect P 5 [7,4,4] +
    864 * defect P 5 [6,6,3] + 864 * defect P 5 [6,5,4] + 108 * defect P 5 [5,5,5] = 0 := by
  linear_combination (eq53 P 1 + eq53 P (-1)) / 2 - eq53 P 0


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
