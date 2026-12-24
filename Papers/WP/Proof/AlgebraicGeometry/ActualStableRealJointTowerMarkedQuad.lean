import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeQuinticDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedFive

/-! Shorter gluing equations for the measured genus-five residuals. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_7_6_2_2
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [7,6,2,2] + 3913 / 22 * residual [11,4] + 182 / 9 * residual [10,4,2] + 91 / 6 *
      residual [10,3,3] - 221 / 22 * residual [10,5] + 7 / 2 * residual [9,4,2,2] + 3 / 2 *
      residual [8,5,2,2] = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,_,v1_3,_,_,v1_6,_,_,_,_,_,_,_⟩ := wide_discrepancies P
  rw [← v1_6, ← v0_13, ← v0_10, ← v0_9, ← v0_11, ← v1_1, ← v1_3]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    -239411 / 207360 * marked_eq43 h4 (-1) + 2388757 / 285120 * marked_eq43 h4 0 + 22043 /
      51840 * marked_eq44 h4 (-1) - 23023 / 8640 * marked_eq44 h4 0 + 12803 / 25920 *
      marked_eq44 h4 2 + 35 / 288 * marked_eq45 h4 (-1) - 7 / 144 * marked_eq45 h4 2 + 65 / 864
      * marked_eq53 h5 (-1) + 169 / 4320 * marked_eq53 h5 0 + 533 / 6480 * marked_eq54 h5 (-1)
      - 2639 / 4320 * marked_eq54 h5 0 + 611 / 12960 * marked_eq54 h5 2 - 13 / 180 *
      marked_eq55 h5 (-1) + 13 / 1080 * marked_eq55 h5 (-2) + 13 / 60 * marked_eq55 h5 0 - 13 /
      360 * marked_eq55 h5 2 + 121046713 / 255467520 * row410 P + 5000837 / 2903040 * row411 P
      - 38963 / 20736 * row412 P + 49 / 192 * row413 P + 33271313 / 5322240 * row420 P - 26893
      / 5760 * row421 P + 203 / 288 * row422 P - 269939 / 34560 * row430 P + 203 / 192 * row431
      P + 35 / 24 * row440 P + 1303783 / 12830400 * row510 P - 299 / 43200 * row511 P - 13 / 45
      * row512 P + 611 / 2160 * row513 P + 6149 / 14400 * row520 P - 3341 / 4320 * row521 P +
      221 / 432 * row522 P - 1781 / 1440 * row530 P + 247 / 360 * row531 P + 871 / 1080 *
      row540 P

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_6_5_4_2
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [6,5,4,2] - 482131 / 99 * residual [11,4] + 6994 / 27 * residual [10,4,2] + 65 /
      27 * residual [10,3,3] - 195 * residual [9,4,3] - 130 / 27 * residual [7,6,3] - 559 / 27
      * residual [7,5,4] - 1352 / 33 * residual [10,5] - 65 / 6 * residual [9,5,2] - 41 / 6 *
      residual [9,4,2,2] - 19 / 3 * residual [9,3,3,2] - 1 / 6 * residual [8,5,2,2] + 16 / 3 *
      residual [8,4,3,2] + 2 * residual [8,3,3,3] + 3 / 4 * residual [6,5,3,3] + 1 / 2 *
      residual [6,4,4,3] = 0 := by
  obtain ⟨_,v0_1,v0_2,_,_,_,v0_6,v0_7,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,v1_2,v1_3,v1_4,v1_5,_,_,_,_,v1_10,v1_11,v1_12,_⟩ := wide_discrepancies P
  rw [← v1_10, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1, ← v0_11, ← v0_7, ← v1_1, ←
      v1_2, ← v1_3, ← v1_4, ← v1_5, ← v1_11, ← v1_12]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    -355106467 / 95800320 * marked_eq43 h4 (-1) - 72273601 / 3991680 * marked_eq43 h4 0 -
      322003 / 103680 * marked_eq44 h4 (-1) - 191011 / 51840 * marked_eq44 h4 0 - 35483 / 51840
      * marked_eq44 h4 2 + 1391 / 1728 * marked_eq45 h4 (-1) - 163 / 864 * marked_eq45 h4 2 -
      702091 / 1866240 * marked_eq53 h5 (-1) - 3738683 / 3265920 * marked_eq53 h5 0 - 94939 /
      362880 * marked_eq54 h5 (-1) - 172159 / 36288 * marked_eq54 h5 0 - 11297 / 60480 *
      marked_eq54 h5 2 + 7969 / 15120 * marked_eq55 h5 (-1) - 1417 / 20160 * marked_eq55 h5
      (-2) - 44603 / 10080 * marked_eq55 h5 0 + 3653 / 60480 * marked_eq55 h5 2 - 90285952861 /
      10729635840 * row410 P + 23725404847 / 4023613440 * row411 P - 636019 / 622080 * row412 P
      + 6337 / 5760 * row413 P - 1673521891 / 182891520 * row420 P + 861919 / 311040 * row421 P
      + 10837 / 2880 * row422 P + 86299 / 69120 * row430 P + 1779 / 640 * row431 P + 611 / 720
      * row440 P - 240271421 / 287400960 * row510 P + 682019 / 6220800 * row511 P + 4844983 /
      6531840 * row512 P - 2587 / 20160 * row513 P - 23849813 / 9331200 * row520 P + 5142163 /
      3265920 * row521 P - 143 / 288 * row522 P - 426205 / 435456 * row530 P - 3081 / 2240 *
      row531 P - 9841 / 5040 * row540 P

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_5_4_4_4
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [5,4,4,4] - 429962 / 33 * residual [11,4] + 4472 / 9 * residual [10,4,2] - 10985 /
      36 * residual [10,3,3] - 611 * residual [9,4,3] - 1417 / 18 * residual [7,6,3] - 923 / 9
      * residual [7,5,4] - 3640 / 11 * residual [10,5] - 273 / 4 * residual [9,5,2] - 5 *
      residual [9,4,2,2] - 17 * residual [9,3,3,2] - residual [8,5,2,2] - 4 * residual
      [8,4,3,2] - 3 * residual [8,3,3,3] - 2 * residual [7,4,4,2] - 9 / 2 * residual [6,5,3,3]
      + 3 * residual [6,4,4,3] = 0 := by
  obtain ⟨_,v0_1,v0_2,_,_,_,v0_6,v0_7,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,v1_2,v1_3,v1_4,v1_5,_,_,v1_8,_,_,v1_11,v1_12,v1_13⟩ := wide_discrepancies P
  rw [← v1_13, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1, ← v0_11, ← v0_7, ← v1_1, ←
      v1_2, ← v1_3, ← v1_4, ← v1_5, ← v1_8, ← v1_11, ← v1_12]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    211776671 / 15966720 * marked_eq43 h4 (-1) - 2268803 / 73920 * marked_eq43 h4 0 - 34321 /
      17280 * marked_eq44 h4 (-1) + 1503593 / 8640 * marked_eq44 h4 0 + 69349 / 8640 *
      marked_eq44 h4 2 - 4519 / 288 * marked_eq45 h4 (-1) + 371 / 144 * marked_eq45 h4 2 +
      275951 / 136080 * marked_eq53 h5 (-1) - 163397 / 34020 * marked_eq53 h5 0 + 7631 / 10080
      * marked_eq54 h5 (-1) + 88049 / 15120 * marked_eq54 h5 0 + 13091 / 15120 * marked_eq54 h5
      2 + 8983 / 2520 * marked_eq55 h5 (-1) - 4927 / 10080 * marked_eq55 h5 (-2) + 117169 /
      1680 * marked_eq55 h5 0 + 5681 / 10080 * marked_eq55 h5 2 - 16712305747 / 1788272640 *
      row410 P + 11946355909 / 670602240 * row411 P - 4982641 / 103680 * row412 P - 7673 / 960
      * row413 P + 10674121267 / 335301120 * row420 P - 1905527 / 51840 * row421 P - 5951 / 160
      * row422 P + 81529 / 11520 * row430 P - 12513 / 320 * row431 P - 889 / 120 * row440 P +
      616031 / 712800 * row510 P - 66781 / 72576 * row511 P - 1459471 / 544320 * row512 P -
      23647 / 10080 * row513 P + 739427 / 544320 * row520 P - 907231 / 272160 * row521 P - 767
      / 144 * row522 P + 358241 / 181440 * row530 P - 28223 / 3360 * row531 P + 37739 / 2520 *
      row540 P

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
