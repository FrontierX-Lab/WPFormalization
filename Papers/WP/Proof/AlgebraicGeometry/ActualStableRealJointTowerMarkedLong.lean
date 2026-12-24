import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeQuinticDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedFive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedSix

/-! Shorter gluing equations for the measured genus-five residuals. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial WP.Analysis.DifferentialPolynomials

local notation "P" => topologicalPsiTheory

private theorem marked_edge_second_zero (h : Cubic.FourFour) (L : List ℤ) :
    edgeSum P 2 L = 0 := by
  have he (d : List ℤ) : defect P (5-2) d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr h d)
  simp only [edgeSum,edge,he,mul_zero,ite_self,Finset.sum_const_zero]

private theorem marked_six_reading (h : Cubic.FourFour) :
    15 * defect P 5 [3,3,3,3,3,3] +
      75 * defect P 5 [4,3,3,3,3,2] -
      30 * defect P 4 [3,3,3,2,2,2] -
      2265 / 8 * defect P 4 [3,3,3,3,2] -
      10 * defect P 4 [4,3,2,2,2,2] -
      705 / 2 * defect P 4 [4,3,3,2,2] -
      625 * defect P 4 [4,3,3,3] +
      119 / 24 * defect P 3 [4,4] = residual [4,3,3,3,3,3] := by
  have hz : defect P 3 [4,4] = 0 := sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr h [4,4])
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u⟩ := last_upper P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l⟩ := last_loop P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s⟩ := long_first P
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d⟩ := last_double P
  rw [two_sides P _ (by norm_num),u,l,s,d,marked_edge_second_zero h,hz]
  norm_num
  ring


set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_7_5_2_2_2
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [7,5,2,2,2] + 287868 / 11 * residual [11,4] - 36680 / 27 * residual [10,4,2] -
      2093 / 18 * residual [10,3,3] - 21 * residual [9,4,3] - 7 / 18 * residual [7,6,3] - 7 /
      18 * residual [7,5,4] - 110852 / 11 * residual [10,5] + 10969 / 12 * residual [9,5,2] +
      868 / 39 * residual [9,4,2,2] + 14 * residual [9,3,3,2] - 504 / 13 * residual [8,5,2,2] +
      2 / 3 * residual [8,4,2,2,2] = 0 := by
  obtain ⟨_,v0_1,v0_2,_,_,_,v0_6,v0_7,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,v1_2,v1_3,_,_,_,_,_,_,_,_,_,_⟩ := wide_discrepancies P
  obtain ⟨v2_0,_,_,_,_,_,_,_,_,_,v2_10,_⟩ := long_discrepancies P
  rw [← v2_0, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1, ← v0_11, ← v0_7, ← v1_1, ←
      v1_2, ← v1_3, ← v2_10]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    1554409993 / 622702080 * marked_eq43 h4 (-1) + 147406771 / 9729720 * marked_eq43 h4 0 +
      12186877 / 2021760 * marked_eq44 h4 (-1) - 12792017 / 336960 * marked_eq44 h4 0 + 2396557
      / 1010880 * marked_eq44 h4 2 + 43057 / 11232 * marked_eq45 h4 (-1) - 7769 / 5616 *
      marked_eq45 h4 2 - 13 / 12 * marked_eq46 h4 (-1) + 510611 / 311040 * marked_eq53 h5 (-1)
      - 86485 / 15552 * marked_eq53 h5 0 + 10483 / 77760 * marked_eq54 h5 (-1) - 4745 / 2592 *
      marked_eq54 h5 0 + 19141 / 38880 * marked_eq54 h5 2 - 29 / 30 * marked_eq55 h5 (-1) +
      1801 / 12960 * marked_eq55 h5 (-2) + 983 / 240 * marked_eq55 h5 0 + 11 / 96 * marked_eq55
      h5 2 + 91 / 360 * marked_eq56 h5 (-1) - 91 / 2700 * marked_eq56 h5 (-2) - 91 / 90 *
      marked_eq56 h5 0 + 91 / 180 * marked_eq56 h5 2 - 91 / 1800 * marked_eq56 h5 3 +
      541692665831 / 69742632960 * row410 P - 846833173 / 223534080 * row411 P - 26370173 /
      4043520 * row412 P + 295111 / 37440 * row413 P - 5 / 12 * row414 P + 1383278185 /
      79252992 * row420 P - 1470527 / 44928 * row421 P + 1161613 / 56160 * row422 P + 1 / 6 *
      row423 P - 83893657 / 1347840 * row430 P + 358031 / 12480 * row431 P - 5 / 12 * row432 P
      + 58051 / 1560 * row440 P - 13 / 3 * row441 P + 2395847 / 2138400 * row510 P - 138997 /
      124416 * row511 P - 80821 / 51840 * row512 P - 146 / 135 * row513 P - 1469 / 540 * row514
      P + 457763 / 518400 * row520 P - 64327 / 25920 * row521 P + 503 / 540 * row522 P - 2707 /
      540 * row523 P - 73969 / 17280 * row530 P + 407 / 90 * row531 P - 619 / 90 * row532 P +
      2207 / 270 * row540 P - 449 / 54 * row541 P - 1007 / 108 * row550 P

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_5_4_4_3_2
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [5,4,4,3,2] - 115286936 / 1485 * residual [11,4] + 322552 / 81 * residual [10,4,2]
      - 2184611 / 1620 * residual [10,3,3] - 317339 / 90 * residual [9,4,3] + 9392 / 81 *
      residual [7,6,3] - 119953 / 810 * residual [7,5,4] - 172028 / 45 * residual [10,5] -
      11527 / 60 * residual [9,5,2] - 20768 / 585 * residual [9,4,2,2] + 44788 / 585 * residual
      [9,3,3,2] + 3092 / 585 * residual [8,5,2,2] + 54056 / 585 * residual [8,4,3,2] + 2038 /
      65 * residual [8,3,3,3] - 12962 / 585 * residual [7,4,4,2] + 1998 / 65 * residual
      [6,5,3,3] + 1966 / 195 * residual [6,4,4,3] - 4 / 3 * residual [8,4,2,2,2] - 7 * residual
      [8,3,3,2,2] - residual [7,4,3,2,2] = 0 := by
  obtain ⟨_,v0_1,v0_2,_,_,_,v0_6,v0_7,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,v1_2,v1_3,v1_4,v1_5,_,_,v1_8,_,_,v1_11,v1_12,_⟩ := wide_discrepancies P
  obtain ⟨_,_,_,v2_3,_,_,_,v2_7,_,v2_9,v2_10,_⟩ := long_discrepancies P
  rw [← v2_3, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1, ← v0_11, ← v0_7, ← v1_1, ←
      v1_2, ← v1_3, ← v1_4, ← v1_5, ← v1_8, ← v1_11, ← v1_12, ← v2_10, ← v2_9, ← v2_7]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    -3051364201181 / 18681062400 * marked_eq43 h4 (-1) - 10753874707 / 31135104 * marked_eq43
      h4 0 - 4353505861 / 20217600 * marked_eq44 h4 (-1) - 2998308317 / 10108800 * marked_eq44
      h4 0 - 9194939 / 259200 * marked_eq44 h4 2 - 3007763 / 25920 * marked_eq45 h4 (-1) +
      1291393 / 168480 * marked_eq45 h4 2 - 88 / 3 * marked_eq46 h4 (-1) - 1042302091 /
      97977600 * marked_eq53 h5 (-1) - 103078967 / 2449440 * marked_eq53 h5 0 - 915139 / 108864
      * marked_eq54 h5 (-1) - 114324157 / 680400 * marked_eq54 h5 0 - 514103 / 75600 *
      marked_eq54 h5 2 - 5068339 / 226800 * marked_eq55 h5 (-1) + 625139 / 226800 * marked_eq55
      h5 (-2) - 2292733 / 37800 * marked_eq55 h5 0 - 526517 / 226800 * marked_eq55 h5 2 + 434 /
      45 * marked_eq56 h5 (-1) - 5159 / 5400 * marked_eq56 h5 (-2) - 8099 / 180 * marked_eq56
      h5 0 + 959 / 360 * marked_eq56 h5 2 - 371 / 900 * marked_eq56 h5 3 - 625548642243419 /
      2092278988800 * row410 P + 46897547319229 / 156920924160 * row411 P - 14754216077 /
      121305600 * row412 P + 94407083 / 1123200 * row413 P - 38 * row414 P - 64414556369803 /
      392302310400 * row420 P + 1107809861 / 4665600 * row421 P - 25081757 / 561600 * row422 P
      - 23 * row423 P + 2100312541 / 13478400 * row430 P - 33226357 / 374400 * row431 P - 1 / 3
      * row432 P + 271237 / 2700 * row440 P - 118 / 3 * row441 P - 167417593411 / 7185024000 *
      row510 P + 678221477 / 326592000 * row511 P + 216918677 / 9797760 * row512 P + 4340153 /
      453600 * row513 P - 4171 / 1080 * row514 P - 36365478119 / 489888000 * row520 P +
      1022000923 / 24494400 * row521 P + 130213 / 6480 * row522 P - 647 / 270 * row523 P -
      189789163 / 3265920 * row530 P + 5965597 / 151200 * row531 P - 1777 / 360 * row532 P +
      2839139 / 113400 * row540 P - 562 / 27 * row541 P - 9799 / 216 * row550 P

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_5_4_3_3_3
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [5,4,3,3,3] - 23368240 / 99 * residual [11,4] + 60452 / 3 * residual [10,4,2] +
      418915 / 54 * residual [10,3,3] - 19649 / 3 * residual [9,4,3] + 5852 / 27 * residual
      [7,6,3] - 1309 / 27 * residual [7,5,4] - 185864 / 33 * residual [10,5] + 217 / 6 *
      residual [9,5,2] - 15428 / 39 * residual [9,4,2,2] - 1204 / 39 * residual [9,3,3,2] + 532
      / 39 * residual [8,5,2,2] + 17248 / 39 * residual [8,4,3,2] + 1848 / 13 * residual
      [8,3,3,3] - 868 / 39 * residual [7,4,4,2] + 756 / 13 * residual [6,5,3,3] + 476 / 13 *
      residual [6,4,4,3] + 4 / 3 * residual [8,4,2,2,2] - 12 * residual [8,3,3,2,2] - 6 *
      residual [7,4,3,2,2] = 0 := by
  obtain ⟨_,v0_1,v0_2,_,_,_,v0_6,v0_7,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,v1_2,v1_3,v1_4,v1_5,_,_,v1_8,_,_,v1_11,v1_12,_⟩ := wide_discrepancies P
  obtain ⟨_,_,_,_,v2_4,_,_,v2_7,_,v2_9,v2_10,_⟩ := long_discrepancies P
  rw [← v2_4, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1, ← v0_11, ← v0_7, ← v1_1, ←
      v1_2, ← v1_3, ← v1_4, ← v1_5, ← v1_8, ← v1_11, ← v1_12, ← v2_10, ← v2_9, ← v2_7]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    -11825473291 / 69189120 * marked_eq43 h4 (-1) - 12945354827 / 77837760 * marked_eq43 h4 0 -
      283425169 / 2021760 * marked_eq44 h4 (-1) - 59005379 / 37440 * marked_eq44 h4 0 -
      91057489 / 1010880 * marked_eq44 h4 2 + 145325 / 3744 * marked_eq45 h4 (-1) - 40879 /
      1872 * marked_eq45 h4 2 - 107 / 3 * marked_eq46 h4 (-1) - 4314233 / 93312 * marked_eq53
      h5 (-1) + 776159 / 14580 * marked_eq53 h5 0 - 340979 / 38880 * marked_eq54 h5 (-1) - 742
      / 3 * marked_eq54 h5 0 - 128291 / 4860 * marked_eq54 h5 2 - 51427 / 1080 * marked_eq55 h5
      (-1) + 22763 / 3240 * marked_eq55 h5 (-2) - 5897 / 36 * marked_eq55 h5 0 - 15539 / 1080 *
      marked_eq55 h5 2 - 1883 / 45 * marked_eq56 h5 (-1) + 9499 / 2700 * marked_eq56 h5 (-2) -
      4781 / 90 * marked_eq56 h5 0 - 2779 / 180 * marked_eq56 h5 2 + 931 / 450 * marked_eq56 h5
      3 - 8041633326277 / 69742632960 * row410 P + 569395746767 / 26153487360 * row411 P +
      63381235 / 269568 * row412 P + 8735053 / 37440 * row413 P - 53 * row414 P - 5037178674037
      / 13076743680 * row420 P + 669064079 / 2021760 * row421 P + 24309059 / 56160 * row422 P -
      35 * row423 P - 86808407 / 1347840 * row430 P + 1399231 / 4160 * row431 P + 5 / 3 *
      row432 P + 1914079 / 4680 * row440 P - 262 / 3 * row441 P - 242066867 / 6842880 * row510
      P + 117367 / 1555200 * row511 P + 4014971 / 46656 * row512 P + 36161 / 432 * row513 P +
      16181 / 540 * row514 P - 290154533 / 2332800 * row520 P + 1969865 / 23328 * row521 P +
      132991 / 1080 * row522 P + 9277 / 135 * row523 P - 5176049 / 77760 * row530 P + 1909 / 16
      * row531 P + 15887 / 180 * row532 P + 14347 / 540 * row540 P + 3337 / 27 * row541 P +
      15845 / 108 * row550 P

set_option maxHeartbeats 18000000 in
-- Combine the actual boundary discrepancies with the two characteristic identities.
set_option maxRecDepth 8192 in
theorem marked_4_3_3_3_3_3
    (hp : Cubic.FourFour)
    (h4 : ∀ i : ℕ, mixedGap P 4 (1 :: List.replicate i 0) ((3*4-3)+i) = 0)
    (h5 : ∀ i : ℕ, mixedGap P 5 (1 :: List.replicate i 0) ((3*5-3)+i) = 0) :
    residual [4,3,3,3,3,3] - 9648400 / 33 * residual [11,4] + 56800 / 9 * residual [10,4,2] -
      70075 / 9 * residual [10,3,3] - 12400 * residual [9,4,3] - 5200 / 9 * residual [7,6,3] -
      13450 / 9 * residual [7,5,4] - 19600 * residual [10,5] - 750 * residual [9,5,2] - 2500 /
      13 * residual [9,4,2,2] - 8500 / 13 * residual [9,3,3,2] - 500 / 13 * residual [8,5,2,2]
      - 2000 / 13 * residual [8,4,3,2] - 300 / 13 * residual [8,3,3,3] - 1000 / 13 * residual
      [7,4,4,2] + 600 / 13 * residual [6,4,4,3] = 0 := by
  obtain ⟨_,v0_1,v0_2,_,_,_,v0_6,v0_7,_,v0_9,v0_10,v0_11,_,v0_13,_,_⟩ := short_residuals P
  obtain ⟨_,v1_1,v1_2,v1_3,v1_4,v1_5,_,_,v1_8,_,_,_,v1_12,_⟩ := wide_discrepancies P
  have v3_0 := marked_six_reading hp
  rw [← v3_0, ← v0_13, ← v0_10, ← v0_9, ← v0_6, ← v0_2, ← v0_1, ← v0_11, ← v0_7, ← v1_1, ←
      v1_2, ← v1_3, ← v1_4, ← v1_5, ← v1_8, ← v1_12]
  have hc (d : List ℤ) : defect P 3 d = 0 :=
    sub_eq_zero.mpr ((Cubic.agreement_iff_pivot P).mpr hp d)
  simp only [hc]
  linear_combination
    -25768833929 / 20756736 * marked_eq43 h4 (-1) - 466018057 / 288288 * marked_eq43 h4 0 -
      4468805 / 22464 * marked_eq44 h4 (-1) - 108890645 / 11232 * marked_eq44 h4 0 - 703225 /
      864 * marked_eq44 h4 2 + 3691325 / 1872 * marked_eq45 h4 (-1) - 310405 / 936 *
      marked_eq45 h4 2 + 300 * marked_eq46 h4 (-1) - 14703425 / 54432 * marked_eq53 h5 (-1) +
      668620 / 1701 * marked_eq53 h5 0 - 5510 / 63 * marked_eq54 h5 (-1) - 148345 / 189 *
      marked_eq54 h5 0 - 78695 / 378 * marked_eq54 h5 2 - 55175 / 126 * marked_eq55 h5 (-1) +
      31475 / 504 * marked_eq55 h5 (-2) - 26675 / 84 * marked_eq55 h5 0 - 67825 / 504 *
      marked_eq55 h5 2 - 450 * marked_eq56 h5 (-1) + 45 * marked_eq56 h5 (-2) - 5700 *
      marked_eq56 h5 0 - 225 * marked_eq56 h5 2 + 30 * marked_eq56 h5 3 - 2969516929103 /
      2324754432 * row410 P - 396511079995 / 871782912 * row411 P + 496174843 / 134784 * row412
      P + 1388975 / 1248 * row413 P + 330 * row414 P - 2503517771155 / 435891456 * row420 P +
      261098873 / 67392 * row421 P + 1001785 / 208 * row422 P - 60 * row423 P + 120 * row424 P
      + 976901 / 14976 * row430 P + 1643375 / 416 * row431 P + 615 * row432 P - 720 * row433 P
      + 548605 / 156 * row440 P - 2655 * row441 P - 2342423 / 12474 * row510 P - 187591 / 5184
      * row511 P + 8144965 / 13608 * row512 P + 364025 / 504 * row513 P + 450 * row514 P -
      44537261 / 54432 * row520 P + 9803945 / 13608 * row521 P + 34925 / 36 * row522 P + 900 *
      row523 P - 122555 / 1134 * row530 P + 153625 / 168 * row531 P + 1350 * row532 P - 9325 /
      126 * row540 P + 1800 * row541 P + 2250 * row550 P - 900 * row551 P + 5400 * row560 P

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
