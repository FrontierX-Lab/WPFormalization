import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeedQuad

/-! Genus-four string sums from the mixed rows of the fifth genus. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_5_3_2_2_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [5,3,2,2,2] +
      defect P 4 [6,2,2,2,2] +
      30 * defect P 4 [6,3,2,2] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,_,t11,_,t13,_,t15⟩ := short_five P h
  obtain ⟨w0,w1,w2,w3,w4,w5,_,w7,w8,w9,_,w11,w12,_⟩ := wide_discrepancies P
  obtain ⟨rw0,rw1,rw2,rw3,rw4,rw5,_,rw7,rw8,rw9,_,rw11,rw12,_⟩ := four_mixed h
  rw [rw0] at w0
  rw [rw1] at w1
  rw [rw2] at w2
  rw [rw3] at w3
  rw [rw4] at w4
  rw [rw5] at w5
  rw [rw7] at w7
  rw [rw8] at w8
  rw [rw9] at w9
  rw [rw11] at w11
  rw [rw12] at w12
  obtain ⟨_,_,_,_,x4,x5,_,_,_,_,_,_⟩ := long_discrepancies P
  obtain ⟨_,_,_,_,rx4,rx5,_,_,_,_,_,_⟩ := five_mixed h
  rw [rx4] at x4
  rw [rx5] at x5
  have y0 := six_mixed P h
  linear_combination (norm := (simp only [a,b]; ring1))
    2139488298213 / 45760 * a +
    11302963324117 / 2882880 * b +
    3513 / 65 * read_6_3_2_2 P h +
    46253 / 520 * read_6_3_3 P h +
    3319091227 / 720720 * read_7_4 P h +
    49468224457 / 1441440 * read_8_3 P h +
    785683061 / 2620800 * row421 P +
    19879 / 2600 * row422 P +
    19221 / 2600 * row431 P +
    504 / 5 * row433 P +
    1726 / 5 * row441 P +
    19162807 / 940800 * row511 P +
    39 / 20 * row513 P +
    108083 / 3360 * row521 P +
    39 / 10 * row522 P +
    47 / 20 * row531 P +
    126 * row551 P +
    113751 / 112 * t0 +
    351053 / 56 * t1 +
    1094976 / 77 * t11 +
    38372319 / 77 * t13 +
    172537065 / 77 * t15 +
    115809 / 14 * t2 +
    61045 / 56 * t3 +
    380061 / 56 * t4 +
    2934 / 7 * t5 +
    246267 / 8 * t6 +
    34803 / 8 * t7 +
    266769 / 77 * t8 +
    92991 / 2 * t9 +
    1008 * w0 +
    504 / 13 * w11 +
    252 / 13 * w12 +
    756 / 13 * w3 +
    2016 / 13 * w4 +
    882 / 13 * w5 +
    7 / 50 * y0 +
    18759553 / 6988800 * z +
    192329 / 21504 * z₃ -
    153 / 8 * read_5_3_3_2 P h -
    103 / 52 * read_5_4_3 P h -
    28443 / 260 * read_6_4_2 P h -
    7861 / 5 * read_7_3_2 P h -
    222359393 / 873600 * row412 P -
    163 / 100 * row413 P -
    7 / 10 * row414 P -
    1692320812361 / 691891200 * row420 P -
    13 / 5 * row423 P -
    84 / 5 * row424 P -
    117144809 / 174720 * row430 P -
    333 / 5 * row432 P -
    9787 / 100 * row440 P -
    790910371 / 10348800 * row510 P -
    13 / 60 * row512 P -
    84720553 / 470400 * row520 P -
    278199 / 1120 * row530 P -
    31 / 5 * row540 P -
    756 * row560 P -
    2772 / 13 * w1 -
    5166 / 13 * w2 -
    756 / 13 * w7 -
    420 / 13 * w8 -
    504 / 13 * w9 -
    3 * x4 -
    9 / 4 * x5

theorem value_read_5_3_2_2_2 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,6,3,2,2,2] = 0 := by
  have lower : defect P 4 [0,6,3,2,2,2] =
      defect P 4 [5,3,2,2,2] +
      defect P 4 [6,2,2,2,2] +
      30 * defect P 4 [6,3,2,2] := by
    rw [descend]
    norm_num [Finset.sum_range_succ,
      defect_perm P 4 [6,3,1,2,2] [6,3,2,2,1] (by decide),
      last_one P [6,3,2,2] [6,3,2,2,1] (by decide),
      defect_perm P 4 [6,3,2,1,2] [6,3,2,2,1] (by decide)]
    ring
  rw [lower]
  exact read_5_3_2_2_2 P h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
