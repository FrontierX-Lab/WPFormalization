import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSixMixed

/-! Genus-four string sums from the mixed rows of the fifth genus. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

theorem descend (P : PsiTheory) (d : List ℤ) :
    defect P 4 (0 :: d) =
      ∑ i ∈ Finset.range d.length, defect P 4 (d.set i (d[i]! - 1)) := by
  have hs : WP.Stable 4 d.length := by unfold WP.Stable; omega
  simp only [defect,geometricPsi_string 4 d hs,P.string 4 d hs,Finset.sum_sub_distrib]

theorem last_one (P : PsiTheory) (d e : List ℤ) (he : e.Perm (1 :: d)) :
    defect P 4 e = (6 + (d.length : ℝ)) * defect P 4 d := by
  have hs : WP.Stable 4 d.length := by unfold WP.Stable; omega
  rw [defect_perm P 4 _ _ he,defect,geometricPsi_dilaton 4 d hs,P.dilaton 4 d hs,defect]
  push_cast
  ring

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_8_3 (P : PsiTheory) (h : Seed) :
    defect P 4 [8,3] +
      defect P 4 [9,2] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,_,t15⟩ := short_five P h
  linear_combination (norm := (simp only [a,b]; ring1))
    1243 / 29394 * row412 P +
    4853761 / 21163680 * row420 P +
    671 / 58788 * row421 P +
    389273 / 111109320 * row510 P +
    1837 / 1028790 * row512 P +
    14597 / 55554660 * row520 P +
    2035264 / 24495 * t13 +
    322912 / 4899 * t15 +
    8976 / 355 * t8 -
    772214479 / 146970 * a -
    751075 / 1278 * b -
    605 / 29394 * row430 P -
    2366573 / 555546600 * row511 P -
    319 / 44730 * row521 P -
    8371 / 514395 * row530 P -
    154 / 4899 * t0 -
    308 / 1633 * t1 -
    97240 / 14697 * t10 -
    86064 / 8165 * t11 -
    44088 / 1633 * t12 -
    1232 / 4899 * t2 -
    308 / 14697 * t3 -
    308 / 1633 * t4 -
    3784 / 1633 * t5 -
    15092 / 14697 * t6 -
    2200 / 1633 * t7 -
    17248 / 14697 * t9 -
    77 / 1410912 * z -
    385 / 1410912 * z₃

theorem value_read_8_3 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,9,3] = 0 := by
  have lower : defect P 4 [0,9,3] =
      defect P 4 [8,3] +
      defect P 4 [9,2] := by
    rw [descend]
    norm_num [Finset.sum_range_succ]
  rw [lower]
  exact read_8_3 P h

set_option maxHeartbeats 22000000 in
-- Elimination in the two measured kernels and the actual split equations.
set_option maxRecDepth 16384 in
theorem read_7_4 (P : PsiTheory) (h : Seed) :
    defect P 4 [7,4] +
      defect P 4 [8,3] = 0 := by
  have a : defect P 4 [10] = 0 := sub_eq_zero.mpr (single P 4 (by decide))
  have b : defect P 4 [9,2] = 0 := sub_eq_zero.mpr
    (narrow_agree P 4 _ (narrow_twos 9 1 (.inr (by decide))))
  have z : defect P 3 [4,4] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  have z₃ : defect P 3 [5,3] = 0 := sub_eq_zero.mpr (through_three P h 3 (by decide) _)
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,_,t13,_,t15⟩ := short_five P h
  linear_combination (norm := (simp only [a,b]; ring1))
    55 / 1336 * row412 P +
    433345 / 865728 * row420 P +
    2035 / 12024 * row430 P +
    387553 / 22725360 * row510 P +
    504757 / 11362680 * row520 P +
    209 / 3006 * row530 P +
    8624 / 1503 * t10 +
    1248 / 167 * t11 +
    176 / 167 * t5 -
    54598621 / 6012 * a -
    4245859 / 6012 * b -
    1755 / 334 * read_8_3 P h -
    1045 / 12024 * row421 P -
    60731 / 22725360 * row511 P -
    11 / 3006 * row521 P -
    121 / 501 * t0 -
    242 / 167 * t1 -
    98608 / 501 * t13 -
    199760 / 501 * t15 -
    968 / 501 * t2 -
    242 / 1503 * t3 -
    242 / 167 * t4 -
    11858 / 1503 * t6 -
    154 / 167 * t7 -
    2256 / 167 * t8 -
    13552 / 1503 * t9 -
    121 / 288576 * z -
    605 / 288576 * z₃

theorem value_read_7_4 (P : PsiTheory) (h : Seed) :
    defect P 4 [0,8,4] = 0 := by
  have lower : defect P 4 [0,8,4] =
      defect P 4 [7,4] +
      defect P 4 [8,3] := by
    rw [descend]
    norm_num [Finset.sum_range_succ]
  rw [lower]
  exact read_7_4 P h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
