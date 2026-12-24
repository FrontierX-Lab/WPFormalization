import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticMixedSides

/-! Measured genus-three factors on the seven longer rows. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Nine

variable (P : PsiTheory)

private theorem value3_5_2_2 : P.psi 3 [5,2,2] = 17 / 5760 := by
  rw [P.symmetry 3 _ [2,2,5] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.2.2.1

private theorem value3_6_2 : P.psi 3 [6,2] = 77 / 414720 := by
  rw [P.symmetry 3 _ [2,6] (by decide)]
  exact (OnePointTop.three_primitives P).2.1

private theorem value3_6_2_1 : P.psi 3 [6,2,1] = 77 / 69120 := by
  rw [P.symmetry 3 _ [1,6,2] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_6_2 P]

private theorem value3_6_1_2 : P.psi 3 [6,1,2] = 77 / 69120 :=
  (P.symmetry 3 _ [6,2,1] (by decide)).trans (value3_6_2_1 P)

private theorem value3_6_2_2_0 : P.psi 3 [6,2,2,0] = 179 / 34560 := by
  rw [P.symmetry 3 _ [0,6,2,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_5_2_2 P,value3_6_1_2 P,value3_6_2_1 P]

private theorem value3_7 : P.psi 3 [7] = 1 / 82944 := by
  have h := WP.one_point P 3 (by decide)
  norm_num [pure,Nat.factorial] at h
  exact h

private theorem value3_7_1 : P.psi 3 [7,1] = 5 / 82944 := by
  rw [P.symmetry 3 _ [1,7] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_7 P]

private theorem value3_7_1_1 : P.psi 3 [7,1,1] = 5 / 13824 := by
  rw [P.symmetry 3 _ [1,7,1] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_7_1 P]

private theorem value3_7_2_0 : P.psi 3 [7,2,0] = 17 / 69120 := by
  rw [P.symmetry 3 _ [0,7,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_6_2 P,value3_7_1 P]

private theorem value3_7_2_1_0 : P.psi 3 [7,2,1,0] = 119 / 69120 := by
  rw [P.symmetry 3 _ [0,7,2,1] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_6_2_1 P,value3_7_1_1 P,value3_7_2_0 P]

private theorem value3_7_1_2_0 : P.psi 3 [7,1,2,0] = 119 / 69120 :=
  (P.symmetry 3 _ [7,2,1,0] (by decide)).trans (value3_7_2_1_0 P)

private theorem value3_7_2_2_n1 : P.psi 3 [7,2,2,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_7_2_2_0_0 : P.psi 3 [7,2,2,0,0] = 149 / 17280 := by
  rw [P.symmetry 3 _ [0,7,2,2,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,
    value3_6_2_2_0 P,value3_7_1_2_0 P,value3_7_2_1_0 P,value3_7_2_2_n1 P]

private theorem value3_0_0_7_2_2 : P.psi 3 [0,0,7,2,2] = 149 / 17280 :=
  (P.symmetry 3 _ [7,2,2,0,0] (by decide)).trans (value3_7_2_2_0_0 P)

private theorem value3_4_3_2 : P.psi 3 [4,3,2] = 1121 / 241920 := by
  rw [P.symmetry 3 _ [2,3,4] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.2.2.2.1

private theorem value3_3_4_2 : P.psi 3 [3,4,2] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_4_4 : P.psi 3 [4,4] = 607 / 1451520 := by
  exact (OnePointTop.three_primitives P).2.2.2.1

private theorem value3_4_4_1 : P.psi 3 [4,4,1] = 607 / 241920 := by
  rw [P.symmetry 3 _ [1,4,4] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_4_4 P]

private theorem value3_4_4_2_0 : P.psi 3 [4,4,2,0] = 407 / 34560 := by
  rw [P.symmetry 3 _ [0,4,4,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_3_4_2 P,value3_4_3_2 P,value3_4_4_1 P]

private theorem value3_5_3 : P.psi 3 [5,3] = 503 / 1451520 := by
  rw [P.symmetry 3 _ [3,5] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.1

private theorem value3_5_3_1 : P.psi 3 [5,3,1] = 503 / 241920 := by
  rw [P.symmetry 3 _ [1,5,3] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_5_3 P]

private theorem value3_5_3_2_0 : P.psi 3 [5,3,2,0] = 167 / 17280 := by
  rw [P.symmetry 3 _ [0,5,3,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_4_3_2 P,value3_5_2_2 P,value3_5_3_1 P]

private theorem value3_5_4_0 : P.psi 3 [5,4,0] = 37 / 48384 := by
  rw [P.symmetry 3 _ [0,5,4] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_4_4 P,value3_5_3 P]

private theorem value3_5_4_1_0 : P.psi 3 [5,4,1,0] = 37 / 6912 := by
  rw [P.symmetry 3 _ [0,5,4,1] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_4_4_1 P,value3_5_3_1 P,value3_5_4_0 P]

private theorem value3_5_4_2_n1 : P.psi 3 [5,4,2,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_5_4_2_0_0 : P.psi 3 [5,4,2,0,0] = 463 / 17280 := by
  rw [P.symmetry 3 _ [0,5,4,2,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,
    value3_4_4_2_0 P,value3_5_3_2_0 P,value3_5_4_1_0 P,value3_5_4_2_n1 P]

private theorem value3_0_0_5_4_2 : P.psi 3 [0,0,5,4,2] = 463 / 17280 :=
  (P.symmetry 3 _ [5,4,2,0,0] (by decide)).trans (value3_5_4_2_0_0 P)

private theorem value3_6_3_0 : P.psi 3 [6,3,0] = 103 / 193536 := by
  rw [P.symmetry 3 _ [0,6,3] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_5_3 P,value3_6_2 P]

private theorem value3_6_4_n1 : P.psi 3 [6,4,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_6_4_0_0 : P.psi 3 [6,4,0,0] = 251 / 193536 := by
  rw [P.symmetry 3 _ [0,6,4,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_5_4_0 P,value3_6_3_0 P,value3_6_4_n1 P]

private theorem value3_0_0_6_4 : P.psi 3 [0,0,6,4] = 251 / 193536 :=
  (P.symmetry 3 _ [6,4,0,0] (by decide)).trans (value3_6_4_0_0 P)

private theorem value3_3_3_3 : P.psi 3 [3,3,3] = 583 / 96768 := by
  exact (OnePointTop.three_primitives P).2.2.2.2.2.2.1

private theorem value3_4_2_3 : P.psi 3 [4,2,3] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_4_3_3_0 : P.psi 3 [4,3,3,0] = 1057 / 69120 := by
  rw [P.symmetry 3 _ [0,4,3,3] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_3_3_3 P,value3_4_2_3 P,value3_4_3_2 P]

private theorem value3_5_2_3_0 : P.psi 3 [5,2,3,0] = 167 / 17280 :=
  (P.symmetry 3 _ [5,3,2,0] (by decide)).trans (value3_5_3_2_0 P)

private theorem value3_5_3_3_n1 : P.psi 3 [5,3,3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_5_3_3_0_0 : P.psi 3 [5,3,3,0,0] = 2393 / 69120 := by
  rw [P.symmetry 3 _ [0,5,3,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,
    value3_4_3_3_0 P,value3_5_2_3_0 P,value3_5_3_2_0 P,value3_5_3_3_n1 P]

private theorem value3_0_0_5_3_3 : P.psi 3 [0,0,5,3,3] = 2393 / 69120 :=
  (P.symmetry 3 _ [5,3,3,0,0] (by decide)).trans (value3_5_3_3_0_0 P)

private theorem value3_3_4_3_0 : P.psi 3 [3,4,3,0] = 1057 / 69120 :=
  (P.symmetry 3 _ [4,3,3,0] (by decide)).trans (value3_4_3_3_0 P)

private theorem value3_4_4_3_n1 : P.psi 3 [4,4,3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_4_4_3_0_0 : P.psi 3 [4,4,3,0,0] = 61 / 1440 := by
  rw [P.symmetry 3 _ [0,4,4,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,
    value3_3_4_3_0 P,value3_4_3_3_0 P,value3_4_4_2_0 P,value3_4_4_3_n1 P]

private theorem value3_0_0_4_4_3 : P.psi 3 [0,0,4,4,3] = 61 / 1440 :=
  (P.symmetry 3 _ [4,4,3,0,0] (by decide)).trans (value3_4_4_3_0_0 P)

private theorem value3_3_3_2_2 : P.psi 3 [3,3,2,2] = 205 / 3456 := by
  rw [P.symmetry 3 _ [2,2,3,3] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.2.2.2.2.2.2.1

private theorem value3_2_3_3_2 : P.psi 3 [2,3,3,2] = 205 / 3456 :=
  (P.symmetry 3 _ [3,3,2,2] (by decide)).trans (value3_3_3_2_2 P)

private theorem value3_3_2_3_2 : P.psi 3 [3,2,3,2] = 205 / 3456 :=
  (P.symmetry 3 _ [3,3,2,2] (by decide)).trans (value3_3_3_2_2 P)

private theorem value3_3_3_3_1 : P.psi 3 [3,3,3,1] = 583 / 13824 := by
  rw [P.symmetry 3 _ [1,3,3,3] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_3_3_3 P]

private theorem value3_3_3_3_2_0 : P.psi 3 [3,3,3,2,0] = 3043 / 13824 := by
  rw [P.symmetry 3 _ [0,3,3,3,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,
    value3_2_3_3_2 P,value3_3_2_3_2 P,value3_3_3_2_2 P,value3_3_3_3_1 P]

private theorem value3_2_3_3_3_0 : P.psi 3 [2,3,3,3,0] = 3043 / 13824 :=
  (P.symmetry 3 _ [3,3,3,2,0] (by decide)).trans (value3_3_3_3_2_0 P)

private theorem value3_3_2_3_3_0 : P.psi 3 [3,2,3,3,0] = 3043 / 13824 :=
  (P.symmetry 3 _ [3,3,3,2,0] (by decide)).trans (value3_3_3_3_2_0 P)

private theorem value3_3_3_2_3_0 : P.psi 3 [3,3,2,3,0] = 3043 / 13824 :=
  (P.symmetry 3 _ [3,3,3,2,0] (by decide)).trans (value3_3_3_3_2_0 P)

private theorem value3_3_3_3_3_n1 : P.psi 3 [3,3,3,3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_3_3_3_3_0_0 : P.psi 3 [3,3,3,3,0,0] = 3043 / 3456 := by
  rw [P.symmetry 3 _ [0,3,3,3,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,
    value3_2_3_3_3_0 P,value3_3_2_3_3_0 P,value3_3_3_2_3_0 P,value3_3_3_3_2_0 P,value3_3_3_3_3_n1 P]

private theorem value3_0_0_3_3_3_3 : P.psi 3 [0,0,3,3,3,3] = 3043 / 3456 :=
  (P.symmetry 3 _ [3,3,3,3,0,0] (by decide)).trans (value3_3_3_3_3_0_0 P)

set_option maxHeartbeats 1300000 in
-- Use the same measured cubic discrepancy for every factor.
theorem cubic_sides :
    geometricPsi 3 [0,0,7,2,2] - 1152 * cut geometricPsi 5 [7,6,3] 2 = 7591 / 967680 ∧
    geometricPsi 3 [0,0,5,4,2] + 35712 * cut geometricPsi 5 [7,6,3] 2 = 49271 / 967680 ∧
    geometricPsi 3 [0,0,6,4] + 1152 * cut geometricPsi 5 [7,6,3] 2 = 251 / 120960 ∧
    geometricPsi 3 [0,0,5,3,3] - 13824 * cut geometricPsi 5 [7,6,3] 2 = 12233 / 483840 ∧
    geometricPsi 3 [0,0,4,4,3] + 20736 * cut geometricPsi 5 [7,6,3] 2 = 9091 / 161280 ∧
    geometricPsi 3 [0,0,3,3,3,3] - 193536 * cut geometricPsi 5 [7,6,3] 2 = 3239 / 4320 := by
  let T := topologicalPsiTheory
  have e := (defect_eq T).trans Sixteen.residual_cut
  obtain ⟨_,_,a,_,b,c,d,f,_,_,_,k,_⟩ := cubic_double T
  rw [e] at a b c d f k
  unfold defect at a b c d f k
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [value3_0_0_7_2_2 T] at a
    linear_combination a
  · rw [value3_0_0_5_4_2 T] at b
    linear_combination b
  · rw [value3_0_0_6_4 T] at c
    linear_combination c
  · rw [value3_0_0_5_3_3 T] at d
    linear_combination d
  · rw [value3_0_0_4_4_3 T] at f
    linear_combination f
  · rw [value3_0_0_3_3_3_3 T] at k
    linear_combination k

end Nine

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
