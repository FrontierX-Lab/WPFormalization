import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortBoundary

/-! Numerical genus-four and genus-five short boundary values by integrated KdV. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal
open WP.Analysis.DifferentialPolynomials

namespace Sixteen

variable (P : PsiTheory)

private theorem value4_10 : P.psi 4 [10] = 1 / 7962624 := by
  have h := WP.one_point P 4 (by decide)
  norm_num [pure,Nat.factorial] at h
  exact h

private theorem value4_10_1 : P.psi 4 [10,1] = 7 / 7962624 := by
  rw [P.symmetry 4 _ [1,10] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value4_10 P]

private theorem value3_6_2 : P.psi 3 [6,2] = 77 / 414720 := by
  rw [P.symmetry 3 _ [2,6] (by decide)]
  exact (OnePointTop.three_primitives P).2.1

private theorem value3_7 : P.psi 3 [7] = 1 / 82944 := by
  have h := WP.one_point P 3 (by decide)
  norm_num [pure,Nat.factorial] at h
  exact h

private theorem value3_7_1 : P.psi 3 [7,1] = 5 / 82944 := by
  rw [P.symmetry 3 _ [1,7] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_7 P]

private theorem value3_8_0 : P.psi 3 [8,0] = 1 / 82944 := by
  rw [P.symmetry 3 _ [0,8] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_7 P]

private theorem value3_9_n1 : P.psi 3 [9,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_10_n2 : P.psi 3 [10,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_9_2 : P.psi 4 [9,2] = 149 / 39813120 := by
  have h := numerical_boundary P 4 (by decide) [10,2] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_pair P 3 (by decide)] at h
  norm_num [pair,side,Finset.sum_range_succ] at h
  norm_num [value4_10_1 P, value3_6_2 P, value3_7_1 P, value3_8_0 P, value3_9_n1 P, value3_10_n2
    P] at h
  linarith only [h]

private theorem value3_5_3 : P.psi 3 [5,3] = 503 / 1451520 := by
  rw [P.symmetry 3 _ [3,5] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.1

private theorem value1_1 : P.psi 1 [1] = 1 / 24 := by
  have h := WP.one_point P 1 (by decide)
  norm_num [pure,Nat.factorial] at h
  exact h

private theorem value1_2_0 : P.psi 1 [2,0] = 1 / 24 := by
  rw [P.symmetry 1 _ [0,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value1_1 P]

private theorem value1_3_n1 : P.psi 1 [3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value1_3_0_0 : P.psi 1 [3,0,0] = 1 / 24 := by
  rw [P.symmetry 1 _ [0,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value1_2_0 P,value1_3_n1 P]

private theorem value1_0_0_3 : P.psi 1 [0,0,3] = 1 / 24 :=
  (P.symmetry 1 _ [3,0,0] (by decide)).trans (value1_3_0_0 P)

private theorem value3_9_0_0 : P.psi 3 [9,0,0] = 1 / 82944 := by
  rw [P.symmetry 3 _ [0,9,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_8_0 P,value3_9_n1 P]

private theorem value3_0_0_9 : P.psi 3 [0,0,9] = 1 / 82944 :=
  (P.symmetry 3 _ [9,0,0] (by decide)).trans (value3_9_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_8_3 : P.psi 4 [8,3] = 947 / 92897280 := by
  have h := numerical_boundary P 4 (by decide) [9,3] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_pair P 3 (by decide)] at h
  norm_num [pair,side,Finset.sum_range_succ] at h
  norm_num [value4_9_2 P, value3_5_3 P, value3_6_2 P, value3_7_1 P, value3_8_0 P, value3_9_n1 P,
    value1_0_0_3 P, value3_0_0_9 P] at h
  linarith only [h]

private theorem value4_9_2_1 : P.psi 4 [9,2,1] = 149 / 4976640 := by
  rw [P.symmetry 4 _ [1,9,2] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value4_9_2 P]

private theorem value4_9_1_2 : P.psi 4 [9,1,2] = 149 / 4976640 :=
  (P.symmetry 4 _ [9,2,1] (by decide)).trans (value4_9_2_1 P)

private theorem value3_5_2_2 : P.psi 3 [5,2,2] = 17 / 5760 := by
  rw [P.symmetry 3 _ [2,2,5] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.2.2.1

private theorem value3_6_2_1 : P.psi 3 [6,2,1] = 77 / 69120 := by
  rw [P.symmetry 3 _ [1,6,2] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_6_2 P]

private theorem value3_6_1_2 : P.psi 3 [6,1,2] = 77 / 69120 :=
  (P.symmetry 3 _ [6,2,1] (by decide)).trans (value3_6_2_1 P)

private theorem value3_7_2_0 : P.psi 3 [7,2,0] = 17 / 69120 := by
  rw [P.symmetry 3 _ [0,7,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_6_2 P,value3_7_1 P]

private theorem value3_7_0_2 : P.psi 3 [7,0,2] = 17 / 69120 :=
  (P.symmetry 3 _ [7,2,0] (by decide)).trans (value3_7_2_0 P)

private theorem value3_7_1_1 : P.psi 3 [7,1,1] = 5 / 13824 := by
  rw [P.symmetry 3 _ [1,7,1] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_7_1 P]

private theorem value3_8_n1_2 : P.psi 3 [8,-1,2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_8_1_0 : P.psi 3 [8,1,0] = 1 / 13824 := by
  rw [P.symmetry 3 _ [0,8,1] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_7_1 P,value3_8_0 P]

private theorem value3_8_0_1 : P.psi 3 [8,0,1] = 1 / 13824 :=
  (P.symmetry 3 _ [8,1,0] (by decide)).trans (value3_8_1_0 P)

private theorem value3_8_2_n1 : P.psi 3 [8,2,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_9_n2_2 : P.psi 3 [9,-2,2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value3_9_n1_1 : P.psi 3 [9,-1,1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_9_1_n1 : P.psi 3 [9,1,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_9_2_n2 : P.psi 3 [9,2,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value1_1_1 : P.psi 1 [1,1] = 1 / 24 := by
  rw [P.symmetry 1 _ [1,1] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value1_1 P]

private theorem value1_2_1_0 : P.psi 1 [2,1,0] = 1 / 12 := by
  rw [P.symmetry 1 _ [0,2,1] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value1_1_1 P,value1_2_0 P]

private theorem value1_1_2_0 : P.psi 1 [1,2,0] = 1 / 12 :=
  (P.symmetry 1 _ [2,1,0] (by decide)).trans (value1_2_1_0 P)

private theorem value1_2_2_n1 : P.psi 1 [2,2,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value1_2_2_0_0 : P.psi 1 [2,2,0,0] = 1 / 6 := by
  rw [P.symmetry 1 _ [0,2,2,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value1_1_2_0 P,value1_2_1_0 P,value1_2_2_n1 P]

private theorem value1_0_0_2_2 : P.psi 1 [0,0,2,2] = 1 / 6 :=
  (P.symmetry 1 _ [2,2,0,0] (by decide)).trans (value1_2_2_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_8_2_2 : P.psi 4 [8,2,2] = 53 / 460800 := by
  have h := numerical_boundary P 4 (by decide) [9,2,2] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_9_1_2 P, value4_9_2_1 P, value3_5_2_2 P, value3_6_1_2 P, value3_6_2_1 P,
    value3_7_0_2 P, value3_7_1_1 P, value3_7_2_0 P, value3_8_n1_2 P, value3_8_0_1 P,
    value3_8_1_0 P, value3_8_2_n1 P, value3_9_n2_2 P, value3_9_n1_1 P, value3_9_0_0 P,
    value3_9_1_n1 P, value3_9_2_n2 P, value1_0_0_2_2 P, value3_0_0_9 P] at h
  linarith only [h]

private theorem value3_4_4 : P.psi 3 [4,4] = 607 / 1451520 := by
  exact (OnePointTop.three_primitives P).2.2.2.1

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_7_4 : P.psi 4 [7,4] = 1781 / 92897280 := by
  have h := numerical_boundary P 4 (by decide) [8,4] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_pair P 3 (by decide)] at h
  norm_num [pair,side,Finset.sum_range_succ] at h
  norm_num [value4_8_3 P, value3_4_4 P, value3_5_3 P, value3_6_2 P, value3_7_1 P, value3_8_0 P]
    at h
  linarith only [h]

private theorem value4_8_3_1 : P.psi 4 [8,3,1] = 947 / 11612160 := by
  rw [P.symmetry 4 _ [1,8,3] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value4_8_3 P]

private theorem value3_4_3_2 : P.psi 3 [4,3,2] = 1121 / 241920 := by
  rw [P.symmetry 3 _ [2,3,4] (by decide)]
  exact (OnePointTop.three_primitives P).2.2.2.2.2.1

private theorem value3_5_3_1 : P.psi 3 [5,3,1] = 503 / 241920 := by
  rw [P.symmetry 3 _ [1,5,3] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_5_3 P]

private theorem value3_6_3_0 : P.psi 3 [6,3,0] = 103 / 193536 := by
  rw [P.symmetry 3 _ [0,6,3] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_5_3 P,value3_6_2 P]

private theorem value3_7_3_n1 : P.psi 3 [7,3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_8_3_n2 : P.psi 3 [8,3,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value3_8_2_0_0 : P.psi 3 [8,2,0,0] = 11 / 34560 := by
  rw [P.symmetry 3 _ [0,8,2,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_7_2_0 P,value3_8_1_0 P,value3_8_2_n1 P]

private theorem value3_0_0_8_2 : P.psi 3 [0,0,8,2] = 11 / 34560 :=
  (P.symmetry 3 _ [8,2,0,0] (by decide)).trans (value3_8_2_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_7_3_2 : P.psi 4 [7,3,2] = 16243 / 58060800 := by
  have h := numerical_boundary P 4 (by decide) [8,3,2] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_8_2_2 P, value4_8_3_1 P, value3_4_3_2 P, value3_5_2_2 P, value3_5_3_1 P,
    value3_6_1_2 P, value3_6_2_1 P, value3_6_3_0 P, value3_7_0_2 P, value3_7_1_1 P, value3_7_2_0
    P, value3_7_3_n1 P, value3_8_n1_2 P, value3_8_0_1 P, value3_8_1_0 P, value3_8_2_n1 P,
    value3_8_3_n2 P, value1_0_0_3 P, value3_0_0_8_2 P] at h
  linarith only [h]

private theorem value3_3_5 : P.psi 3 [3,5] = 503 / 1451520 :=
  (P.symmetry 3 _ [5,3] (by decide)).trans (value3_5_3 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_6_5 : P.psi 4 [6,5] = 487 / 18579456 := by
  have h := numerical_boundary P 4 (by decide) [7,5] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_pair P 3 (by decide)] at h
  norm_num [pair,side,Finset.sum_range_succ] at h
  norm_num [value4_7_4 P, value3_3_5 P, value3_4_4 P, value3_5_3 P, value3_6_2 P, value3_7_1 P]
    at h
  linarith only [h]

private theorem value4_7_4_1 : P.psi 4 [7,4,1] = 1781 / 11612160 := by
  rw [P.symmetry 4 _ [1,7,4] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value4_7_4 P]

private theorem value3_3_4_2 : P.psi 3 [3,4,2] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_4_4_1 : P.psi 3 [4,4,1] = 607 / 241920 := by
  rw [P.symmetry 3 _ [1,4,4] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value3_4_4 P]

private theorem value3_5_4_0 : P.psi 3 [5,4,0] = 37 / 48384 := by
  rw [P.symmetry 3 _ [0,5,4] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_4_4 P,value3_5_3 P]

private theorem value3_6_4_n1 : P.psi 3 [6,4,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_7_4_n2 : P.psi 3 [7,4,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_6_4_2 : P.psi 4 [6,4,2] = 1081 / 2322432 := by
  have h := numerical_boundary P 4 (by decide) [7,4,2] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_7_3_2 P, value4_7_4_1 P, value3_3_4_2 P, value3_4_3_2 P, value3_4_4_1 P,
    value3_5_2_2 P, value3_5_3_1 P, value3_5_4_0 P, value3_6_1_2 P, value3_6_2_1 P, value3_6_3_0
    P, value3_6_4_n1 P, value3_7_0_2 P, value3_7_1_1 P, value3_7_2_0 P, value3_7_3_n1 P,
    value3_7_4_n2 P] at h
  linarith only [h]

private theorem value4_7_2_3 : P.psi 4 [7,2,3] = 16243 / 58060800 :=
  (P.symmetry 4 _ [7,3,2] (by decide)).trans (value4_7_3_2 P)

private theorem value3_3_3_3 : P.psi 3 [3,3,3] = 583 / 96768 := by
  exact (OnePointTop.three_primitives P).2.2.2.2.2.2.1

private theorem value3_4_2_3 : P.psi 3 [4,2,3] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_5_1_3 : P.psi 3 [5,1,3] = 503 / 241920 :=
  (P.symmetry 3 _ [5,3,1] (by decide)).trans (value3_5_3_1 P)

private theorem value3_6_0_3 : P.psi 3 [6,0,3] = 103 / 193536 :=
  (P.symmetry 3 _ [6,3,0] (by decide)).trans (value3_6_3_0 P)

private theorem value3_7_n1_3 : P.psi 3 [7,-1,3] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_7_3_0_0 : P.psi 3 [7,3,0,0] = 251 / 322560 := by
  rw [P.symmetry 3 _ [0,7,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_6_3_0 P,value3_7_2_0 P,value3_7_3_n1 P]

private theorem value3_0_0_7_3 : P.psi 3 [0,0,7,3] = 251 / 322560 :=
  (P.symmetry 3 _ [7,3,0,0] (by decide)).trans (value3_7_3_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_6_3_3 : P.psi 4 [6,3,3] = 1997 / 3317760 := by
  have h := numerical_boundary P 4 (by decide) [7,3,3] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_7_2_3 P, value4_7_3_2 P, value3_3_3_3 P, value3_4_2_3 P, value3_4_3_2 P,
    value3_5_1_3 P, value3_5_2_2 P, value3_5_3_1 P, value3_6_0_3 P, value3_6_1_2 P, value3_6_2_1
    P, value3_6_3_0 P, value3_7_n1_3 P, value3_7_0_2 P, value3_7_1_1 P, value3_7_2_0 P,
    value3_7_3_n1 P, value1_0_0_3 P, value3_0_0_7_3 P] at h
  linarith only [h]

private theorem value4_6_5_1 : P.psi 4 [6,5,1] = 487 / 2322432 := by
  rw [P.symmetry 4 _ [1,6,5] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value4_6_5 P]

private theorem value3_2_5_2 : P.psi 3 [2,5,2] = 17 / 5760 :=
  (P.symmetry 3 _ [5,2,2] (by decide)).trans (value3_5_2_2 P)

private theorem value3_3_5_1 : P.psi 3 [3,5,1] = 503 / 241920 :=
  (P.symmetry 3 _ [5,3,1] (by decide)).trans (value3_5_3_1 P)

private theorem value3_4_5_0 : P.psi 3 [4,5,0] = 37 / 48384 :=
  (P.symmetry 3 _ [5,4,0] (by decide)).trans (value3_5_4_0 P)

private theorem value3_5_5_n1 : P.psi 3 [5,5,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value3_6_5_n2 : P.psi 3 [6,5,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value2_3_2 : P.psi 2 [3,2] = 29 / 5760 := by
  rw [PsiTheory.eq_of_unique P topologicalPsiTheory,PsiTheory.symmetry _ 2 _ [2,3] (by decide)]
  exact model_pair

private theorem value2_4 : P.psi 2 [4] = 1 / 1152 := by
  have h := WP.one_point P 2 (by decide)
  norm_num [pure,Nat.factorial] at h
  exact h

private theorem value2_4_1 : P.psi 2 [4,1] = 1 / 384 := by
  rw [P.symmetry 2 _ [1,4] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value2_4 P]

private theorem value2_4_2_0 : P.psi 2 [4,2,0] = 11 / 1440 := by
  rw [P.symmetry 2 _ [0,4,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_3_2 P,value2_4_1 P]

private theorem value2_5_0 : P.psi 2 [5,0] = 1 / 1152 := by
  rw [P.symmetry 2 _ [0,5] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_4 P]

private theorem value2_5_1_0 : P.psi 2 [5,1,0] = 1 / 288 := by
  rw [P.symmetry 2 _ [0,5,1] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_4_1 P,value2_5_0 P]

private theorem value2_5_2_n1 : P.psi 2 [5,2,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value2_5_2_0_0 : P.psi 2 [5,2,0,0] = 1 / 90 := by
  rw [P.symmetry 2 _ [0,5,2,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_4_2_0 P,value2_5_1_0 P,value2_5_2_n1 P]

private theorem value2_0_0_5_2 : P.psi 2 [0,0,5,2] = 1 / 90 :=
  (P.symmetry 2 _ [5,2,0,0] (by decide)).trans (value2_5_2_0_0 P)

private theorem value2_6_n1 : P.psi 2 [6,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value2_6_0_0 : P.psi 2 [6,0,0] = 1 / 1152 := by
  rw [P.symmetry 2 _ [0,6,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_5_0 P,value2_6_n1 P]

private theorem value2_0_0_6 : P.psi 2 [0,0,6] = 1 / 1152 :=
  (P.symmetry 2 _ [6,0,0] (by decide)).trans (value2_6_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_5_5_2 : P.psi 4 [5,5,2] = 533 / 967680 := by
  have h := numerical_boundary P 4 (by decide) [6,5,2] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_6_4_2 P, value4_6_5_1 P, value3_2_5_2 P, value3_3_4_2 P, value3_3_5_1 P,
    value3_4_3_2 P, value3_4_4_1 P, value3_4_5_0 P, value3_5_2_2 P, value3_5_3_1 P, value3_5_4_0
    P, value3_5_5_n1 P, value3_6_1_2 P, value3_6_2_1 P, value3_6_3_0 P, value3_6_4_n1 P,
    value3_6_5_n2 P, value2_0_0_5_2 P, value2_0_0_6 P] at h
  linarith only [h]

private theorem value3_2_4_3 : P.psi 3 [2,4,3] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_6_4_0_0 : P.psi 3 [6,4,0,0] = 251 / 193536 := by
  rw [P.symmetry 3 _ [0,6,4,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_5_4_0 P,value3_6_3_0 P,value3_6_4_n1 P]

private theorem value3_0_0_6_4 : P.psi 3 [0,0,6,4] = 251 / 193536 :=
  (P.symmetry 3 _ [6,4,0,0] (by decide)).trans (value3_6_4_0_0 P)

private theorem value2_2_3 : P.psi 2 [2,3] = 29 / 5760 :=
  (P.symmetry 2 _ [3,2] (by decide)).trans (value2_3_2 P)

private theorem value2_3_3_0 : P.psi 2 [3,3,0] = 29 / 2880 := by
  rw [P.symmetry 2 _ [0,3,3] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_2_3 P,value2_3_2 P]

private theorem value2_4_3_n1 : P.psi 2 [4,3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value2_4_3_0_0 : P.psi 2 [4,3,0,0] = 17 / 960 := by
  rw [P.symmetry 2 _ [0,4,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value2_3_3_0 P,value2_4_2_0 P,value2_4_3_n1 P]

private theorem value2_0_0_4_3 : P.psi 2 [0,0,4,3] = 17 / 960 :=
  (P.symmetry 2 _ [4,3,0,0] (by decide)).trans (value2_4_3_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_5_4_3 : P.psi 4 [5,4,3] = 719 / 829440 := by
  have h := numerical_boundary P 4 (by decide) [6,4,3] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_6_3_3 P, value4_6_4_2 P, value3_2_4_3 P, value3_3_3_3 P, value3_3_4_2 P,
    value3_4_2_3 P, value3_4_3_2 P, value3_4_4_1 P, value3_5_1_3 P, value3_5_2_2 P, value3_5_3_1
    P, value3_5_4_0 P, value3_6_0_3 P, value3_6_1_2 P, value3_6_2_1 P, value3_6_3_0 P,
    value3_6_4_n1 P, value1_0_0_3 P, value3_0_0_6_4 P, value2_0_0_4_3 P, value2_0_0_6 P] at h
  linarith only [h]

private theorem value4_5_3_4 : P.psi 4 [5,3,4] = 719 / 829440 :=
  (P.symmetry 4 _ [5,4,3] (by decide)).trans (value4_5_4_3 P)

private theorem value3_1_4_4 : P.psi 3 [1,4,4] = 607 / 241920 :=
  (P.symmetry 3 _ [4,4,1] (by decide)).trans (value3_4_4_1 P)

private theorem value3_2_3_4 : P.psi 3 [2,3,4] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_3_2_4 : P.psi 3 [3,2,4] = 1121 / 241920 :=
  (P.symmetry 3 _ [4,3,2] (by decide)).trans (value3_4_3_2 P)

private theorem value3_4_1_4 : P.psi 3 [4,1,4] = 607 / 241920 :=
  (P.symmetry 3 _ [4,4,1] (by decide)).trans (value3_4_4_1 P)

private theorem value3_5_0_4 : P.psi 3 [5,0,4] = 37 / 48384 :=
  (P.symmetry 3 _ [5,4,0] (by decide)).trans (value3_5_4_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the finite boundary terms on this ordered list.
private theorem value4_4_4_4 : P.psi 4 [4,4,4] = 175 / 165888 := by
  have h := numerical_boundary P 4 (by decide) [5,4,4] (by norm_num)
  rw [four,P.string 4 _ (by decide),four_triple P 3 (by decide)] at h
  norm_num [triple,side,Finset.sum_range_succ] at h
  norm_num [value4_5_3_4 P, value4_5_4_3 P, value3_1_4_4 P, value3_2_3_4 P, value3_2_4_3 P,
    value3_3_2_4 P, value3_3_3_3 P, value3_3_4_2 P, value3_4_1_4 P, value3_4_2_3 P, value3_4_3_2
    P, value3_4_4_1 P, value3_5_0_4 P, value3_5_1_3 P, value3_5_2_2 P, value3_5_3_1 P,
    value3_5_4_0 P] at h
  linarith only [h]

private theorem value4_2_5_5 : P.psi 4 [2,5,5] = 533 / 967680 :=
  (P.symmetry 4 _ [5,5,2] (by decide)).trans (value4_5_5_2 P)

private theorem value4_3_4_5 : P.psi 4 [3,4,5] = 719 / 829440 :=
  (P.symmetry 4 _ [5,4,3] (by decide)).trans (value4_5_4_3 P)

private theorem value4_3_5_4 : P.psi 4 [3,5,4] = 719 / 829440 :=
  (P.symmetry 4 _ [5,4,3] (by decide)).trans (value4_5_4_3 P)

private theorem value4_4_3_5 : P.psi 4 [4,3,5] = 719 / 829440 :=
  (P.symmetry 4 _ [5,4,3] (by decide)).trans (value4_5_4_3 P)

private theorem value4_4_5_3 : P.psi 4 [4,5,3] = 719 / 829440 :=
  (P.symmetry 4 _ [5,4,3] (by decide)).trans (value4_5_4_3 P)

private theorem value4_5_2_5 : P.psi 4 [5,2,5] = 533 / 967680 :=
  (P.symmetry 4 _ [5,5,2] (by decide)).trans (value4_5_5_2 P)

private theorem value4_6_1_5 : P.psi 4 [6,1,5] = 487 / 2322432 :=
  (P.symmetry 4 _ [6,5,1] (by decide)).trans (value4_6_5_1 P)

private theorem value4_6_2_4 : P.psi 4 [6,2,4] = 1081 / 2322432 :=
  (P.symmetry 4 _ [6,4,2] (by decide)).trans (value4_6_4_2 P)

private theorem value3_5_5_0_0 : P.psi 3 [5,5,0,0] = 37 / 24192 := by
  rw [P.symmetry 3 _ [0,5,5,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value3_4_5_0 P,value3_5_4_0 P,value3_5_5_n1 P]

private theorem value3_0_0_5_5 : P.psi 3 [0,0,5,5] = 37 / 24192 :=
  (P.symmetry 3 _ [5,5,0,0] (by decide)).trans (value3_5_5_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_6_5_5 :
    boundary P.psi 5 [6,5,5] = 12295 / 2322432 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_2_5_5 P, value4_3_4_5 P, value4_3_5_4 P, value4_4_3_5 P, value4_4_4_4 P,
    value4_4_5_3 P, value4_5_2_5 P, value4_5_3_4 P, value4_5_4_3 P, value4_5_5_2 P, value4_6_1_5
    P, value4_6_2_4 P, value4_6_3_3 P, value4_6_4_2 P, value4_6_5_1 P, value2_0_0_6 P,
    value3_0_0_5_5 P]

private theorem value4_7_1_4 : P.psi 4 [7,1,4] = 1781 / 11612160 :=
  (P.symmetry 4 _ [7,4,1] (by decide)).trans (value4_7_4_1 P)

private theorem value4_7_5_0 : P.psi 4 [7,5,0] = 527 / 11612160 := by
  rw [P.symmetry 4 _ [0,7,5] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_6_5 P,value4_7_4 P]

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_7_5_4 :
    boundary P.psi 5 [7,5,4] = 90151 / 23224320 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_3_5_4 P, value4_4_4_4 P, value4_4_5_3 P, value4_5_3_4 P, value4_5_4_3 P,
    value4_5_5_2 P, value4_6_2_4 P, value4_6_3_3 P, value4_6_4_2 P, value4_6_5_1 P, value4_7_1_4
    P, value4_7_2_3 P, value4_7_3_2 P, value4_7_4_1 P, value4_7_5_0 P]

private theorem value4_3_6_3 : P.psi 4 [3,6,3] = 1997 / 3317760 :=
  (P.symmetry 4 _ [6,3,3] (by decide)).trans (value4_6_3_3 P)

private theorem value4_4_6_2 : P.psi 4 [4,6,2] = 1081 / 2322432 :=
  (P.symmetry 4 _ [6,4,2] (by decide)).trans (value4_6_4_2 P)

private theorem value4_5_6_1 : P.psi 4 [5,6,1] = 487 / 2322432 :=
  (P.symmetry 4 _ [6,5,1] (by decide)).trans (value4_6_5_1 P)

private theorem value4_5_6 : P.psi 4 [5,6] = 487 / 18579456 :=
  (P.symmetry 4 _ [6,5] (by decide)).trans (value4_6_5 P)

private theorem value4_6_6_0 : P.psi 4 [6,6,0] = 487 / 9289728 := by
  rw [P.symmetry 4 _ [0,6,6] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_5_6 P,value4_6_5 P]

private theorem value4_7_6_n1 : P.psi 4 [7,6,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_7_6_0_0 : P.psi 4 [7,6,0,0] = 649 / 6635520 := by
  rw [P.symmetry 4 _ [0,7,6,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_6_6_0 P,value4_7_5_0 P,value4_7_6_n1 P]

private theorem value4_0_0_7_6 : P.psi 4 [0,0,7,6] = 649 / 6635520 :=
  (P.symmetry 4 _ [7,6,0,0] (by decide)).trans (value4_7_6_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_7_6_3 :
    boundary P.psi 5 [7,6,3] = 249869 / 92897280 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_3_6_3 P, value4_4_5_3 P, value4_4_6_2 P, value4_5_4_3 P, value4_5_5_2 P,
    value4_5_6_1 P, value4_6_3_3 P, value4_6_4_2 P, value4_6_5_1 P, value4_6_6_0 P, value4_7_2_3
    P, value4_7_3_2 P, value4_7_4_1 P, value4_7_5_0 P, value4_7_6_n1 P, value1_0_0_3 P,
    value4_0_0_7_6 P, value2_0_0_6 P, value3_0_0_7_3 P]

private theorem value4_8_4_0 : P.psi 4 [8,4,0] = 341 / 11612160 := by
  rw [P.symmetry 4 _ [0,8,4] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_7_4 P,value4_8_3 P]

private theorem value4_8_0_4 : P.psi 4 [8,0,4] = 341 / 11612160 :=
  (P.symmetry 4 _ [8,4,0] (by decide)).trans (value4_8_4_0 P)

private theorem value4_8_1_3 : P.psi 4 [8,1,3] = 947 / 11612160 :=
  (P.symmetry 4 _ [8,3,1] (by decide)).trans (value4_8_3_1 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_8_4_4 :
    boundary P.psi 5 [8,4,4] = 58333 / 23224320 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_4_4_4 P, value4_5_3_4 P, value4_5_4_3 P, value4_6_2_4 P, value4_6_3_3 P,
    value4_6_4_2 P, value4_7_1_4 P, value4_7_2_3 P, value4_7_3_2 P, value4_7_4_1 P, value4_8_0_4
    P, value4_8_1_3 P, value4_8_2_2 P, value4_8_3_1 P, value4_8_4_0 P]

private theorem value4_8_5_n1 : P.psi 4 [8,5,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_8_5_0_0 : P.psi 4 [8,5,0,0] = 31 / 414720 := by
  rw [P.symmetry 4 _ [0,8,5,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_7_5_0 P,value4_8_4_0 P,value4_8_5_n1 P]

private theorem value4_0_0_8_5 : P.psi 4 [0,0,8,5] = 31 / 414720 :=
  (P.symmetry 4 _ [8,5,0,0] (by decide)).trans (value4_8_5_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_8_5_3 :
    boundary P.psi 5 [8,5,3] = 23879 / 11612160 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_4_5_3 P, value4_5_4_3 P, value4_5_5_2 P, value4_6_3_3 P, value4_6_4_2 P,
    value4_6_5_1 P, value4_7_2_3 P, value4_7_3_2 P, value4_7_4_1 P, value4_7_5_0 P, value4_8_1_3
    P, value4_8_2_2 P, value4_8_3_1 P, value4_8_4_0 P, value4_8_5_n1 P, value1_0_0_3 P,
    value4_0_0_8_5 P]

private theorem value4_8_6_n2 : P.psi 4 [8,6,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_8_6_2 :
    boundary P.psi 5 [8,6,2] = 733 / 663552 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_4_6_2 P, value4_5_5_2 P, value4_5_6_1 P, value4_6_4_2 P, value4_6_5_1 P,
    value4_6_6_0 P, value4_7_3_2 P, value4_7_4_1 P, value4_7_5_0 P, value4_7_6_n1 P,
    value4_8_2_2 P, value4_8_3_1 P, value4_8_4_0 P, value4_8_5_n1 P, value4_8_6_n2 P,
    value2_0_0_6 P, value3_0_0_8_2 P]

private theorem value4_9_3_0 : P.psi 4 [9,3,0] = 971 / 69672960 := by
  rw [P.symmetry 4 _ [0,9,3] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_8_3 P,value4_9_2 P]

private theorem value4_9_0_3 : P.psi 4 [9,0,3] = 971 / 69672960 :=
  (P.symmetry 4 _ [9,3,0] (by decide)).trans (value4_9_3_0 P)

private theorem value4_9_4_n1 : P.psi 4 [9,4,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_9_4_0_0 : P.psi 4 [9,4,0,0] = 431 / 9953280 := by
  rw [P.symmetry 4 _ [0,9,4,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_8_4_0 P,value4_9_3_0 P,value4_9_4_n1 P]

private theorem value4_0_0_9_4 : P.psi 4 [0,0,9,4] = 431 / 9953280 :=
  (P.symmetry 4 _ [9,4,0,0] (by decide)).trans (value4_9_4_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_9_4_3 :
    boundary P.psi 5 [9,4,3] = 1229 / 1032192 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_5_4_3 P, value4_6_3_3 P, value4_6_4_2 P, value4_7_2_3 P, value4_7_3_2 P,
    value4_7_4_1 P, value4_8_1_3 P, value4_8_2_2 P, value4_8_3_1 P, value4_8_4_0 P, value4_9_0_3
    P, value4_9_1_2 P, value4_9_2_1 P, value4_9_3_0 P, value4_9_4_n1 P, value1_0_0_3 P,
    value4_0_0_9_4 P, value2_0_0_4_3 P, value3_0_0_9 P]

private theorem value4_9_5_n2 : P.psi 4 [9,5,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_9_5_2 :
    boundary P.psi 5 [9,5,2] = 3761 / 4976640 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_5_5_2 P, value4_6_4_2 P, value4_6_5_1 P, value4_7_3_2 P, value4_7_4_1 P,
    value4_7_5_0 P, value4_8_2_2 P, value4_8_3_1 P, value4_8_4_0 P, value4_8_5_n1 P,
    value4_9_1_2 P, value4_9_2_1 P, value4_9_3_0 P, value4_9_4_n1 P, value4_9_5_n2 P,
    value2_0_0_5_2 P, value3_0_0_9 P]

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_9_6 :
    boundary P.psi 5 [9,6] = 2315 / 95551488 := by
  rw [five,four_pair P 4 (by decide)]
  norm_num [pair,side]
  norm_num [value4_5_6 P, value4_6_5 P, value4_7_4 P, value4_8_3 P, value4_9_2 P, value2_0_0_6
    P, value3_0_0_9 P]

private theorem value4_10_n1_3 : P.psi 4 [10,-1,3] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_10_2_0 : P.psi 4 [10,2,0] = 23 / 4976640 := by
  rw [P.symmetry 4 _ [0,10,2] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_9_2 P,value4_10_1 P]

private theorem value4_10_0_2 : P.psi 4 [10,0,2] = 23 / 4976640 :=
  (P.symmetry 4 _ [10,2,0] (by decide)).trans (value4_10_2_0 P)

private theorem value4_10_1_1 : P.psi 4 [10,1,1] = 7 / 995328 := by
  rw [P.symmetry 4 _ [1,10,1] (by decide),P.dilaton _ _ (by decide)]
  norm_num [value4_10_1 P]

private theorem value4_10_3_n1 : P.psi 4 [10,3,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_10_3_0_0 : P.psi 4 [10,3,0,0] = 431 / 23224320 := by
  rw [P.symmetry 4 _ [0,10,3,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_9_3_0 P,value4_10_2_0 P,value4_10_3_n1 P]

private theorem value4_0_0_10_3 : P.psi 4 [0,0,10,3] = 431 / 23224320 :=
  (P.symmetry 4 _ [10,3,0,0] (by decide)).trans (value4_10_3_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_10_3_3 :
    boundary P.psi 5 [10,3,3] = 71143 / 139345920 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_6_3_3 P, value4_7_2_3 P, value4_7_3_2 P, value4_8_1_3 P, value4_8_2_2 P,
    value4_8_3_1 P, value4_9_0_3 P, value4_9_1_2 P, value4_9_2_1 P, value4_9_3_0 P,
    value4_10_n1_3 P, value4_10_0_2 P, value4_10_1_1 P, value4_10_2_0 P, value4_10_3_n1 P,
    value1_0_0_3 P, value4_0_0_10_3 P]

private theorem value4_10_4_n2 : P.psi 4 [10,4,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_10_4_2 :
    boundary P.psi 5 [10,4,2] = 27577 / 69672960 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_6_4_2 P, value4_7_3_2 P, value4_7_4_1 P, value4_8_2_2 P, value4_8_3_1 P,
    value4_8_4_0 P, value4_9_1_2 P, value4_9_2_1 P, value4_9_3_0 P, value4_9_4_n1 P,
    value4_10_0_2 P, value4_10_1_1 P, value4_10_2_0 P, value4_10_3_n1 P, value4_10_4_n2 P]

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_10_5 :
    boundary P.psi 5 [10,5] = 2507 / 167215104 := by
  rw [five,four_pair P 4 (by decide)]
  norm_num [pair,side]
  norm_num [value4_6_5 P, value4_7_4 P, value4_8_3 P, value4_9_2 P, value4_10_1 P]

private theorem value4_11_n1_2 : P.psi 4 [11,-1,2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_11_0 : P.psi 4 [11,0] = 1 / 7962624 := by
  rw [P.symmetry 4 _ [0,11] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_10 P]

private theorem value4_11_1_0 : P.psi 4 [11,1,0] = 1 / 995328 := by
  rw [P.symmetry 4 _ [0,11,1] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_10_1 P,value4_11_0 P]

private theorem value4_11_0_1 : P.psi 4 [11,0,1] = 1 / 995328 :=
  (P.symmetry 4 _ [11,1,0] (by decide)).trans (value4_11_1_0 P)

private theorem value4_11_2_n1 : P.psi 4 [11,2,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_11_3_n2 : P.psi 4 [11,3,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value4_11_2_0_0 : P.psi 4 [11,2,0,0] = 7 / 1244160 := by
  rw [P.symmetry 4 _ [0,11,2,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_10_2_0 P,value4_11_1_0 P,value4_11_2_n1 P]

private theorem value4_0_0_11_2 : P.psi 4 [0,0,11,2] = 7 / 1244160 :=
  (P.symmetry 4 _ [11,2,0,0] (by decide)).trans (value4_11_2_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_11_3_2 :
    boundary P.psi 5 [11,3,2] = 5399 / 34836480 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_7_3_2 P, value4_8_2_2 P, value4_8_3_1 P, value4_9_1_2 P, value4_9_2_1 P,
    value4_9_3_0 P, value4_10_0_2 P, value4_10_1_1 P, value4_10_2_0 P, value4_10_3_n1 P,
    value4_11_n1_2 P, value4_11_0_1 P, value4_11_1_0 P, value4_11_2_n1 P, value4_11_3_n2 P,
    value1_0_0_3 P, value4_0_0_11_2 P]

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_11_4 :
    boundary P.psi 5 [11,4] = 1199 / 167215104 := by
  rw [five,four_pair P 4 (by decide)]
  norm_num [pair,side]
  norm_num [value4_7_4 P, value4_8_3 P, value4_9_2 P, value4_10_1 P, value4_11_0 P]

private theorem value4_12_n2_2 : P.psi 4 [12,-2,2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value4_12_n1_1 : P.psi 4 [12,-1,1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_12_n1 : P.psi 4 [12,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_12_0_0 : P.psi 4 [12,0,0] = 1 / 7962624 := by
  rw [P.symmetry 4 _ [0,12,0] (by decide),P.string _ _ (by decide)]
  norm_num [Finset.sum_range_succ,value4_11_0 P,value4_12_n1 P]

private theorem value4_12_1_n1 : P.psi 4 [12,1,-1] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-1,by simp,by norm_num⟩))

private theorem value4_12_2_n2 : P.psi 4 [12,2,-2] = 0 := by
  exact P.vanish _ _ (.inr (.inl ⟨-2,by simp,by norm_num⟩))

private theorem value4_0_0_12 : P.psi 4 [0,0,12] = 1 / 7962624 :=
  (P.symmetry 4 _ [12,0,0] (by decide)).trans (value4_12_0_0 P)

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_12_2_2 :
    boundary P.psi 5 [12,2,2] = 4309 / 99532800 := by
  rw [five,four_triple P 4 (by decide)]
  norm_num [triple,side]
  norm_num [value4_8_2_2 P, value4_9_1_2 P, value4_9_2_1 P, value4_10_0_2 P, value4_10_1_1 P,
    value4_10_2_0 P, value4_11_n1_2 P, value4_11_0_1 P, value4_11_1_0 P, value4_11_2_n1 P,
    value4_12_n2_2 P, value4_12_n1_1 P, value4_12_0_0 P, value4_12_1_n1 P, value4_12_2_n2 P,
    value1_0_0_2_2 P, value4_0_0_12 P]

set_option maxHeartbeats 1300000 in
-- Evaluate the nonseparating term and the two unordered cuts together.
private theorem reading_12_3 :
    boundary P.psi 5 [12,3] = 17281 / 6688604160 := by
  rw [five,four_pair P 4 (by decide)]
  norm_num [pair,side]
  norm_num [value4_8_3 P, value4_9_2 P, value4_10_1 P, value4_11_0 P, value4_12_n1 P,
    value1_0_0_3 P, value4_0_0_12 P]

/-- The sixteen numerical boundary values, in the order of the geometric residuals. -/
theorem readings :
    boundary P.psi 5 [6,5,5] = 12295 / 2322432 ∧
    boundary P.psi 5 [7,5,4] = 90151 / 23224320 ∧
    boundary P.psi 5 [7,6,3] = 249869 / 92897280 ∧
    boundary P.psi 5 [8,4,4] = 58333 / 23224320 ∧
    boundary P.psi 5 [8,5,3] = 23879 / 11612160 ∧
    boundary P.psi 5 [8,6,2] = 733 / 663552 ∧
    boundary P.psi 5 [9,4,3] = 1229 / 1032192 ∧
    boundary P.psi 5 [9,5,2] = 3761 / 4976640 ∧
    boundary P.psi 5 [9,6] = 2315 / 95551488 ∧
    boundary P.psi 5 [10,3,3] = 71143 / 139345920 ∧
    boundary P.psi 5 [10,4,2] = 27577 / 69672960 ∧
    boundary P.psi 5 [10,5] = 2507 / 167215104 ∧
    boundary P.psi 5 [11,3,2] = 5399 / 34836480 ∧
    boundary P.psi 5 [11,4] = 1199 / 167215104 ∧
    boundary P.psi 5 [12,2,2] = 4309 / 99532800 ∧
    boundary P.psi 5 [12,3] = 17281 / 6688604160 :=
  ⟨reading_6_5_5 P,
   reading_7_5_4 P,
   reading_7_6_3 P,
   reading_8_4_4 P,
   reading_8_5_3 P,
   reading_8_6_2 P,
   reading_9_4_3 P,
   reading_9_5_2 P,
   reading_9_6 P,
   reading_10_3_3 P,
   reading_10_4_2 P,
   reading_10_5 P,
   reading_11_3_2 P,
   reading_11_4 P,
   reading_12_2_2 P,
   reading_12_3 P⟩


theorem small_sides :
    P.psi 1 [0,0,3] = 1 / 24 ∧
    P.psi 1 [0,0,2,2] = 1 / 6 ∧
    P.psi 2 [0,0,6] = 1 / 1152 ∧
    P.psi 2 [0,0,4,3] = 17 / 960 ∧
    P.psi 2 [0,0,5,2] = 1 / 90 ∧
    P.psi 3 [0,0,5,5] = 37 / 24192 ∧
    P.psi 3 [0,0,7,3] = 251 / 322560 ∧
    P.psi 3 [0,0,8,2] = 11 / 34560 ∧
    P.psi 3 [0,0,9] = 1 / 82944 :=
  ⟨value1_0_0_3 P,
   value1_0_0_2_2 P,
   value2_0_0_6 P,
   value2_0_0_4_3 P,
   value2_0_0_5_2 P,
   value3_0_0_5_5 P,
   value3_0_0_7_3 P,
   value3_0_0_8_2 P,
   value3_0_0_9 P⟩

end Sixteen

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
