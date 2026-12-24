import Papers.WP.Proof.Intersection.KdVReduction

/-! Exact shared DVV certificates for all five genus-two KdV cores. Each numerical statement is proved from the original interface, with rational arithmetic checked by Lean. No native oracle is used. -/

noncomputable section

namespace WP

set_option maxRecDepth 10000

set_option maxHeartbeats 0

private lemma sum_powerset_singleton (a : ℕ) (f : Finset ℕ → ℝ) :
    (∑ I ∈ ({a} : Finset ℕ).powerset, f I) = f ∅ + f {a} := by
  simpa using Finset.sum_powerset_insert (a := a) (s := ∅) (by simp) f


private lemma psi_cert_1_1 (P : PsiTheory) : P.psi 1 [1] = 1/24 := by
  exact P.base₁


private lemma psi_cert_1_0_2 (P : PsiTheory) : P.psi 1 [0,2] = 1/24 := by
  have h := P.string 1 [2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_1] at h
  exact h


private lemma psi_cert_1_1_1 (P : PsiTheory) : P.psi 1 [1,1] = 1/24 := by
  have h := P.dilaton 1 [1] (by norm_num [Stable])
  norm_num [psi_cert_1_1] at h
  exact h


private lemma psi_cert_1_2_0 (P : PsiTheory) : P.psi 1 [2,0] = 1/24 := by
  rw [P.symmetry 1 [2,0] [0,2] (by decide), psi_cert_1_0_2]


private lemma psi_cert_0_0 (P : PsiTheory) : P.psi 0 [0] = 0 := by
  exact P.vanish 0 [0] (Or.inl (by norm_num [Stable]))


private lemma psi_cert_2_2 (P : PsiTheory) : P.psi 2 [2] = 0 := by
  exact P.vanish 2 [2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0 (P : PsiTheory) : P.psi 1 [0] = 0 := by
  exact P.vanish 1 [0] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_2 (P : PsiTheory) : P.psi 1 [2] = 0 := by
  exact P.vanish 1 [2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0 (P : PsiTheory) : P.psi 2 [0] = 0 := by
  exact P.vanish 2 [0] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_2 (P : PsiTheory) : P.psi 0 [2] = 0 := by
  exact P.vanish 0 [2] (Or.inl (by norm_num [Stable]))


private lemma psi_cert_0_1 (P : PsiTheory) : P.psi 0 [1] = 0 := by
  exact P.vanish 0 [1] (Or.inl (by norm_num [Stable]))


private lemma psi_cert_2_1 (P : PsiTheory) : P.psi 2 [1] = 0 := by
  exact P.vanish 2 [1] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_4 (P : PsiTheory) : P.psi 2 [4] = 1/1152 := by
  have h := P.dvv 2 4 [] (by norm_num) (by norm_num [complexity])
  norm_num [dvvRHS,
    weighted,
    doubleWeight,
    oddFactorial,
    Finset.prod_range_succ,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_1_0_2,
    psi_cert_1_1_1,
    psi_cert_1_2_0,
    psi_cert_0_0,
    psi_cert_2_2,
    psi_cert_1_0,
    psi_cert_1_2,
    psi_cert_2_0,
    psi_cert_0_2,
    psi_cert_0_1,
    psi_cert_2_1,
    psi_cert_1_1] at h
  linarith


private lemma psi_cert_2_0_5 (P : PsiTheory) : P.psi 2 [0,5] = 1/1152 := by
  have h := P.string 2 [5] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_2_4] at h
  exact h


private lemma psi_cert_1_m1_0_0_5 (P : PsiTheory) : P.psi 1 [-1,0,0,5] = 0 := by
  exact P.vanish 1 [-1,0,0,5] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_0_5 (P : PsiTheory) : P.psi 1 [0,-1,0,5] = 0 := by
  exact P.vanish 1 [0,-1,0,5] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_m1_5 (P : PsiTheory) : P.psi 1 [0,0,-1,5] = 0 := by
  exact P.vanish 1 [0,0,-1,5] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_0_4 (P : PsiTheory) : P.psi 1 [-1,0,4] = 0 := by
  exact P.vanish 1 [-1,0,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_4 (P : PsiTheory) : P.psi 1 [0,-1,4] = 0 := by
  exact P.vanish 1 [0,-1,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_3 (P : PsiTheory) : P.psi 1 [-1,3] = 0 := by
  exact P.vanish 1 [-1,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_3 (P : PsiTheory) : P.psi 1 [0,0,3] = 1/24 := by
  have h := P.string 1 [0,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_3, psi_cert_1_0_2] at h
  exact h


private lemma psi_cert_1_0_0_0_4 (P : PsiTheory) : P.psi 1 [0,0,0,4] = 1/24 := by
  have h := P.string 1 [0,0,4] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_4, psi_cert_1_0_m1_4, psi_cert_1_0_0_3] at h
  exact h


private lemma psi_cert_1_0_0_0_0_5 (P : PsiTheory) : P.psi 1 [0,0,0,0,5] = 1/24 := by
  have h := P.string 1 [0,0,0,5] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_0_5, psi_cert_1_0_m1_0_5, psi_cert_1_0_0_m1_5, psi_cert_1_0_0_0_4] at h
  exact h


private lemma psi_cert_0_0_0 (P : PsiTheory) : P.psi 0 [0,0] = 0 := by
  exact P.vanish 0 [0,0] (Or.inl (by norm_num [Stable]))


private lemma psi_cert_2_0_0_5 (P : PsiTheory) : P.psi 2 [0,0,5] = 0 := by
  exact P.vanish 2 [0,0,5] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_5 (P : PsiTheory) : P.psi 0 [0,0,5] = 0 := by
  exact P.vanish 0 [0,0,5] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0 (P : PsiTheory) : P.psi 2 [0,0] = 0 := by
  exact P.vanish 2 [0,0] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0 (P : PsiTheory) : P.psi 1 [0,0] = 0 := by
  exact P.vanish 1 [0,0] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_5 (P : PsiTheory) : P.psi 1 [0,0,5] = 0 := by
  exact P.vanish 1 [0,0,5] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_1_4 (P : PsiTheory) : P.psi 2 [1,4] = 1/384 := by
  have h := P.dilaton 2 [4] (by norm_num [Stable])
  norm_num [psi_cert_2_4] at h
  exact h


private lemma psi_cert_2_0_3 (P : PsiTheory) : P.psi 2 [0,3] = 0 := by
  exact P.vanish 2 [0,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_3 (P : PsiTheory) : P.psi 0 [0,3] = 0 := by
  exact P.vanish 0 [0,3] (Or.inl (by norm_num [Stable]))


private lemma psi_cert_1_0_3 (P : PsiTheory) : P.psi 1 [0,3] = 0 := by
  exact P.vanish 1 [0,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_2_3 (P : PsiTheory) : P.psi 2 [2,3] = 29/5760 := by
  have h := P.dvv 2 2 [3] (by norm_num) (by norm_num [complexity])
  norm_num [dvvRHS,
    weighted,
    doubleWeight,
    oddFactorial,
    Finset.prod_range_succ,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_4,
    psi_cert_1_0_0_3,
    psi_cert_0_0,
    psi_cert_2_0_3,
    psi_cert_0_0_3,
    psi_cert_2_0,
    psi_cert_1_0,
    psi_cert_1_0_3] at h
  linarith


private lemma psi_cert_2_0_2_4 (P : PsiTheory) : P.psi 2 [0,2,4] = 11/1440 := by
  have h := P.string 2 [2,4] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_2_1_4, psi_cert_2_2_3] at h
  exact h


private lemma psi_cert_1_m1_0_0_2_4 (P : PsiTheory) : P.psi 1 [-1,0,0,2,4] = 0 := by
  exact P.vanish 1 [-1,0,0,2,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_0_2_4 (P : PsiTheory) : P.psi 1 [0,-1,0,2,4] = 0 := by
  exact P.vanish 1 [0,-1,0,2,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_m1_2_4 (P : PsiTheory) : P.psi 1 [0,0,-1,2,4] = 0 := by
  exact P.vanish 1 [0,0,-1,2,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_0_1_4 (P : PsiTheory) : P.psi 1 [-1,0,1,4] = 0 := by
  exact P.vanish 1 [-1,0,1,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_1_4 (P : PsiTheory) : P.psi 1 [0,-1,1,4] = 0 := by
  exact P.vanish 1 [0,-1,1,4] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_1_3 (P : PsiTheory) : P.psi 1 [-1,1,3] = 0 := by
  exact P.vanish 1 [-1,1,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_1_2 (P : PsiTheory) : P.psi 1 [0,1,2] = 1/12 := by
  have h := P.string 1 [1,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_0_2, psi_cert_1_1_1] at h
  exact h


private lemma psi_cert_1_0_0_1_3 (P : PsiTheory) : P.psi 1 [0,0,1,3] = 1/8 := by
  have h := P.string 1 [0,1,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_1_3, psi_cert_1_0_0_3, psi_cert_1_0_1_2] at h
  exact h


private lemma psi_cert_1_0_0_0_1_4 (P : PsiTheory) : P.psi 1 [0,0,0,1,4] = 1/6 := by
  have h := P.string 1 [0,0,1,4] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_1_4, psi_cert_1_0_m1_1_4, psi_cert_1_0_0_0_4, psi_cert_1_0_0_1_3] at h
  exact h


private lemma psi_cert_1_m1_0_2_3 (P : PsiTheory) : P.psi 1 [-1,0,2,3] = 0 := by
  exact P.vanish 1 [-1,0,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_2_3 (P : PsiTheory) : P.psi 1 [0,-1,2,3] = 0 := by
  exact P.vanish 1 [0,-1,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_2_2 (P : PsiTheory) : P.psi 1 [-1,2,2] = 0 := by
  exact P.vanish 1 [-1,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_2_1 (P : PsiTheory) : P.psi 1 [0,2,1] = 1/12 := by
  rw [P.symmetry 1 [0,2,1] [0,1,2] (by decide), psi_cert_1_0_1_2]


private lemma psi_cert_1_0_0_2_2 (P : PsiTheory) : P.psi 1 [0,0,2,2] = 1/6 := by
  have h := P.string 1 [0,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_2_2, psi_cert_1_0_1_2, psi_cert_1_0_2_1] at h
  exact h


private lemma psi_cert_1_0_0_0_2_3 (P : PsiTheory) : P.psi 1 [0,0,0,2,3] = 7/24 := by
  have h := P.string 1 [0,0,2,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_2_3, psi_cert_1_0_m1_2_3, psi_cert_1_0_0_1_3, psi_cert_1_0_0_2_2] at h
  exact h


private lemma psi_cert_1_0_0_0_0_2_4 (P : PsiTheory) : P.psi 1 [0,0,0,0,2,4] = 11/24 := by
  have h := P.string 1 [0,0,0,2,4] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_0_2_4, psi_cert_1_0_m1_0_2_4, psi_cert_1_0_0_m1_2_4, psi_cert_1_0_0_0_1_4, psi_cert_1_0_0_0_2_3] at h
  exact h


private lemma psi_cert_2_0_0_2_4 (P : PsiTheory) : P.psi 2 [0,0,2,4] = 0 := by
  exact P.vanish 2 [0,0,2,4] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2 (P : PsiTheory) : P.psi 0 [0,0,2] = 0 := by
  exact P.vanish 0 [0,0,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0_4 (P : PsiTheory) : P.psi 2 [0,0,4] = 0 := by
  exact P.vanish 2 [0,0,4] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_4 (P : PsiTheory) : P.psi 0 [0,0,4] = 0 := by
  exact P.vanish 0 [0,0,4] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0_2 (P : PsiTheory) : P.psi 2 [0,0,2] = 0 := by
  exact P.vanish 2 [0,0,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2_4 (P : PsiTheory) : P.psi 0 [0,0,2,4] = 0 := by
  exact P.vanish 0 [0,0,2,4] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_2_4 (P : PsiTheory) : P.psi 1 [0,0,2,4] = 0 := by
  exact P.vanish 1 [0,0,2,4] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_2 (P : PsiTheory) : P.psi 1 [0,0,2] = 0 := by
  exact P.vanish 1 [0,0,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_4 (P : PsiTheory) : P.psi 1 [0,0,4] = 0 := by
  exact P.vanish 1 [0,0,4] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_3_2 (P : PsiTheory) : P.psi 2 [3,2] = 29/5760 := by
  rw [P.symmetry 2 [3,2] [2,3] (by decide), psi_cert_2_2_3]


private lemma psi_cert_2_0_3_3 (P : PsiTheory) : P.psi 2 [0,3,3] = 29/2880 := by
  have h := P.string 2 [3,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_2_2_3, psi_cert_2_3_2] at h
  exact h


private lemma psi_cert_1_m1_0_0_3_3 (P : PsiTheory) : P.psi 1 [-1,0,0,3,3] = 0 := by
  exact P.vanish 1 [-1,0,0,3,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_0_3_3 (P : PsiTheory) : P.psi 1 [0,-1,0,3,3] = 0 := by
  exact P.vanish 1 [0,-1,0,3,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_m1_3_3 (P : PsiTheory) : P.psi 1 [0,0,-1,3,3] = 0 := by
  exact P.vanish 1 [0,0,-1,3,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_0_3_2 (P : PsiTheory) : P.psi 1 [0,0,0,3,2] = 7/24 := by
  rw [P.symmetry 1 [0,0,0,3,2] [0,0,0,2,3] (by decide), psi_cert_1_0_0_0_2_3]


private lemma psi_cert_1_0_0_0_0_3_3 (P : PsiTheory) : P.psi 1 [0,0,0,0,3,3] = 7/12 := by
  have h := P.string 1 [0,0,0,3,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_0_3_3, psi_cert_1_0_m1_0_3_3, psi_cert_1_0_0_m1_3_3, psi_cert_1_0_0_0_2_3, psi_cert_1_0_0_0_3_2] at h
  exact h


private lemma psi_cert_2_0_0_3_3 (P : PsiTheory) : P.psi 2 [0,0,3,3] = 0 := by
  exact P.vanish 2 [0,0,3,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_3 (P : PsiTheory) : P.psi 0 [0,0,3] = 0 := by
  exact P.vanish 0 [0,0,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0_3 (P : PsiTheory) : P.psi 2 [0,0,3] = 0 := by
  exact P.vanish 2 [0,0,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_3_3 (P : PsiTheory) : P.psi 0 [0,0,3,3] = 0 := by
  exact P.vanish 0 [0,0,3,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_3_3 (P : PsiTheory) : P.psi 1 [0,0,3,3] = 0 := by
  exact P.vanish 1 [0,0,3,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_1_2_3 (P : PsiTheory) : P.psi 2 [1,2,3] = 29/1440 := by
  have h := P.dilaton 2 [2,3] (by norm_num [Stable])
  norm_num [psi_cert_2_2_3] at h
  exact h


private lemma psi_cert_2_2_1_3 (P : PsiTheory) : P.psi 2 [2,1,3] = 29/1440 := by
  rw [P.symmetry 2 [2,1,3] [1,2,3] (by decide), psi_cert_2_1_2_3]


private lemma psi_cert_2_0_2_2 (P : PsiTheory) : P.psi 2 [0,2,2] = 0 := by
  exact P.vanish 2 [0,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_2 (P : PsiTheory) : P.psi 0 [0,2] = 0 := by
  exact P.vanish 0 [0,2] (Or.inl (by norm_num [Stable]))


private lemma psi_cert_2_0_2 (P : PsiTheory) : P.psi 2 [0,2] = 0 := by
  exact P.vanish 2 [0,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_2_2 (P : PsiTheory) : P.psi 0 [0,2,2] = 0 := by
  exact P.vanish 0 [0,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_2_2 (P : PsiTheory) : P.psi 1 [0,2,2] = 0 := by
  exact P.vanish 1 [0,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_2_2_2 (P : PsiTheory) : P.psi 2 [2,2,2] = 7/240 := by
  have h := P.dvv 2 2 [2,2] (by norm_num) (by norm_num [complexity])
  norm_num [dvvRHS,
    weighted,
    doubleWeight,
    oddFactorial,
    Finset.prod_range_succ,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_3_2,
    psi_cert_1_0_0_2_2,
    psi_cert_0_0,
    psi_cert_2_0_2_2,
    psi_cert_0_0_2,
    psi_cert_2_0_2,
    psi_cert_0_0_2_2,
    psi_cert_2_0,
    psi_cert_1_0,
    psi_cert_1_0_2_2,
    psi_cert_1_0_2] at h
  linarith


private lemma psi_cert_2_0_2_2_3 (P : PsiTheory) : P.psi 2 [0,2,2,3] = 5/72 := by
  have h := P.string 2 [2,2,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_2_1_2_3, psi_cert_2_2_1_3, psi_cert_2_2_2_2] at h
  exact h


private lemma psi_cert_1_m1_0_0_2_2_3 (P : PsiTheory) : P.psi 1 [-1,0,0,2,2,3] = 0 := by
  exact P.vanish 1 [-1,0,0,2,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_0_2_2_3 (P : PsiTheory) : P.psi 1 [0,-1,0,2,2,3] = 0 := by
  exact P.vanish 1 [0,-1,0,2,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_m1_2_2_3 (P : PsiTheory) : P.psi 1 [0,0,-1,2,2,3] = 0 := by
  exact P.vanish 1 [0,0,-1,2,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_0_1_2_3 (P : PsiTheory) : P.psi 1 [-1,0,1,2,3] = 0 := by
  exact P.vanish 1 [-1,0,1,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_1_2_3 (P : PsiTheory) : P.psi 1 [0,-1,1,2,3] = 0 := by
  exact P.vanish 1 [0,-1,1,2,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_1_1_3 (P : PsiTheory) : P.psi 1 [-1,1,1,3] = 0 := by
  exact P.vanish 1 [-1,1,1,3] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_1_0_3 (P : PsiTheory) : P.psi 1 [0,1,0,3] = 1/8 := by
  rw [P.symmetry 1 [0,1,0,3] [0,0,1,3] (by decide), psi_cert_1_0_0_1_3]


private lemma psi_cert_1_1_0_2 (P : PsiTheory) : P.psi 1 [1,0,2] = 1/12 := by
  rw [P.symmetry 1 [1,0,2] [0,1,2] (by decide), psi_cert_1_0_1_2]


private lemma psi_cert_1_1_1_1 (P : PsiTheory) : P.psi 1 [1,1,1] = 1/12 := by
  have h := P.dilaton 1 [1,1] (by norm_num [Stable])
  norm_num [psi_cert_1_1_1] at h
  exact h


private lemma psi_cert_1_0_1_1_2 (P : PsiTheory) : P.psi 1 [0,1,1,2] = 1/4 := by
  have h := P.string 1 [1,1,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_0_1_2, psi_cert_1_1_0_2, psi_cert_1_1_1_1] at h
  exact h


private lemma psi_cert_1_0_0_1_1_3 (P : PsiTheory) : P.psi 1 [0,0,1,1,3] = 1/2 := by
  have h := P.string 1 [0,1,1,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_1_1_3, psi_cert_1_0_0_1_3, psi_cert_1_0_1_0_3, psi_cert_1_0_1_1_2] at h
  exact h


private lemma psi_cert_1_m1_1_2_2 (P : PsiTheory) : P.psi 1 [-1,1,2,2] = 0 := by
  exact P.vanish 1 [-1,1,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_1_2_1 (P : PsiTheory) : P.psi 1 [0,1,2,1] = 1/4 := by
  rw [P.symmetry 1 [0,1,2,1] [0,1,1,2] (by decide), psi_cert_1_0_1_1_2]


private lemma psi_cert_1_0_0_1_2_2 (P : PsiTheory) : P.psi 1 [0,0,1,2,2] = 2/3 := by
  have h := P.string 1 [0,1,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_1_2_2, psi_cert_1_0_0_2_2, psi_cert_1_0_1_1_2, psi_cert_1_0_1_2_1] at h
  exact h


private lemma psi_cert_1_0_0_0_1_2_3 (P : PsiTheory) : P.psi 1 [0,0,0,1,2,3] = 35/24 := by
  have h := P.string 1 [0,0,1,2,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_1_2_3, psi_cert_1_0_m1_1_2_3, psi_cert_1_0_0_0_2_3, psi_cert_1_0_0_1_1_3, psi_cert_1_0_0_1_2_2] at h
  exact h


private lemma psi_cert_1_0_0_0_2_1_3 (P : PsiTheory) : P.psi 1 [0,0,0,2,1,3] = 35/24 := by
  rw [P.symmetry 1 [0,0,0,2,1,3] [0,0,0,1,2,3] (by decide), psi_cert_1_0_0_0_1_2_3]


private lemma psi_cert_1_m1_0_2_2_2 (P : PsiTheory) : P.psi 1 [-1,0,2,2,2] = 0 := by
  exact P.vanish 1 [-1,0,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_2_2_2 (P : PsiTheory) : P.psi 1 [0,-1,2,2,2] = 0 := by
  exact P.vanish 1 [0,-1,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_2_1_2 (P : PsiTheory) : P.psi 1 [0,0,2,1,2] = 2/3 := by
  rw [P.symmetry 1 [0,0,2,1,2] [0,0,1,2,2] (by decide), psi_cert_1_0_0_1_2_2]


private lemma psi_cert_1_0_0_2_2_1 (P : PsiTheory) : P.psi 1 [0,0,2,2,1] = 2/3 := by
  rw [P.symmetry 1 [0,0,2,2,1] [0,0,1,2,2] (by decide), psi_cert_1_0_0_1_2_2]


private lemma psi_cert_1_0_0_0_2_2_2 (P : PsiTheory) : P.psi 1 [0,0,0,2,2,2] = 2 := by
  have h := P.string 1 [0,0,2,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_2_2_2, psi_cert_1_0_m1_2_2_2, psi_cert_1_0_0_1_2_2, psi_cert_1_0_0_2_1_2, psi_cert_1_0_0_2_2_1] at h
  exact h


private lemma psi_cert_1_0_0_0_0_2_2_3 (P : PsiTheory) : P.psi 1 [0,0,0,0,2,2,3] = 59/12 := by
  have h := P.string 1 [0,0,0,2,2,3] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_0_2_2_3, psi_cert_1_0_m1_0_2_2_3, psi_cert_1_0_0_m1_2_2_3, psi_cert_1_0_0_0_1_2_3, psi_cert_1_0_0_0_2_1_3, psi_cert_1_0_0_0_2_2_2] at h
  exact h


private lemma psi_cert_2_0_0_2_2_3 (P : PsiTheory) : P.psi 2 [0,0,2,2,3] = 0 := by
  exact P.vanish 2 [0,0,2,2,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0_2_3 (P : PsiTheory) : P.psi 2 [0,0,2,3] = 0 := by
  exact P.vanish 2 [0,0,2,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2_2 (P : PsiTheory) : P.psi 0 [0,0,2,2] = 0 := by
  exact P.vanish 0 [0,0,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0_2_2 (P : PsiTheory) : P.psi 2 [0,0,2,2] = 0 := by
  exact P.vanish 2 [0,0,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2_3 (P : PsiTheory) : P.psi 0 [0,0,2,3] = 0 := by
  exact P.vanish 0 [0,0,2,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2_2_3 (P : PsiTheory) : P.psi 0 [0,0,2,2,3] = 0 := by
  exact P.vanish 0 [0,0,2,2,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_2_2_3 (P : PsiTheory) : P.psi 1 [0,0,2,2,3] = 0 := by
  exact P.vanish 1 [0,0,2,2,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_2_3 (P : PsiTheory) : P.psi 1 [0,0,2,3] = 0 := by
  exact P.vanish 1 [0,0,2,3] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_1_2_2_2 (P : PsiTheory) : P.psi 2 [1,2,2,2] = 7/48 := by
  have h := P.dilaton 2 [2,2,2] (by norm_num [Stable])
  norm_num [psi_cert_2_2_2_2] at h
  exact h


private lemma psi_cert_2_2_1_2_2 (P : PsiTheory) : P.psi 2 [2,1,2,2] = 7/48 := by
  rw [P.symmetry 2 [2,1,2,2] [1,2,2,2] (by decide), psi_cert_2_1_2_2_2]


private lemma psi_cert_2_2_2_1_2 (P : PsiTheory) : P.psi 2 [2,2,1,2] = 7/48 := by
  rw [P.symmetry 2 [2,2,1,2] [1,2,2,2] (by decide), psi_cert_2_1_2_2_2]


private lemma psi_cert_2_2_2_2_1 (P : PsiTheory) : P.psi 2 [2,2,2,1] = 7/48 := by
  rw [P.symmetry 2 [2,2,2,1] [1,2,2,2] (by decide), psi_cert_2_1_2_2_2]


private lemma psi_cert_2_0_2_2_2_2 (P : PsiTheory) : P.psi 2 [0,2,2,2,2] = 7/12 := by
  have h := P.string 2 [2,2,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_2_1_2_2_2, psi_cert_2_2_1_2_2, psi_cert_2_2_2_1_2, psi_cert_2_2_2_2_1] at h
  exact h


private lemma psi_cert_1_m1_0_0_2_2_2_2 (P : PsiTheory) : P.psi 1 [-1,0,0,2,2,2,2] = 0 := by
  exact P.vanish 1 [-1,0,0,2,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_0_2_2_2_2 (P : PsiTheory) : P.psi 1 [0,-1,0,2,2,2,2] = 0 := by
  exact P.vanish 1 [0,-1,0,2,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_0_m1_2_2_2_2 (P : PsiTheory) : P.psi 1 [0,0,-1,2,2,2,2] = 0 := by
  exact P.vanish 1 [0,0,-1,2,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_0_1_2_2_2 (P : PsiTheory) : P.psi 1 [-1,0,1,2,2,2] = 0 := by
  exact P.vanish 1 [-1,0,1,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_m1_1_2_2_2 (P : PsiTheory) : P.psi 1 [0,-1,1,2,2,2] = 0 := by
  exact P.vanish 1 [0,-1,1,2,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_m1_1_1_2_2 (P : PsiTheory) : P.psi 1 [-1,1,1,2,2] = 0 := by
  exact P.vanish 1 [-1,1,1,2,2] (Or.inr (Or.inl (by norm_num)))


private lemma psi_cert_1_0_1_0_2_2 (P : PsiTheory) : P.psi 1 [0,1,0,2,2] = 2/3 := by
  rw [P.symmetry 1 [0,1,0,2,2] [0,0,1,2,2] (by decide), psi_cert_1_0_0_1_2_2]


private lemma psi_cert_1_1_0_1_2 (P : PsiTheory) : P.psi 1 [1,0,1,2] = 1/4 := by
  rw [P.symmetry 1 [1,0,1,2] [0,1,1,2] (by decide), psi_cert_1_0_1_1_2]


private lemma psi_cert_1_1_1_0_2 (P : PsiTheory) : P.psi 1 [1,1,0,2] = 1/4 := by
  rw [P.symmetry 1 [1,1,0,2] [0,1,1,2] (by decide), psi_cert_1_0_1_1_2]


private lemma psi_cert_1_1_1_1_1 (P : PsiTheory) : P.psi 1 [1,1,1,1] = 1/4 := by
  have h := P.dilaton 1 [1,1,1] (by norm_num [Stable])
  norm_num [psi_cert_1_1_1_1] at h
  exact h


private lemma psi_cert_1_0_1_1_1_2 (P : PsiTheory) : P.psi 1 [0,1,1,1,2] = 1 := by
  have h := P.string 1 [1,1,1,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_0_1_1_2, psi_cert_1_1_0_1_2, psi_cert_1_1_1_0_2, psi_cert_1_1_1_1_1] at h
  exact h


private lemma psi_cert_1_0_1_1_2_1 (P : PsiTheory) : P.psi 1 [0,1,1,2,1] = 1 := by
  rw [P.symmetry 1 [0,1,1,2,1] [0,1,1,1,2] (by decide), psi_cert_1_0_1_1_1_2]


private lemma psi_cert_1_0_0_1_1_2_2 (P : PsiTheory) : P.psi 1 [0,0,1,1,2,2] = 10/3 := by
  have h := P.string 1 [0,1,1,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_1_1_2_2, psi_cert_1_0_0_1_2_2, psi_cert_1_0_1_0_2_2, psi_cert_1_0_1_1_1_2, psi_cert_1_0_1_1_2_1] at h
  exact h


private lemma psi_cert_1_0_0_1_2_1_2 (P : PsiTheory) : P.psi 1 [0,0,1,2,1,2] = 10/3 := by
  rw [P.symmetry 1 [0,0,1,2,1,2] [0,0,1,1,2,2] (by decide), psi_cert_1_0_0_1_1_2_2]


private lemma psi_cert_1_0_0_1_2_2_1 (P : PsiTheory) : P.psi 1 [0,0,1,2,2,1] = 10/3 := by
  rw [P.symmetry 1 [0,0,1,2,2,1] [0,0,1,1,2,2] (by decide), psi_cert_1_0_0_1_1_2_2]


private lemma psi_cert_1_0_0_0_1_2_2_2 (P : PsiTheory) : P.psi 1 [0,0,0,1,2,2,2] = 12 := by
  have h := P.string 1 [0,0,1,2,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_1_2_2_2, psi_cert_1_0_m1_1_2_2_2, psi_cert_1_0_0_0_2_2_2, psi_cert_1_0_0_1_1_2_2, psi_cert_1_0_0_1_2_1_2, psi_cert_1_0_0_1_2_2_1] at h
  exact h


private lemma psi_cert_1_0_0_0_2_1_2_2 (P : PsiTheory) : P.psi 1 [0,0,0,2,1,2,2] = 12 := by
  rw [P.symmetry 1 [0,0,0,2,1,2,2] [0,0,0,1,2,2,2] (by decide), psi_cert_1_0_0_0_1_2_2_2]


private lemma psi_cert_1_0_0_0_2_2_1_2 (P : PsiTheory) : P.psi 1 [0,0,0,2,2,1,2] = 12 := by
  rw [P.symmetry 1 [0,0,0,2,2,1,2] [0,0,0,1,2,2,2] (by decide), psi_cert_1_0_0_0_1_2_2_2]


private lemma psi_cert_1_0_0_0_2_2_2_1 (P : PsiTheory) : P.psi 1 [0,0,0,2,2,2,1] = 12 := by
  rw [P.symmetry 1 [0,0,0,2,2,2,1] [0,0,0,1,2,2,2] (by decide), psi_cert_1_0_0_0_1_2_2_2]


private lemma psi_cert_1_0_0_0_0_2_2_2_2 (P : PsiTheory) : P.psi 1 [0,0,0,0,2,2,2,2] = 48 := by
  have h := P.string 1 [0,0,0,2,2,2,2] (by norm_num [Stable])
  norm_num [Finset.sum_range_succ, psi_cert_1_m1_0_0_2_2_2_2, psi_cert_1_0_m1_0_2_2_2_2, psi_cert_1_0_0_m1_2_2_2_2, psi_cert_1_0_0_0_1_2_2_2, psi_cert_1_0_0_0_2_1_2_2, psi_cert_1_0_0_0_2_2_1_2, psi_cert_1_0_0_0_2_2_2_1] at h
  exact h


private lemma psi_cert_2_0_0_2_2_2_2 (P : PsiTheory) : P.psi 2 [0,0,2,2,2,2] = 0 := by
  exact P.vanish 2 [0,0,2,2,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_2_0_0_2_2_2 (P : PsiTheory) : P.psi 2 [0,0,2,2,2] = 0 := by
  exact P.vanish 2 [0,0,2,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2_2_2 (P : PsiTheory) : P.psi 0 [0,0,2,2,2] = 0 := by
  exact P.vanish 0 [0,0,2,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_0_0_0_2_2_2_2 (P : PsiTheory) : P.psi 0 [0,0,2,2,2,2] = 0 := by
  exact P.vanish 0 [0,0,2,2,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_2_2_2_2 (P : PsiTheory) : P.psi 1 [0,0,2,2,2,2] = 0 := by
  exact P.vanish 1 [0,0,2,2,2,2] (Or.inr (Or.inr (by norm_num)))


private lemma psi_cert_1_0_0_2_2_2 (P : PsiTheory) : P.psi 1 [0,0,2,2,2] = 0 := by
  exact P.vanish 1 [0,0,2,2,2] (Or.inr (Or.inr (by norm_num)))


theorem firstKdVIdentity_two_core_5 (P : PsiTheory) : FirstKdVIdentity P 2 [5] := by
  norm_num [FirstKdVIdentity,
    zeroDescendants,
    firstKdVSeparating,
    descendantConvolution,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_0_5,
    psi_cert_1_0_0_0_0_5,
    psi_cert_0_0_0,
    psi_cert_2_0_0_5,
    psi_cert_0_0_0_5,
    psi_cert_2_0_0,
    psi_cert_1_0_0,
    psi_cert_1_0_0_5]




theorem firstKdVIdentity_two_core_2_4 (P : PsiTheory) : FirstKdVIdentity P 2 [2,4] := by
  norm_num [FirstKdVIdentity,
    zeroDescendants,
    firstKdVSeparating,
    descendantConvolution,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_0_2_4,
    psi_cert_1_0_0_0_0_2_4,
    psi_cert_0_0_0,
    psi_cert_2_0_0_2_4,
    psi_cert_0_0_0_2,
    psi_cert_2_0_0_4,
    psi_cert_0_0_0_4,
    psi_cert_2_0_0_2,
    psi_cert_0_0_0_2_4,
    psi_cert_2_0_0,
    psi_cert_1_0_0,
    psi_cert_1_0_0_2_4,
    psi_cert_1_0_0_2,
    psi_cert_1_0_0_4]




theorem firstKdVIdentity_two_core_3_3 (P : PsiTheory) : FirstKdVIdentity P 2 [3,3] := by
  norm_num [FirstKdVIdentity,
    zeroDescendants,
    firstKdVSeparating,
    descendantConvolution,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_0_3_3,
    psi_cert_1_0_0_0_0_3_3,
    psi_cert_0_0_0,
    psi_cert_2_0_0_3_3,
    psi_cert_0_0_0_3,
    psi_cert_2_0_0_3,
    psi_cert_0_0_0_3_3,
    psi_cert_2_0_0,
    psi_cert_1_0_0,
    psi_cert_1_0_0_3_3,
    psi_cert_1_0_0_3]




theorem firstKdVIdentity_two_core_2_2_3 (P : PsiTheory) : FirstKdVIdentity P 2 [2,2,3] := by
  norm_num [FirstKdVIdentity,
    zeroDescendants,
    firstKdVSeparating,
    descendantConvolution,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_0_2_2_3,
    psi_cert_1_0_0_0_0_2_2_3,
    psi_cert_0_0_0,
    psi_cert_2_0_0_2_2_3,
    psi_cert_0_0_0_2,
    psi_cert_2_0_0_2_3,
    psi_cert_0_0_0_2_2,
    psi_cert_2_0_0_3,
    psi_cert_0_0_0_3,
    psi_cert_2_0_0_2_2,
    psi_cert_0_0_0_2_3,
    psi_cert_2_0_0_2,
    psi_cert_0_0_0_2_2_3,
    psi_cert_2_0_0,
    psi_cert_1_0_0,
    psi_cert_1_0_0_2_2_3,
    psi_cert_1_0_0_2,
    psi_cert_1_0_0_2_3,
    psi_cert_1_0_0_2_2,
    psi_cert_1_0_0_3]




theorem firstKdVIdentity_two_core_2_2_2_2 (P : PsiTheory) : FirstKdVIdentity P 2 [2,2,2,2] := by
  norm_num [FirstKdVIdentity,
    zeroDescendants,
    firstKdVSeparating,
    descendantConvolution,
    Finset.sum_range_succ,
    Finset.sum_insert,
    Finset.sum_powerset_insert,
    Finset.range_add_one,
    sum_powerset_singleton,
    List.range_succ,
    selected,
    psi_cert_2_0_2_2_2_2,
    psi_cert_1_0_0_0_0_2_2_2_2,
    psi_cert_0_0_0,
    psi_cert_2_0_0_2_2_2_2,
    psi_cert_0_0_0_2,
    psi_cert_2_0_0_2_2_2,
    psi_cert_0_0_0_2_2,
    psi_cert_2_0_0_2_2,
    psi_cert_0_0_0_2_2_2,
    psi_cert_2_0_0_2,
    psi_cert_0_0_0_2_2_2_2,
    psi_cert_2_0_0,
    psi_cert_1_0_0,
    psi_cert_1_0_0_2_2_2_2,
    psi_cert_1_0_0_2,
    psi_cert_1_0_0_2_2_2,
    psi_cert_1_0_0_2_2]




end WP
