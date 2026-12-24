import Papers.WP.Proof.Intersection.KdV.GenusKdV.Basic

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem tauPsi_dimension_of_ne_zero (g : ℕ) (L : List ℤ) (h : tauPsi g L≠0) :
    L.sum=3*(g:ℤ)-3+L.length := by
  by_contra hd
  exact h (tauPsi_vanish g L (Or.inr (Or.inr hd)))

theorem weighted_tauPsi_of_wrong_dimension (g : ℕ) (L : List ℤ)
    (hd : L.sum≠3*(g:ℤ)-3+L.length) : WP.weighted tauPsi g L=0 := by
  rw [WP.weighted, tauPsi_vanish g L (Or.inr (Or.inr hd)), mul_zero]

/-- Every term in the original genus DVV right-hand side vanishes outside the
original dimension. No sign or stability condition on the labels is needed. -/
theorem tauPsi_dvvRHS_of_wrong_dimension (g p : ℕ) (L : List ℤ)
    (hd : ((p:ℤ)::L).sum≠3*(g:ℤ)-3+((p:ℤ)::L).length) :
    WP.dvvRHS tauPsi g p L=0 := by
  have hm : (∑ j ∈ Finset.range L.length,
      (2*(L[j]!:ℝ)+1)*WP.weighted tauPsi g (((p:ℤ)+L[j]!-1)::L.eraseIdx j))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [weighted_tauPsi_of_wrong_dimension, mul_zero]
    intro he
    apply hd
    rw [merger_sum] at he
    have hl := List.length_eraseIdx_of_lt hj'
    simp only [List.length_cons] at he ⊢
    omega
    exact hj'
  have hh : (if g=0 then 0 else (1/2:ℝ)*∑ i ∈ Finset.range (p-1),
      WP.weighted tauPsi (g-1) ((i:ℤ)::((p:ℤ)-2-i)::L))=0 := by
    split_ifs with hg
    · rfl
    · suffices hz : (∑ i ∈ Finset.range (p-1),
          WP.weighted tauPsi (g-1) ((i:ℤ)::((p:ℤ)-2-i)::L))=0 by rw [hz,mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      apply weighted_tauPsi_of_wrong_dimension
      intro he
      apply hd
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at he ⊢
      omega
  have hs : (∑ i ∈ Finset.range (p-1), ∑ j ∈ Finset.range (g+1),
      ∑ I ∈ (Finset.range L.length).powerset,
        WP.weighted tauPsi j ((i:ℤ)::WP.selected L I)*
        WP.weighted tauPsi (g-j)
          (((p:ℤ)-2-i)::WP.selected L ((Finset.range L.length)\I)))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro I hI
    let A := (i:ℤ)::WP.selected L I
    let B := ((p:ℤ)-2-i)::WP.selected L ((Finset.range L.length)\I)
    change WP.weighted tauPsi j A*WP.weighted tauPsi (g-j) B=0
    by_cases hA : tauPsi j A=0
    · simp only [WP.weighted, hA, mul_zero, zero_mul]
    by_cases hB : tauPsi (g-j) B=0
    · simp only [WP.weighted, hB, mul_zero]
    have hdA := tauPsi_dimension_of_ne_zero j A hA
    have hdB := tauPsi_dimension_of_ne_zero (g-j) B hB
    have hj' := Finset.mem_range.mp hj
    have hsum := WP.selected_partition_sum L I
    have hlen := WP.selected_partition_length L I
    exfalso
    apply hd
    dsimp only [A,B] at hdA hdB
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hdA hdB ⊢
    omega
  change _+_+(1/2:ℝ)*_=0
  rw [hm,hh,hs]
  ring

end WP.Analysis.DifferentialPolynomials
