import Papers.WP.Proof.Intersection.KdV.GenusKdV.Weights

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem antiSum_eq_sum_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) :
    antiSum n f = ∑ i ∈ Finset.range n, f i (n-1-i) :=
  Fin.sum_univ_eq_sum_range (fun i => f i (n-1-i)) n

theorem weighted_correlatorMerger (g n : ℕ) (L : List ℤ)
    (hL : ∀ k ∈ L, 0≤k)
    (hdim : (((n+1:ℕ):ℤ)::L).sum=3*(g:ℤ)-3+(((n+1:ℕ):ℤ)::L).length) :
    WP.doubleWeight L*correlatorMerger n L =
      ∑ j ∈ Finset.range L.length, (2*(L[j]!:ℝ)+1)*
        WP.weighted tauPsi g ((((n+1:ℕ):ℤ)+L[j]!-1)::L.eraseIdx j) := by
  unfold correlatorMerger
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hk : 0≤L[j]! := hL _ (by simp [hj'])
  have he : ((L[j]!.toNat+n:ℕ):ℤ)=((n+1:ℕ):ℤ)+L[j]!-1 := by omega
  rw [WP.weighted, tauPsi_eq_of_dimension _ _ (WP.merger_dimension g _ L hdim j hj'), he,
    ← mul_assoc, ← doubleWeight_merged_normalization n L j hj' hk]
  ring

theorem weighted_correlatorHandle (g n : ℕ) (L : List ℤ)
    (hdim : (((n+1:ℕ):ℤ)::L).sum=3*(g:ℤ)-3+(((n+1:ℕ):ℤ)::L).length) :
    WP.doubleWeight L*correlatorHandle n L =
      if g=0 then 0 else ∑ i ∈ Finset.range n,
        WP.weighted tauPsi (g-1) ((i:ℤ)::(((n+1:ℕ):ℤ)-2-i)::L) := by
  unfold correlatorHandle
  rw [antiSum_eq_sum_range, Finset.mul_sum]
  by_cases hg : g=0
  · subst g
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp : ((n-1-i:ℕ):ℤ)=((n+1:ℕ):ℤ)-2-i := by omega
    have hz := eq_zero_of_negative_genus_dimension tauCorrelator tauCorrelator_support
      ((i:ℤ)::((n-1-i:ℕ):ℤ)::L) (by
        simp only [List.sum_cons, List.length_cons, Nat.cast_zero,
          Nat.cast_add, Nat.cast_one] at hdim ⊢
        omega)
    simp only [hz, mul_zero]
  · rw [ite_eq_right hg]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp : ((n-1-i:ℕ):ℤ)=((n+1:ℕ):ℤ)-2-i := by omega
    rw [WP.weighted, tauPsi_eq_of_dimension _ _ (WP.contraction_dimension g hg _ L hdim i),
      ← hp, doubleWeight_two_nat]
    ring

theorem weighted_correlatorSeparating (g n : ℕ) (L : List ℤ)
    (hdim : (((n+1:ℕ):ℤ)::L).sum=3*(g:ℤ)-3+(((n+1:ℕ):ℤ)::L).length) :
    WP.doubleWeight L*correlatorSeparating n L =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (g+1),
        ∑ I ∈ (Finset.range L.length).powerset,
          WP.weighted tauPsi j ((i:ℤ)::WP.selected L I)*
          WP.weighted tauPsi (g-j)
            ((((n+1:ℕ):ℤ)-2-i)::WP.selected L ((Finset.range L.length)\I)) := by
  unfold correlatorSeparating
  rw [antiSum_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hp : ((n-1-i:ℕ):ℤ)=((n+1:ℕ):ℤ)-2-i := by omega
  rw [WP.descendantConvolution]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  have hd : ((i:ℤ)::WP.selected L I).sum+
      (((n-1-i:ℕ):ℤ)::WP.selected L ((Finset.range L.length)\I)).sum =
      3*(g:ℤ)-6+((i:ℤ)::WP.selected L I).length+
        (((n-1-i:ℕ):ℤ)::WP.selected L ((Finset.range L.length)\I)).length := by
    have hs := WP.selected_partition_sum L I
    have hl := WP.selected_partition_length L I
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hdim ⊢
    omega
  have hs := tauPsi_sum_product g ((i:ℤ)::WP.selected L I)
    (((n-1-i:ℕ):ℤ)::WP.selected L ((Finset.range L.length)\I)) hd
  rw [hs]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← hp]
  unfold WP.weighted
  have hw := doubleWeight_split_nat i (n-1-i) L I
  linear_combination -hw *
    (tauPsi j ((i:ℤ)::WP.selected L I)*
      tauPsi (g-j) (((n-1-i:ℕ):ℤ)::WP.selected L ((Finset.range L.length)\I)))

/-- The exact weighted genus DVV equation on its dimension, for every positive
pivot. The central initial value is excluded precisely by the original
complexity condition. -/
theorem tauPsi_dvv_positive_of_dimension (g n : ℕ) (L : List ℤ)
    (hL : ∀ k ∈ L, 0≤k) (hc : 2≤WP.complexity g (L.length+1))
    (hdim : (((n+1:ℕ):ℤ)::L).sum=3*(g:ℤ)-3+(((n+1:ℕ):ℤ)::L).length) :
    WP.weighted tauPsi g (((n+1:ℕ):ℤ)::L)=WP.dvvRHS tauPsi g (n+1) L := by
  have hb : ¬(n=0 ∧ L=[]) := by
    rintro ⟨rfl, rfl⟩
    norm_num at hdim
    simp only [WP.complexity, List.length_nil] at hc
    omega
  have h := congrArg (fun x : ℝ => WP.doubleWeight L*x) (tauCorrelator_dvv n L hL)
  rw [ite_eq_right hb, add_zero] at h
  have hm := weighted_correlatorMerger g n L hL hdim
  have hh := weighted_correlatorHandle g n L hdim
  have hs := weighted_correlatorSeparating g n L hdim
  rw [WP.weighted, tauPsi_eq_of_dimension _ _ hdim, WP.doubleWeight_cons,
    Int.toNat_natCast, ← lenardScale_eq_oddFactorial]
  unfold WP.dvvRHS
  simp only [Nat.add_sub_cancel]
  by_cases hg : g=0
  · rw [ite_eq_left hg] at hh ⊢
    linear_combination h + hm + (1/2:ℝ)*hh + (1/2:ℝ)*hs
  · rw [ite_eq_right hg] at hh ⊢
    linear_combination h + hm + (1/2:ℝ)*hh + (1/2:ℝ)*hs

end WP.Analysis.DifferentialPolynomials
