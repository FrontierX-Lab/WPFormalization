import Papers.WP.Proof.Intersection.KdV.GenusKdV.Bookkeeping

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The positive-pivot support step uses the actual full DVV equation. Every
recursive coefficient has strictly smaller total descendant index. -/
theorem tauCorrelator_support_positive_step (n : ℕ) (L : List ℤ)
    (hL : ∀ k ∈ L, 0 ≤ k)
    (hbad : ¬hasStableGenus (((n+1:ℕ):ℤ)::L))
    (ih : ∀ K : List ℤ, (∀ k ∈ K, 0 ≤ k) →
      K.sum < ((((n+1:ℕ):ℤ)::L).sum) → ¬hasStableGenus K → tauCorrelator K=0) :
    tauCorrelator (((n+1:ℕ):ℤ)::L) = 0 := by
  have hm : correlatorMerger n L=0 := by
    unfold correlatorMerger
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hdj : 0 ≤ L[j]! := hL _ (by simp [hj'])
    let K : List ℤ := (((L[j]!.toNat+n:ℕ):ℤ)::L.eraseIdx j)
    have hK : ∀ k ∈ K, 0 ≤ k := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · positivity
      · exact nonnegative_eraseIdx L hL j hj' k hk
    have hp : (((L[j]!.toNat+n:ℕ):ℤ)) = ((n+1:ℕ):ℤ)+L[j]!-1 := by
      push_cast
      rw [Int.toNat_of_nonneg hdj]
      ring
    have hKs : K.sum < ((((n+1:ℕ):ℤ)::L).sum) := by
      dsimp only [K]
      rw [hp, merger_sum _ L j hj']
      omega
    have hKb : ¬hasStableGenus K := by
      intro h
      apply hbad
      apply hasStableGenus_of_merger _ L j hj'
      simpa only [K, hp] using h
    change _*tauCorrelator K=0
    rw [ih K hK hKs hKb, mul_zero]
  have hh : correlatorHandle n L=0 := by
    unfold correlatorHandle antiSum
    apply Finset.sum_eq_zero
    intro i hi
    let a : ℤ := (i:ℕ)
    let b : ℤ := (n-1-(i:ℕ):ℕ)
    have hp : a+b+2 = ((n+1:ℕ):ℤ) := by dsimp [a,b]; omega
    have hK : ∀ k ∈ a::b::L, 0 ≤ k := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Int.natCast_nonneg _
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact Int.natCast_nonneg _
        · exact hL k hk
    have hKs : (a::b::L).sum < ((((n+1:ℕ):ℤ)::L).sum) := by
      simp only [List.sum_cons]
      omega
    have hKb : ¬hasStableGenus (a::b::L) := by
      intro h
      apply hbad
      simpa only [hp] using hasStableGenus_of_handle a b L h
    change _*tauCorrelator (a::b::L)=0
    rw [ih _ hK hKs hKb, mul_zero]
  have hsep : correlatorSeparating n L=0 := by
    unfold correlatorSeparating antiSum
    apply Finset.sum_eq_zero
    intro i hi
    let a : ℤ := (i:ℕ)
    let b : ℤ := (n-1-(i:ℕ):ℕ)
    have hp : a+b+2 = ((n+1:ℕ):ℤ) := by dsimp [a,b]; omega
    suffices hz : WP.descendantConvolution (fun I => tauCorrelator (a::I))
        (fun I => tauCorrelator (b::I)) L=0 by
      change _ * WP.descendantConvolution (fun I => tauCorrelator (a::I))
        (fun I => tauCorrelator (b::I)) L=0
      rw [hz, mul_zero]
    unfold WP.descendantConvolution
    apply Finset.sum_eq_zero
    intro I hI
    let A := a::WP.selected L I
    let B := b::WP.selected L ((Finset.range L.length)\I)
    have hA : ∀ k ∈ A, 0 ≤ k := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Int.natCast_nonneg _
      · exact nonnegative_selected L hL I k hk
    have hB : ∀ k ∈ B, 0 ≤ k := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Int.natCast_nonneg _
      · exact nonnegative_selected L hL _ k hk
    have hlt := separating_sum_lt a b L I (Int.natCast_nonneg _) (Int.natCast_nonneg _) hL
    rw [hp] at hlt
    change tauCorrelator A*tauCorrelator B=0
    by_cases hgA : hasStableGenus A
    · have hgB : ¬hasStableGenus B := by
        intro hgB
        apply hbad
        simpa only [hp] using hasStableGenus_of_separating a b L I hgA hgB
      rw [ih B hB hlt.2 hgB, mul_zero]
    · rw [ih A hA hlt.1 hgA, zero_mul]
  have hbase : ¬(n=0 ∧ L=[]) := by
    rintro ⟨rfl, rfl⟩
    exact hbad hasStableGenus_base_one
  have h := tauCorrelator_dvv n L hL
  rw [hm, hh, hsep, ite_eq_right hbase] at h
  simp only [mul_zero, add_zero] at h
  have hn : (lenardScale (n+2) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lenardScale_pos (n+2))
  exact (mul_eq_zero.mp h).resolve_left hn

end WP.Analysis.DifferentialPolynomials
