import Papers.WP.Proof.Intersection.KdV.GenusKdV.PositiveSupport

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem tauCorrelator_support_zero_step (L : List ℤ)
    (hL : ∀ k ∈ L, 0 ≤ k) (hbad : ¬hasStableGenus (0::L))
    (ih : ∀ K : List ℤ, (∀ k ∈ K, 0 ≤ k) →
      K.sum < (0::L).sum → ¬hasStableGenus K → tauCorrelator K=0) :
    tauCorrelator (0::L)=0 := by
  rw [tauCorrelator_string L hL]
  have hbase : L ≠ [0,0] := by
    intro he
    subst L
    exact hbad hasStableGenus_base_zero
  rw [ite_eq_right hbase, add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hdj : 0 ≤ L[j]! := hL _ (by simp [hj'])
  by_cases hz : L[j]! = 0
  · simp only [hz, zero_sub, tauCorrelator_negative_one_cons]
  · have hK : ∀ k ∈ (L[j]!-1)::L.eraseIdx j, 0 ≤ k := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · exact nonnegative_eraseIdx L hL j hj' k hk
    apply ih _ hK
    · have hs := merger_sum 0 L j hj'
      simp only [zero_add] at hs
      omega
    · intro h
      apply hbad
      apply hasStableGenus_of_merger 0 L j hj'
      simpa only [zero_add] using h

/-- Stable genus support follows from the actual string and DVV equations by
strong induction on the nonnegative total descendant index. -/
theorem tauCorrelator_vanish_of_not_hasStableGenus (L : List ℤ)
    (hL : ∀ k ∈ L, 0 ≤ k) (hbad : ¬hasStableGenus L) : tauCorrelator L=0 := by
  have aux : ∀ m : ℕ, ∀ L : List ℤ, L.sum.toNat=m →
      (∀ k ∈ L, 0 ≤ k) → ¬hasStableGenus L → tauCorrelator L=0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro L hm hL hbad
      have hrec : ∀ K : List ℤ, (∀ k ∈ K, 0 ≤ k) → K.sum<L.sum →
          ¬hasStableGenus K → tauCorrelator K=0 := by
        intro K hK hlt hb
        apply ih K.sum.toNat (by rw [← hm]; exact sum_toNat_lt_of_sum_lt K L hK hlt)
          K rfl hK hb
      cases L with
      | nil => exact tauCorrelator_nil
      | cons p L =>
        have hp : 0 ≤ p := hL p (by simp)
        have htail : ∀ k ∈ L, 0 ≤ k := fun k hk => hL k (by simp [hk])
        by_cases hz : p=0
        · subst p
          exact tauCorrelator_support_zero_step L htail hbad hrec
        · have hpNat : p.toNat ≠ 0 := by omega
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpNat
          have he : p=((n+1:ℕ):ℤ) := by omega
          subst p
          exact tauCorrelator_support_positive_step n L htail hbad hrec
  exact aux L.sum.toNat L rfl hL hbad

/-- Every nonzero actual tau coefficient has one stable natural genus. No
nonnegativity or finite-variable hypothesis is imposed on its signed labels. -/
theorem tauCorrelator_support (L : List ℤ) (h : tauCorrelator L ≠ 0) :
    hasStableGenus L := by
  by_contra hbad
  apply h
  apply tauCorrelator_vanish_of_not_hasStableGenus L _ hbad
  intro k hk
  by_contra hneg
  exact h (tauCorrelator_neg_label L ⟨k, hk, by omega⟩)

end WP.Analysis.DifferentialPolynomials
