import Papers.WP.Proof.Intersection.KdV.GenusKdV.Weights

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem doubleWeight_lowered_normalization (L : List ℤ) (j : ℕ)
    (hj : j<L.length) (hk : 0<L[j]!) :
    (2*(L[j]! : ℝ)+1)*WP.doubleWeight ((L[j]!-1)::L.eraseIdx j)=WP.doubleWeight L := by
  have he : L[j]!.toNat=(L[j]!-1).toNat+1 := by omega
  have hc : ((L[j]!-1).toNat:ℝ)=(L[j]!:ℝ)-1 := by
    exact_mod_cast (by omega : (((L[j]!-1).toNat:ℕ):ℤ)=L[j]!-1)
  rw [WP.doubleWeight_label_erase L j hj, WP.doubleWeight_cons, he, WP.oddFactorial_succ]
  push_cast
  rw [hc]
  ring

/-- The zero pivot in weighted DVV is exactly the proved string equation,
including its negative descendant convention. -/
theorem tauPsi_dvv_zero_of_dimension (g : ℕ) (L : List ℤ)
    (hL : ∀ k ∈ L, 0≤k) (hc : 2≤WP.complexity g (L.length+1))
    (hdim : (0::L).sum=3*(g:ℤ)-3+(0::L).length) :
    WP.weighted tauPsi g (0::L)=WP.dvvRHS tauPsi g 0 L := by
  have hb : L≠[0,0] := by
    intro he
    subst L
    norm_num at hdim
    simp only [WP.complexity] at hc
    norm_num at hc
    omega
  have h := tauCorrelator_string L hL
  rw [ite_eq_right hb, add_zero] at h
  rw [WP.weighted, tauPsi_eq_of_dimension g (0::L) hdim, WP.doubleWeight_cons]
  norm_num only [Int.toNat_zero, WP.oddFactorial, Finset.prod_range_one, zero_mul,
    zero_add, Nat.cast_one, one_mul]
  rw [h, Finset.mul_sum]
  simp only [WP.dvvRHS, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero,
    ite_self, add_zero, Nat.cast_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hk : 0≤L[j]! := hL _ (by simp [hj'])
  have hd := WP.merger_dimension g 0 L hdim j hj'
  simp only [zero_add] at hd
  rw [WP.weighted, tauPsi_eq_of_dimension g _ hd]
  by_cases hz : L[j]! = 0
  · simp only [hz, zero_sub, tauCorrelator_negative_one_cons, mul_zero]
  · rw [← mul_assoc, doubleWeight_lowered_normalization L j hj' (by omega)]

end WP.Analysis.DifferentialPolynomials
