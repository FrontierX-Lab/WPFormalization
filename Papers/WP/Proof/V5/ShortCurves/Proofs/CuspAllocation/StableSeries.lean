import Papers.WP.Proof.V5.ShortCurves.Proofs.CuspAllocation.WeightedSeries

noncomputable section
namespace WP.V5.Stage1.CuspAllocation
open Set

lemma gamma_choose_coefficient (k q : ℕ) :
    Real.Gamma (((k+1 : ℕ) : ℝ)+(q : ℝ))/(q.factorial : ℝ) =
      Real.Gamma ((k+1 : ℕ) : ℝ)*((q+k).choose k : ℝ) := by
  have harg : ((k+1 : ℕ) : ℝ)+(q : ℝ) = ((q+k : ℕ) : ℝ)+1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial, Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial, Nat.cast_choose ℝ (show k ≤ q+k by omega),
    show q+k-k=q by omega]
  field_simp

lemma stable_gamma_series (h : ℕ) (hh : 1 ≤ h) (z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) :
    (∑' q : ℕ, Real.Gamma ((h : ℝ)+q)/(q.factorial : ℝ)*z^q) =
      Real.Gamma (h : ℝ)*(1-z)^(-(h : ℤ)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hn : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have he (q : ℕ) : Real.Gamma (((k+1 : ℕ) : ℝ)+(q : ℝ))/(q.factorial : ℝ)*z^q =
      Real.Gamma ((k+1 : ℕ) : ℝ)*(((q+k).choose k : ℝ)*z^q) := by
    rw [gamma_choose_coefficient]
    ring
  simp only [Nat.succ_eq_add_one, he]
  rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k hn]
  simp only [zpow_neg, zpow_natCast, one_div]

end WP.V5.Stage1.CuspAllocation
