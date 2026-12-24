import Papers.WP.Proof.Tight.SeparatingGamma

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SourceFactorial
open WP.TightSeparating

/-- The source's factorial comparison, including the possible single
factorial surplus of the leading two-carrier tree. All exponents are signed. -/
lemma finite_factorial_deficit_bound (g K : ℕ) (hg : 2 ≤ g)
    (hlo : g ≤ K+1) (hhi : K ≤ 2*g-1) :
    (K.factorial : ℝ) / ((2*g-2).factorial : ℝ) ≤
      2 * (g : ℝ)^((K : ℤ)-((2*g-2 : ℕ) : ℤ)) := by
  have hgp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  by_cases hK : K ≤ 2*g-2
  · let t := 2*g-2-K
    have he : K+t = 2*g-2 := by dsimp only [t];omega
    have hexp : (K : ℤ)-((2*g-2 : ℕ) : ℤ) = -(t : ℤ) := by
      dsimp only [t]
      rw [Int.ofNat_sub hK]
      omega
    have hratio := factorial_ratio_le_inverse_power K t
    rw [he] at hratio
    have hbase : (g : ℝ) ≤ ((K+1 : ℕ) : ℝ) := by exact_mod_cast hlo
    have hpower := pow_le_pow_left₀ hgp.le hbase t
    have hinv := one_div_le_one_div_of_le (pow_pos hgp t) hpower
    have hbound : (K.factorial : ℝ) / ((2*g-2).factorial : ℝ) ≤ (g : ℝ)^(-(t : ℤ)) := by
      rw [zpow_neg,zpow_natCast]
      simpa only [one_div] using hratio.trans hinv
    rw [hexp]
    exact hbound.trans (by have hp := (zpow_pos hgp (-(t : ℤ))).le;linarith)
  · have he : K = (2*g-2)+1 := by omega
    have hratio : (K.factorial : ℝ) / ((2*g-2).factorial : ℝ) = (K : ℝ) := by
      rw [he,Nat.factorial_succ,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
    have hexp : (K : ℤ)-((2*g-2 : ℕ) : ℤ) = 1 := by
      rw [he,Nat.cast_add,Nat.cast_one]
      omega
    rw [hratio,hexp,zpow_one]
    have hKr : (K : ℝ) ≤ 2*(g : ℝ)-1 := by
      have hc : (K : ℝ) ≤ ((2*g-1 : ℕ) : ℝ) := by exact_mod_cast hhi
      simpa only [Nat.cast_sub (by omega : 1 ≤ 2*g),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hc
    linarith

end WP.V5.Stage1.SourceFactorial
