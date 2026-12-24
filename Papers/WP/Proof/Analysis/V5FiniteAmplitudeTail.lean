import Mathlib

noncomputable section
namespace WP.Analysis.V5

/-- Literal finite amplitude multiplier used after factoring the leading exponential. -/
def finiteOriginMultiplier (A : ℕ → ℂ → ℂ) (h : ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (K+1), (h:ℂ)⁻¹^j*A j z

lemma finite_origin_multiplier_split (A : ℕ → ℂ → ℂ) (h : ℝ) (K : ℕ) (hK : 1 ≤ K) (z : ℂ) :
    finiteOriginMultiplier A h K z = A 0 z+A 1 z/(h:ℂ)+
      ∑ n ∈ Finset.range (K-1), (h:ℂ)⁻¹^(n+2)*A (n+2) z := by
  unfold finiteOriginMultiplier
  rw [show K+1=(K-1+1)+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one,Nat.add_assoc]
  ring

lemma finite_amplitude_tail_norm (A : ℕ → ℂ → ℂ) (h : ℝ) (hh : 1 ≤ h) (K : ℕ)
    (z : ℂ) (B : ℕ → ℝ) (hB : ∀ n ∈ Finset.range (K-1), 0 ≤ B n)
    (hA : ∀ n ∈ Finset.range (K-1), ‖A (n+2) z‖ ≤ B n) :
    ‖∑ n ∈ Finset.range (K-1), (h:ℂ)⁻¹^(n+2)*A (n+2) z‖ ≤
      (∑ n ∈ Finset.range (K-1), B n)/h^2 := by
  have hhp : 0 < h := zero_lt_one.trans_le hh
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hhp,inv_pow]
  calc
    _ = ‖A (n+2) z‖/h^(n+2) := by rw [div_eq_mul_inv];ring
    _ ≤ B n/h^(n+2) := div_le_div_of_nonneg_right (hA n hn) (by positivity)
    _ ≤ B n/h^2 := div_le_div_of_nonneg_left (hB n hn) (by positivity)
      (pow_le_pow_right₀ hh (by omega))

end WP.Analysis.V5
