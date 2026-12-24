import Papers.WP.Proof.HigherOrder.V5SingleWeightShift
import Papers.WP.Proof.HigherOrder.RatioFactorBounds

/-! Finite real scalar shifts keep one order weight, at an exponential cost
in the actual topology loss. No convergence or remainder hypothesis occurs. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma inverse_linear_pow_coeff_loss_weight (c r S : ℝ) (a q L : ℕ)
    (hr : 0 ≤ r) (hc : |c| ≤ r) (hS : (L : ℝ) ≤ S) (haq : a + q ≤ L) :
    |PowerSeries.coeff q (((1 - C c * PowerSeries.X : Series)⁻¹) ^ a)| ≤
      S ^ q * Real.exp r := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  by_cases ha : a = 0
  · subst a
    cases q with
    | zero => simpa using Real.one_le_exp hr
    | succ q => simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, abs_zero]; positivity
  · have hb := inverse_linear_pow_coeff_bound c r a q (by omega) hc
    have hpow : (((a + q : ℕ) : ℝ) * r) ^ q ≤ (S * r) ^ q := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right ((show ((a + q : ℕ) : ℝ) ≤ L by exact_mod_cast haq).trans hS) hr
    calc
      _ ≤ (S * r) ^ q / (q.factorial : ℝ) := hb.trans (div_le_div_of_nonneg_right hpow (by positivity))
      _ = S ^ q * (r ^ q / (q.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp r hr q) (pow_nonneg hS0 _)

lemma complexityShift_coeff_loss_weight (c r S : ℝ) (f : Series) (e : ℕ → ℝ)
    (K L : ℕ) (hr : 0 ≤ r) (hc : |c| ≤ r) (hS : (L : ℝ) ≤ S) (hKL : K ≤ L)
    (he : ∀ i, 0 ≤ e i)
    (hf : ∀ i ≤ K, |PowerSeries.coeff i f| ≤ e i * S ^ i) :
    |PowerSeries.coeff K (complexityShift c f)| ≤
      (S ^ K * Real.exp r) * ∑ i ∈ Finset.range (K + 1), e i := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  rw [complexityShift_coeff_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (K + 1), (S ^ K * Real.exp r) * e i := by
      apply Finset.sum_le_sum
      intro i hi
      have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
      rw [abs_mul]
      have hd := inverse_linear_pow_coeff_loss_weight c r S i (K - i) L hr hc hS (by omega)
      apply (mul_le_mul (hf i hiK) hd (abs_nonneg _) (mul_nonneg (he i) (pow_nonneg hS0 _))).trans_eq
      have hp : S ^ i * S ^ (K - i) = S ^ K := by rw [← pow_add, Nat.add_sub_of_le hiK]
      calc
        _ = (S ^ i * S ^ (K - i)) * Real.exp r * e i := by ring
        _ = _ := by rw [hp]
    _ = _ := by rw [Finset.mul_sum]

lemma finite_geometric_budget_succ (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℕ) :
    (∑ i ∈ Finset.range (K + 1), C * B ^ i) ≤ (2 * C) * (2 * max B 1) ^ K := by
  let R := max B 1
  have hR : 1 ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := by linarith
  have hterm (i : ℕ) (hi : i ∈ Finset.range (K + 1)) : C * B ^ i ≤ C * R ^ K := by
    have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hB (le_max_left _ _) i).trans (pow_le_pow_right₀ hR hiK)) hC
  apply (Finset.sum_le_sum hterm).trans
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ (K + 1) := by exact_mod_cast Nat.le_of_lt (K + 1).lt_two_pow_self
  apply (mul_le_mul_of_nonneg_right hn (mul_nonneg hC (pow_nonneg hR0 K))).trans_eq
  dsimp [R]
  rw [mul_pow, pow_succ]
  ring

lemma finite_geometric_budget (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (q : ℕ) :
    (∑ i ∈ Finset.range q, C * B ^ i) ≤ C * (2 * max B 1) ^ q := by
  cases q with
  | zero => simp [hC]
  | succ q =>
    apply (finite_geometric_budget_succ C B hC hB q).trans
    rw [pow_succ]
    have hmax := le_max_right B 1
    have hb : 0 ≤ (2 * max B 1) ^ q := by positivity
    have htwo : 2 ≤ 2 * max B 1 := by linarith
    convert mul_le_mul_of_nonneg_left htwo (mul_nonneg hC hb) using 1 <;> ring

end WP.HigherOrder.V5
