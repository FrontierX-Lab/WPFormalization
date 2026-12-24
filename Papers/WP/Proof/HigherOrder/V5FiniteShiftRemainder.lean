import Papers.WP.Proof.HigherOrder.V5LinearShiftRemainder

/-! The original finite complexityShift, with a single order weight and
one exponential cost in the actual loss. This is an algebraic error estimate,
not a completed geometric remainder hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma finite_shift_truncation_single_weight (f : Series) (e : ℕ → ℝ) (q L : ℕ)
    (hq : q ≤ L) (c r S h κ : ℝ) (hr : 0 ≤ r) (hc : |c| ≤ r)
    (hS : (L : ℝ) ≤ S) (hh : 0 < h) (hrh : 2 * r ≤ h) (hL : (L : ℝ) / h ≤ κ)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i : ℕ, i < q → |PowerSeries.coeff i f| ≤ e i * S ^ i) :
    |truncationValue f q (1 / (h - c)) - truncationValue (complexityShift c f) q (1 / h)| ≤
      (Real.exp ((2 * κ + 1) * r) * S ^ q / h ^ q) * (∑ i ∈ Finset.range q, e i) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hhc : 0 < h - c := by linarith [le_abs_self c, abs_nonneg c]
  have ht : (1 / h) / (1 - c * (1 / h)) = 1 / (h - c) := by field_simp [hh.ne', hhc.ne']
  have hdef := exact_shift_truncation_defect f c (1 / h) q
  rw [ht] at hdef
  rw [hdef]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range q, (Real.exp ((2 * κ + 1) * r) * S ^ q / h ^ q) * e i := by
      apply Finset.sum_le_sum
      intro i hi
      have hiq : i < q := Finset.mem_range.mp hi
      have hp := inverse_linear_power_truncation_error_single_weight i (q - i) L (by omega) (by omega)
        c r S h κ hr hc hS hh hrh hL
      have hcoef : |PowerSeries.coeff i f| * |1 / h| ^ i ≤ e i * S ^ i / h ^ i := by
        rw [abs_of_pos (one_div_pos.mpr hh)]
        convert mul_le_mul_of_nonneg_right (hf i hiq) (pow_nonneg (one_div_pos.mpr hh).le i) using 1 <;>
          rw [div_pow, one_pow] <;> ring
      rw [abs_mul, abs_mul, abs_pow]
      simp only [mul_one_div]
      have hs : S ^ i * S ^ (q - i) = S ^ q := by rw [← pow_add, Nat.add_sub_of_le hiq.le]
      have hhq : h ^ i * h ^ (q - i) = h ^ q := by rw [← pow_add, Nat.add_sub_of_le hiq.le]
      apply (mul_le_mul hcoef hp (abs_nonneg _) (div_nonneg (mul_nonneg (he i) (pow_nonneg hS0 _)) (pow_nonneg hh.le _))).trans_eq
      calc
        _ = Real.exp ((2 * κ + 1) * r) * e i * (S ^ i * S ^ (q - i)) / (h ^ i * h ^ (q - i)) := by ring
        _ = _ := by rw [hs, hhq]; ring
    _ = _ := by rw [Finset.mul_sum]

lemma actual_shifted_remainder_single_weight (x E : ℝ) (f : Series) (e : ℕ → ℝ) (q L : ℕ)
    (hq : q ≤ L) (c r S h κ : ℝ) (hr : 0 ≤ r) (hc : |c| ≤ r)
    (hS : (L : ℝ) ≤ S) (hh : 0 < h) (hrh : 2 * r ≤ h) (hL : (L : ℝ) / h ≤ κ)
    (hE : 0 ≤ E) (he : ∀ i, 0 ≤ e i) (hf : ∀ i : ℕ, i < q → |PowerSeries.coeff i f| ≤ e i * S ^ i)
    (hx : |x - truncationValue f q (1 / (h - c))| ≤ E * S ^ q / (h - c) ^ q) :
    |x - truncationValue (complexityShift c f) q (1 / h)| ≤
      (Real.exp ((2 * κ + 1) * r) * S ^ q / h ^ q) * (E + ∑ i ∈ Finset.range q, e i) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hden := shifted_denominator_linear_bound q L hq c r h κ hr hc hh hrh hL
  have hexp : Real.exp (2 * κ * r) ≤ Real.exp ((2 * κ + 1) * r) := Real.exp_le_exp.mpr (by nlinarith only [hr])
  have hd := hden.trans (div_le_div_of_nonneg_right hexp (pow_nonneg hh.le _))
  have hx' : |x - truncationValue f q (1 / (h - c))| ≤
      (Real.exp ((2 * κ + 1) * r) * S ^ q / h ^ q) * E := by
    apply hx.trans
    calc
      _ = E * S ^ q * (1 / (h - c) ^ q) := by ring
      _ ≤ E * S ^ q * (Real.exp ((2 * κ + 1) * r) / h ^ q) :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg hE (pow_nonneg hS0 _))
      _ = _ := by ring
  have ht := finite_shift_truncation_single_weight f e q L hq c r S h κ hr hc hS hh hrh hL he hf
  exact (abs_sub_le x (truncationValue f q (1 / (h - c)))
    (truncationValue (complexityShift c f) q (1 / h))).trans ((add_le_add hx' ht).trans_eq (by ring))

#print axioms finite_shift_truncation_single_weight
#print axioms actual_shifted_remainder_single_weight
end WP.HigherOrder.V5
