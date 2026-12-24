import Papers.WP.Proof.HigherOrder.V5FiniteShiftRemainder
import Papers.WP.Proof.HigherOrder.LinearRemainderAlgebra

/-! The genuine loss-one prefactor preserves S^(L-1), using only linear L/h.
This is the exact shifted atom used by merger and handle. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_loss_one_shifted_remainder_single_weight (x a E : ℝ) (f : Series) (e : ℕ → ℝ)
    (L : ℕ) (hL1 : 1 ≤ L) (c r S h κ : ℝ) (hr : 0 ≤ r) (hc : |c| ≤ r)
    (hS : (L : ℝ) ≤ S) (hh : 0 < h) (hrh : 2 * r ≤ h) (hL : (L : ℝ) / h ≤ κ)
    (hE : 0 ≤ E) (he : ∀ i, 0 ≤ e i)
    (hf : ∀ i : ℕ, i < L - 1 → |PowerSeries.coeff i f| ≤ e i * S ^ i)
    (hx : |x - truncationValue f (L - 1) (1 / (h - c))| ≤ E * S ^ (L - 1) / (h - c) ^ (L - 1)) :
    |a / (h - c) * x - truncationValue (PowerSeries.C a * complexityShift c (PowerSeries.X * f)) L (1 / h)| ≤
      |a| * Real.exp ((2 * κ + 1) * r) * S ^ (L - 1) / h ^ L * (E + ∑ i ∈ Finset.range (L - 1), e i) := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hSp : 0 < S := by linarith
  have hhc : 0 < h - c := by linarith [le_abs_self c, abs_nonneg c]
  have hpow : S ^ L = S ^ (L - 1) * S := by rw [← pow_succ]; congr 1; omega
  have hpowh : (h - c) ^ L = (h - c) ^ (L - 1) * (h - c) := by rw [← pow_succ]; congr 1; omega
  let ee : ℕ → ℝ := fun i => if i = 0 then 0 else e (i - 1) / S
  have hee (i : ℕ) : 0 ≤ ee i := by
    dsimp [ee]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (he _) hSp.le
  have hff (i : ℕ) (hi : i < L) : |PowerSeries.coeff i (PowerSeries.X * f)| ≤ ee i * S ^ i := by
    by_cases hi0 : i = 0
    · subst i
      simp [ee, PowerSeries.coeff_zero_eq_constantCoeff]
    · have hi1 : 1 ≤ i := by omega
      have hcX := PowerSeries.coeff_X_pow_mul f 1 (i - 1)
      simp only [pow_one, Nat.sub_add_cancel hi1] at hcX
      rw [hcX]
      dsimp only [ee]
      rw [if_neg hi0]
      have hiPow : S ^ i = S ^ (i - 1) * S := by rw [← pow_succ]; congr 1; omega
      exact (hf (i - 1) (by omega)).trans_eq (by rw [hiPow]; field_simp)
  have hxx : |x / (h - c) - truncationValue (PowerSeries.X * f) L (1 / (h - c))| ≤
      (E / S) * S ^ L / (h - c) ^ L := by
    rw [truncationValue_X_mul _ _ hL1]
    have heq : x / (h - c) - (1 / (h - c)) * truncationValue f (L - 1) (1 / (h - c)) =
        (x - truncationValue f (L - 1) (1 / (h - c))) / (h - c) := by ring
    rw [heq, abs_div, abs_of_pos hhc]
    exact (div_le_div_of_nonneg_right hx hhc.le).trans_eq (by rw [hpow, hpowh]; field_simp)
  have hb := actual_shifted_remainder_single_weight (x / (h - c)) (E / S) (PowerSeries.X * f) ee L L le_rfl
    c r S h κ hr hc hS hh hrh hL (by positivity) hee hff hxx
  have hsum : (∑ i ∈ Finset.range L, ee i) = (∑ i ∈ Finset.range (L - 1), e i) / S := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    simp only [ee, if_pos rfl, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, add_zero]
    rw [Finset.sum_div]
  rw [hsum] at hb
  rw [truncationValue_C_mul]
  have heq : a / (h - c) * x - a * truncationValue (complexityShift c (PowerSeries.X * f)) L (1 / h) =
      a * (x / (h - c) - truncationValue (complexityShift c (PowerSeries.X * f)) L (1 / h)) := by ring
  rw [heq, abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg a)).trans_eq (by rw [hpow]; field_simp)

#print axioms actual_loss_one_shifted_remainder_single_weight
end WP.HigherOrder.V5
