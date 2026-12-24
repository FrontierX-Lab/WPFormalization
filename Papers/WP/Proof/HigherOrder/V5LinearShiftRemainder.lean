import Papers.WP.Proof.HigherOrder.ShiftRemainder

/-! Actual finite complexity shifts with linear L/h control. No L²/h condition
is assumed. The exponential loss depends on the actual loss r, once. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma shifted_denominator_linear_bound (q L : ℕ) (hq : q ≤ L) (c r h κ : ℝ)
    (hr : 0 ≤ r) (hc : |c| ≤ r) (hh : 0 < h) (hrh : 2 * r ≤ h) (hL : (L : ℝ) / h ≤ κ) :
    1 / (h - c) ^ q ≤ Real.exp (2 * κ * r) / h ^ q := by
  have hcden : 0 < h - |c| := by linarith [abs_nonneg c]
  have hx0 : 0 ≤ |c| / h := div_nonneg (abs_nonneg c) hh.le
  have hxhalf : |c| / h ≤ 1 / 2 := (div_le_iff₀ hh).mpr (by linarith)
  have hqR : (q : ℝ) ≤ L := by exact_mod_cast hq
  have hqr : (q : ℝ) * (|c| / h) ≤ κ * r := by
    have h1 := mul_le_mul hqR hc (abs_nonneg c) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    have h2 := div_le_div_of_nonneg_right h1 hh.le
    have h3 := mul_le_mul_of_nonneg_right hL hr
    calc
      _ = ((q : ℝ) * |c|) / h := by ring
      _ ≤ ((L : ℝ) * r) / h := h2
      _ = ((L : ℝ) / h) * r := by ring
      _ ≤ _ := h3
  have hE : 1 / (1 - |c| / h) ^ q ≤ Real.exp (2 * κ * r) :=
    (inverse_one_sub_pow_le_exp (|c| / h) hx0 hxhalf q).trans (Real.exp_le_exp.mpr (by nlinarith))
  have hf : h - |c| = h * (1 - |c| / h) := by field_simp [hh.ne']
  calc
    _ ≤ 1 / (h - |c|) ^ q := one_div_le_one_div_of_le (pow_pos hcden _)
      (pow_le_pow_left₀ hcden.le (by linarith [le_abs_self c]) _)
    _ = (1 / (1 - |c| / h) ^ q) / h ^ q := by rw [hf, mul_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hE (pow_nonneg hh.le _)

lemma inverse_linear_power_truncation_error_single_weight (i q L : ℕ)
    (hq : 1 ≤ q) (hi : i + q ≤ L) (c r S h κ : ℝ)
    (hr : 0 ≤ r) (hc : |c| ≤ r) (hS : (L : ℝ) ≤ S)
    (hh : 0 < h) (hrh : 2 * r ≤ h) (hL : (L : ℝ) / h ≤ κ) :
    |1 / (1 - c / h) ^ i - truncationValue (((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹) ^ i) q (1 / h)| ≤
      Real.exp ((2 * κ + 1) * r) * S ^ q / h ^ q := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  by_cases hi0 : i = 0
  · subst i
    rw [pow_zero, pow_zero, truncationValue_one q hq]
    simp only [div_one, sub_self, abs_zero]
    positivity
  have hi1 : 1 ≤ i := by omega
  have hx : |c / h| < 1 := by rw [abs_div, abs_of_pos hh]; exact (div_lt_one hh).mpr (by linarith [abs_nonneg c])
  have he := inverse_one_sub_truncation_error i q hi1 (c / h) hx
  have htrunc : truncationValue (((1 - PowerSeries.C c * PowerSeries.X : Series)⁻¹) ^ i) q (1 / h) =
      ∑ k ∈ Finset.range q, (Nat.choose (i + k - 1) k : ℝ) * (c / h) ^ k := by
    unfold truncationValue
    apply Finset.sum_congr rfl
    intro k hk
    rw [inverse_linear_pow_coeff c i k hi1, div_pow, one_pow, div_pow]
    ring
  rw [← htrunc, abs_div, abs_of_pos hh] at he
  have hE : 1 / (1 - |c| / h) ^ (i + q) ≤ Real.exp (2 * κ * r) := by
    have hx0 : 0 ≤ |c| / h := div_nonneg (abs_nonneg c) hh.le
    have hxhalf : |c| / h ≤ 1 / 2 := (div_le_iff₀ hh).mpr (by linarith)
    have hIq : ((i + q : ℕ) : ℝ) ≤ L := by exact_mod_cast hi
    have hmul := mul_le_mul hIq hc (abs_nonneg c) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    have hdiv := div_le_div_of_nonneg_right hmul hh.le
    have hκ := mul_le_mul_of_nonneg_right hL hr
    have halloc : ((i + q : ℕ) : ℝ) * (|c| / h) ≤ κ * r := by
      calc
        _ = (((i + q : ℕ) : ℝ) * |c|) / h := by ring
        _ ≤ ((L : ℝ) * r) / h := hdiv
        _ = ((L : ℝ) / h) * r := by ring
        _ ≤ _ := hκ
    exact (inverse_one_sub_pow_le_exp (|c| / h) hx0 hxhalf (i + q)).trans
      (Real.exp_le_exp.mpr (by nlinarith only [halloc]))
  have hchoose : (Nat.choose (i + q - 1) q : ℝ) ≤ S ^ q / (q.factorial : ℝ) := by
    apply (Nat.choose_le_pow_div q (i + q - 1)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast (show i + q - 1 ≤ L by omega) : ((i + q - 1 : ℕ) : ℝ) ≤ L).trans hS) q
  have hpre : (Nat.choose (i + q - 1) q : ℝ) * (|c| / h) ^ q ≤ S ^ q / h ^ q * Real.exp r := by
    calc
      _ ≤ (S ^ q / (q.factorial : ℝ)) * (r / h) ^ q :=
        mul_le_mul hchoose (pow_le_pow_left₀ (div_nonneg (abs_nonneg c) hh.le)
          (div_le_div_of_nonneg_right hc hh.le) q) (pow_nonneg (div_nonneg (abs_nonneg c) hh.le) _)
          (by positivity)
      _ = (S ^ q / h ^ q) * (r ^ q / (q.factorial : ℝ)) := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp r hr q) (by positivity)
  have hbase : 0 < 1 - |c| / h := by
    have hxhalf : |c| / h ≤ 1 / 2 := (div_le_iff₀ hh).mpr (by linarith)
    linarith
  calc
    _ ≤ ((Nat.choose (i + q - 1) q : ℝ) * (|c| / h) ^ q) * (1 / (1 - |c| / h) ^ (i + q)) := by simpa only [div_eq_mul_inv, one_mul] using he
    _ ≤ (S ^ q / h ^ q * Real.exp r) * Real.exp (2 * κ * r) :=
      mul_le_mul hpre hE (one_div_pos.mpr (pow_pos hbase _)).le (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      have hex : r + 2 * κ * r = (2 * κ + 1) * r := by ring
      rw [hex]
      ring

#print axioms shifted_denominator_linear_bound
#print axioms inverse_linear_power_truncation_error_single_weight
end WP.HigherOrder.V5
