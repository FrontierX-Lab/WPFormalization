import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Quantitative integer Stirling bounds

The stepwise Robbins bound in Mathlib telescopes to the sharp upper bound
`1 / (12 * n)` on the logarithmic error. The limiting constant is obtained from
Mathlib's proved Stirling formula. No Gamma asymptotic input is used here.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace WP.Analysis

/-- The logarithmic error in integer Stirling's formula is nonnegative. -/
theorem log_stirlingSeq_error_nonneg {n : ℕ} (hn : n ≠ 0) :
    0 ≤ Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  exact sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Stirling.sqrt_pi_le_stirlingSeq hn))

/-- Robbins' stepwise estimate implies the quantitative tail bound, with the
exact constant `1 / 12`, at every positive integer. -/
theorem log_stirlingSeq_error_le {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) := by
  let f (k : ℕ) := Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k : ℝ) + 1))
  have hf : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    have hs := Stirling.log_stirlingSeq_sdiff_le (k + 1)
    have hid : (1 : ℝ) / (12 * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) =
        1 / (12 * ((k : ℝ) + 1)) - 1 / (12 * ((k : ℝ) + 1 + 1)) := by
      field_simp
      ring
    dsimp [f]
    push_cast at hs ⊢
    rw [hid] at hs
    linarith
  have hlog : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq (k + 1)))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log
      (by positivity)
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (12 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    convert ((tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).comp
      (tendsto_add_atTop_nat 1)) using 1
    ext k
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp
  have hlim : Tendsto f atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    simpa only [sub_zero] using hlog.sub hinv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hle : f k ≤ Real.log (Real.sqrt Real.pi) :=
    ge_of_tendsto hlim ((eventually_ge_atTop k).mono fun j hj => hf hj)
  dsimp [f] at hle
  push_cast
  linarith

/-- Two-sided integer logarithmic error, stated as an absolute bound. -/
theorem abs_log_stirlingSeq_error_le {n : ℕ} (hn : n ≠ 0) :
    |Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)| ≤
      1 / (12 * (n : ℝ)) := by
  rw [abs_of_nonneg (log_stirlingSeq_error_nonneg hn)]
  exact log_stirlingSeq_error_le hn

/-- The logarithmic Stirling error written directly in factorial normalization. -/
theorem log_factorial_stirling_error_eq {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) -
        (((n : ℝ) + 1 / 2) * Real.log n - n + Real.log (2 * Real.pi) / 2) =
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn' (by positivity),
    Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn',
    Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring

/-- A quantitative factorial Stirling estimate, valid for every positive integer. -/
theorem abs_log_factorial_stirling_error_le {n : ℕ} (hn : n ≠ 0) :
    |Real.log (n.factorial : ℝ) -
      (((n : ℝ) + 1 / 2) * Real.log n - n + Real.log (2 * Real.pi) / 2)| ≤
      1 / (12 * (n : ℝ)) := by
  rw [log_factorial_stirling_error_eq hn]
  exact abs_log_stirlingSeq_error_le hn

/-- The same integer error in Gamma normalization; the shift uses the proved
Gamma recurrence, so the bound remains `1 / (12 * n)`. -/
theorem log_gamma_nat_stirling_error_eq {n : ℕ} (hn : n ≠ 0) :
    Real.log (Real.Gamma (n : ℝ)) -
        (((n : ℝ) - 1 / 2) * Real.log n - n + Real.log (2 * Real.pi) / 2) =
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hgamma : Real.Gamma (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn))
  rw [← log_factorial_stirling_error_eq hn,
    ← Real.Gamma_nat_eq_factorial n, Real.Gamma_add_one hn',
    Real.log_mul hn' hgamma]
  ring

/-- Nonnegativity of the integer Gamma logarithmic remainder. -/
theorem log_gamma_nat_stirling_error_nonneg {n : ℕ} (hn : n ≠ 0) :
    0 ≤ Real.log (Real.Gamma (n : ℝ)) -
      (((n : ℝ) - 1 / 2) * Real.log n - n + Real.log (2 * Real.pi) / 2) := by
  rw [log_gamma_nat_stirling_error_eq hn]
  exact log_stirlingSeq_error_nonneg hn

/-- Quantitative logarithmic Gamma Stirling error on positive integers. -/
theorem abs_log_gamma_nat_stirling_error_le {n : ℕ} (hn : n ≠ 0) :
    |Real.log (Real.Gamma (n : ℝ)) -
      (((n : ℝ) - 1 / 2) * Real.log n - n + Real.log (2 * Real.pi) / 2)| ≤
      1 / (12 * (n : ℝ)) := by
  rw [log_gamma_nat_stirling_error_eq hn]
  exact abs_log_stirlingSeq_error_le hn

end WP.Analysis
