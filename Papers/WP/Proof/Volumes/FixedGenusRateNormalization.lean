import Papers.WP.Proof.Coefficients.V5FixedGenusTails.Normalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Rates for the fixed marking and power shifts in the cusp normalization. -/

noncomputable section
open Filter Asymptotics
open scoped Topology BigOperators
namespace WP.FixedGenus
open WP.V5.Stage1.FixedGenusMarked

private def shiftFactor (p : ℕ) (β t : ℝ) : ℝ :=
  (∏ i ∈ Finset.range p, (1 + (i : ℝ) * t)) * (1 + p * t) ^ β

private lemma shiftFactor_zero (p : ℕ) (β : ℝ) : shiftFactor p β 0 = 1 := by
  simp [shiftFactor]

private lemma shiftFactor_differentiableAt (p : ℕ) (β : ℝ) :
    DifferentiableAt ℝ (shiftFactor p β) 0 := by
  unfold shiftFactor
  apply DifferentiableAt.mul
  · exact (HasDerivAt.fun_finsetProd (u := Finset.range p) fun i _ =>
      ((hasDerivAt_id (0 : ℝ)).const_mul (i : ℝ)).const_add 1).differentiableAt
  · exact (((hasDerivAt_id (0 : ℝ)).const_mul (p : ℝ)).const_add 1).differentiableAt.rpow_const
      (by simp)

private lemma shiftFactor_inv_succ (p : ℕ) (β : ℝ) (n : ℕ) :
    shiftFactor p β (((n : ℝ) + 1)⁻¹) =
      ((n + p).factorial : ℝ) / ((n.factorial : ℝ) * ((n : ℝ) + 1)^p) *
        Real.rpow (((n : ℝ) + 1 + p) / ((n : ℝ) + 1)) β := by
  have h (i : ℕ) : 1 + (i : ℝ) * (((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1 + i) / ((n : ℝ) + 1) := by
    field_simp
  simp only [shiftFactor, factorial_ratio_product, ← h p, ← Real.rpow_eq_pow]
  rw [h p]
  congr 2
  exact funext h

lemma shifted_normalization_error (p : ℕ) (β : ℝ) :
    (fun n : ℕ =>
      ((n + p).factorial : ℝ) / ((n.factorial : ℝ) * ((n : ℝ) + 1)^p) *
        Real.rpow (((n : ℝ) + 1 + p) / ((n : ℝ) + 1)) β - 1)
      =O[atTop] (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
  have h := (shiftFactor_differentiableAt p β).isBigO_sub.comp_tendsto inverse_succ_tendsto_zero
  simpa only [Function.comp_def, shiftFactor_zero, sub_zero, shiftFactor_inv_succ] using h

lemma inverse_succ_le_inverse_sqrt (n : ℕ) :
    ((n : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)

lemma inverse_succ_bigO_inverse_sqrt :
    (fun n : ℕ => ((n : ℝ) + 1)⁻¹) =O[atTop]
      (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
  apply IsBigO.of_bound 1
  filter_upwards with n
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹),
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) _)]
    using inverse_succ_le_inverse_sqrt n

end WP.FixedGenus
