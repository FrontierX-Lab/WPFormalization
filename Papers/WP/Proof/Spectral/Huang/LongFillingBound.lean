import Papers.WP.Proof.Spectral.Huang.IntegratedCarrierSplit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Repetition bounds after the unit-length split. -/
noncomputable section
universe u w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.External.ShortFullFillingGeometry Finset Real

variable {f : ℝ → ℝ} {T B L : ℝ}

/-- The number of repetitions can grow like the reciprocal of the primitive
length. Above unit length each summand has a factor of the primitive length. -/
theorem long_repetitions_bound (hf : HuangTest f T B) (hL : 0 < L) :
    |∑ ν ∈ Icc 1 ⌊T / L⌋₊, L * longPart f ((ν : ℝ) * L) / sinh ((ν : ℝ) * L / 2)| ≤
      2 * T * B := by
  have hB := hf.2.1
  have hT := hf.1
  have hpoint (ν : ℕ) :
      |L * longPart f ((ν : ℝ) * L) / sinh ((ν : ℝ) * L / 2)| ≤ 2 * L * B := by
    have hp : 0 ≤ (ν : ℝ) * L := by positivity
    by_cases hν : |(ν : ℝ) * L| ≤ 1
    · rw [longPart, ite_eq_left hν, mul_zero, zero_div, abs_zero]
      positivity
    rw [longPart, ite_eq_right hν]
    rw [abs_of_nonneg hp] at hν
    have hden : 1 / 2 ≤ sinh ((ν : ℝ) * L / 2) :=
      le_trans (by linarith) (self_le_sinh_iff.mpr (by positivity))
    have hd : 0 < sinh ((ν : ℝ) * L / 2) := by linarith
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ L * B := mul_le_mul_of_nonneg_left (hf.2.2.2.2.1 _) hL.le
      _ = 2 * L * B * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  calc
    _ ≤ ∑ ν ∈ Icc 1 ⌊T / L⌋₊, |L * longPart f ((ν : ℝ) * L) / sinh ((ν : ℝ) * L / 2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ν ∈ Icc 1 ⌊T / L⌋₊, 2 * L * B := sum_le_sum (fun ν _ => hpoint ν)
    _ = (⌊T / L⌋₊ : ℝ) * (2 * L * B) := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ T / L * (2 * L * B) := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg hT hL.le)) (by positivity)
    _ = _ := by field_simp

/-- The intrinsic statistic used by the split formula admits an upper bound
using only the short-curve count on the original surface. -/
theorem long_filling_bound {h a k : ℕ} {x : Fin k → ℝ}
    (S : HuangBorderedSurface.{u, w} h a k x) (hf : HuangTest f T B) :
    |huangFillingOrbital S (longPart f) T| ≤
      ((S.model.curves.short T).card : ℝ) * (2 * T * B) := by
  classical
  let C := (S.model.curves.short T).filter (FullFilling S.model S.boundary)
  unfold huangFillingOrbital
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _γ ∈ C, 2 * T * B := sum_le_sum fun γ _ =>
      long_repetitions_bound hf (S.model.curves.representative γ).period_pos
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hB := hf.2.1
      have hT := hf.1
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

end WP.V5.Spectral.RecordsProof
