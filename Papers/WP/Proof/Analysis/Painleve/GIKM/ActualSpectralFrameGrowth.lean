import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicSpectralFrames

/-! Global growth of the same entire spectral solutions from the actual Picard series. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveSpectralActual

open Matrix PainleveKapaevActual
open scoped Matrix.Norms.Elementwise

/-- The original Picard series is bounded by its factorial majorant on each disk. -/
theorem norm_actualSpectralPsi_le_exp (k : ℤ) (x z : ℂ) :
    ‖actualSpectralPsi k x z‖ ≤ Real.exp (spectralBudget k x ‖z‖ * ‖z‖) := by
  let a := spectralBudget k x ‖z‖ * ‖z‖
  let f (n : ℕ) := picardTerm k x n z
  have hm (n : ℕ) : ‖f n‖ ≤ a ^ n / (n.factorial : ℝ) :=
    picardTerm_disc_majorant k x (norm_nonneg z) n le_rfl
  have hs : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (spectral_real_majorant_summable a)
  rw [Real.exp_eq_exp_ℝ]
  change ‖∑' n, f n‖ ≤ NormedSpace.exp a
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, a ^ n / (n.factorial : ℝ) :=
      hs.tsum_le_tsum hm (spectral_real_majorant_summable a)
    _ = _ := (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq

private theorem spectralBudget_mul_le_cubic (k : ℤ) (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    spectralBudget k x r * r ≤ spectralBudget k x 1 * (1 + r) ^ 3 := by
  let a := ‖spectralCoefficient k x 0‖
  let b := ‖spectralCoefficient k x 1‖
  let c := ‖spectralCoefficient k x 2‖
  have h₁ : r ≤ (1 + r) ^ 3 := by nlinarith [sq_nonneg r, pow_nonneg hr 3]
  have h₂ : r ^ 2 ≤ (1 + r) ^ 3 := by nlinarith [sq_nonneg r, pow_nonneg hr 3]
  have h₃ : r ^ 3 ≤ (1 + r) ^ 3 := by gcongr; linarith
  have hA := mul_le_mul_of_nonneg_left h₁ (norm_nonneg (spectralCoefficient k x 0))
  have hB := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (spectralCoefficient k x 1))
  have hC := mul_le_mul_of_nonneg_left h₃ (norm_nonneg (spectralCoefficient k x 2))
  unfold spectralBudget
  linarith only [hA, hB, hC]

/-- Every solution of the actual Lax equation has a global cubic exponential bound
with its original initial matrix at zero. -/
theorem norm_original_spectral_solution_le_cubic (k : ℤ) (x : ℂ) {F : ℂ → Mat2}
    (hF : ∀ z : ℂ, HasDerivAt F (actualLaxA k z x * F z) z) (z : ℂ) :
    ‖F z‖ ≤ (2 * ‖F 0‖) * Real.exp (spectralBudget k x 1 * (1 + ‖z‖) ^ 3) := by
  rw [actualSpectralSolution_eq_from_initial k x hF z]
  have hB := (norm_actualSpectralPsi_le_exp k x z).trans
    (Real.exp_le_exp.mpr (spectralBudget_mul_le_cubic k x (norm_nonneg z)))
  calc
    _ ≤ 2 * ‖actualSpectralPsi k x z‖ * ‖F 0‖ := mat2_norm_mul_le _ _
    _ = (2 * ‖F 0‖) * ‖actualSpectralPsi k x z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

end WP.Analysis.PainleveSpectralActual
