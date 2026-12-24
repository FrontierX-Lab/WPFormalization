import Papers.WP.Proof.Analysis.GaussianSaddleIntegral

/-! Integrate the even error using the second Gaussian moment. -/

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
namespace WP.Analysis

theorem integrate_saddle_even {F G : ℝ → ℂ} (hF : Integrable F)
    (hG : Integrable G)
    {γ C N : ℝ} (hγ : 0 < γ)
    (h : ∀ x, ‖F x + F (-x) - (G x + G x)‖ ≤ C / N * (x ^ 2 * Real.exp (-γ * x ^ 2))) :
    ‖(∫ x, F x) - (∫ x, G x)‖ ≤
      C * (∫ x : ℝ, x ^ 2 * Real.exp (-γ * x ^ 2)) / N := by
  let H (x : ℝ) := x ^ 2 * Real.exp (-γ * x ^ 2)
  have hH : Integrable H := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hγ (show (-1 : ℝ) < 2 by norm_num)
  have hi := norm_integral_le_of_norm_le (hH.const_mul (C / N))
    (f := fun x => F x + F (-x) - (G x + G x)) (ae_of_all _ h)
  have h₁ : Integrable (fun x => F x + F (-x)) := hF.add hF.comp_neg
  have h₂ : Integrable (fun x => G x + G x) := hG.add hG
  rw [integral_sub h₁ h₂,integral_add hF hF.comp_neg,
    integral_neg_eq_self F,integral_add hG hG,integral_const_mul] at hi
  rw [show (∫ x, F x) + (∫ x, F x) - ((∫ x, G x) + (∫ x, G x)) =
        (2 : ℂ) * ((∫ x, F x) - (∫ x, G x)) by ring,norm_mul] at hi
  norm_num at hi
  change _ ≤ C * (∫ x, H x) / N
  rw [mul_div_right_comm]
  linarith [norm_nonneg ((∫ x, F x) - (∫ x, G x))]

end WP.Analysis
