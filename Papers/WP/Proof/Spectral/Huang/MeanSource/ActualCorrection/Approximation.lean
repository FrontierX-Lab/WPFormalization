import Papers.WP.Proof.Spectral.Huang.Classical.SmoothApproximationClassical

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ActualMeanCorrection
open CriticalCountProof CriticalMeanProof

/-- Apply the shifted Chebyshev certificate on the actual multiplier interval. -/
theorem actual_smooth_polynomial_approximation (b : HuangBump) (m : ℕ)
    (ξ : ℝ→ℝ) (hξ : ExceptionalTest ξ) :
    Nonempty (SmoothPolynomialApproximation b m ξ) := by
  exact smooth_polynomial_approximation b m (bump_multiplier_gt_one b) ξ hξ

end WP.V5.Spectral.ActualMeanCorrection
