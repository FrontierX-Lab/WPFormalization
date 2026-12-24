import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests

/-! The actual source multiplier on a vertical line. The bound is derived
from the original NONNEGATIVE bump, not from a supplied contour estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualResolvent
open MeasureTheory Set Complex CriticalCountProof ShiftedFourier

lemma source_multiplier_twist (b : HuangBump) (sigma r : ℝ) :
    sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) =
      ∫ u : ℝ, ((huangBumpConvolution b u*Real.exp ((sigma-1/2)*u) : ℝ) : ℂ)*
        Complex.exp (-Complex.I*(r : ℂ)*(u : ℂ)) := by
  rw [source_multiplier_vertical, bumpTransform, ← transform_exponential_twist]
  unfold unscaledTransform exponentialTwist
  congr 1
  funext u
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]

/-- The source's exact F(sigma) is real and bounds the whole vertical line.
Both absolute integrability and the multiplier bound are actual producers. -/
theorem actual_source_multiplier_vertical_bound (b : HuangBump) (sigma : ℝ) :
    0 ≤ (sourceMultiplierF b (sigma : ℂ)).re ∧
    sourceMultiplierF b (sigma : ℂ) = ((sourceMultiplierF b (sigma : ℂ)).re : ℂ) ∧
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) ∧
    ∀ r : ℝ, ‖sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))‖ ≤
      (sourceMultiplierF b (sigma : ℂ)).re := by
  let g : ℝ → ℝ := fun u => huangBumpConvolution b u*Real.exp ((sigma-1/2)*u)
  have hg : ∀ u, 0 ≤ g u := fun u => mul_nonneg (bump_convolution_nonneg b u) (Real.exp_pos _).le
  have hreal : sourceMultiplierF b (sigma : ℂ) = ((∫ u : ℝ, g u : ℝ) : ℂ) := by
    have hh := source_multiplier_twist b sigma 0
    simpa only [Complex.ofReal_zero, mul_zero, sub_zero, zero_mul,
      Complex.exp_zero, mul_one, integral_complex_ofReal, g] using hh
  have hFint := (source_positive_power_shifted_inversion b 1 le_rfl sigma 0).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hreal, Complex.ofReal_re]
    exact integral_nonneg hg
  · rw [hreal, Complex.ofReal_re]
  · simpa only [pow_one] using hFint
  · intro r
    rw [source_multiplier_twist, hreal, Complex.ofReal_re]
    calc
      _ ≤ ∫ u : ℝ, ‖(g u : ℂ)*Complex.exp (-Complex.I*(r : ℂ)*(u : ℂ))‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, g u := by
        congr 1
        funext u
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg u), Complex.norm_exp]
        simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
          Complex.ofReal_im, mul_zero, zero_mul, Complex.neg_im, Complex.I_im,
          Complex.ofReal_re, sub_zero, Real.exp_zero, mul_one]

end WP.V5.Spectral.ActualResolvent
