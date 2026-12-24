import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.IdentitySpectrumNorm
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicBound
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalFourierPolynomial

/-! The deterministic real-spectrum input in J.6 and (I2). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ActualTraceDeterministic
open DetectorProof CriticalCountProof

/-- One admissible support scale and all deterministic coefficients depend
only on the fixed bump. Both the real-spectrum quadratic and the linear
parabolic bounds hold for every degree cutoff. -/
theorem original_deterministic_trace_input (b : HuangBump) :
    ∃ L I J C : ℝ, 1 ≤ L ∧ 0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ C ∧
      (∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L)
        (⨆ x : ℝ, |huangBumpConvolution b x|)) ∧
      (∀ (Q : ℕ) (q : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * q).natDegree ≤ Q →
        |realSpectralIdentityTerm b q| ≤ I * realPolynomialNorm q ∧
        |parabolicTerm b q L Q| ≤ J * (Q : ℝ)^2 * realPolynomialNorm q) ∧
      (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 L Q| ≤ C * (Q : ℝ)) := by
  obtain ⟨L, hL, hBound, hTests⟩ := huang_original_convolution_bounds b
  obtain ⟨I, hI, hIdentity⟩ := original_real_spectral_identity_bound b
  obtain ⟨J, C, hJ, hC, hParabolic, hLinear⟩ := original_parabolic_trace_bounds b L _ hL hBound hTests
  exact ⟨L, I, J, C, hL, hI, hJ, hC, hTests,
    fun Q q hQ hDeg => ⟨(hIdentity q).2, hParabolic Q q hQ hDeg⟩, hLinear⟩

end WP.V5.Spectral.ActualTraceDeterministic
