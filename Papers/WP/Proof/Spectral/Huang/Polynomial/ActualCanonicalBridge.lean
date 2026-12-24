import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalData
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualPolynomialTransfer

noncomputable section
universe u v w
namespace WP.V5.Spectral
open WP.External Real Polynomial
open CriticalCountProof

/-- Exact original source transfer type, with the source-canonical family now
defined from the literal expectation. Only its proof implementation changed. -/
theorem huang_classical_polynomial_transfer_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (b : HuangBump) :
    ∃ L B : ℝ, 1 ≤ L ∧ 0 ≤ B ∧ 1 < huangMultiplierA b ∧
      (∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B) ∧
      ∃ C₀ D₀ : ℕ, 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
        ∀ (g n Q : ℕ) (p : Polynomial ℝ) (Z E : ℝ), 3 ≤ g → 1 ≤ n → 1 ≤ Q →
          (Polynomial.X * p).natDegree ≤ Q → HuangPolynomialBound b p Z → 0 ≤ E →
          ((n + 1 : ℝ) * (((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) / (g : ℝ) ≤ 1 / 2) →
          (∀ j : ℕ, 1 ≤ j → j ≤ Q →
            huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
              (huangConvolutionTest b j) ((j : ℝ) * L) ≤ (g : ℝ) * E) →
          huangPolynomialRemainder G H A b g n Q p L ≤
            (2 * (n + 1 : ℝ) ^ 3 * ((((3 * C₀ * Q : ℕ) : ℝ) ^ D₀) ^ 3) /
              (g : ℝ) ^ 2 + (7 : ℝ) ^ Q * (g : ℝ) * E) * Z := by
  exact huang_polynomial_transfer_proved G H A b

end WP.V5.Spectral
