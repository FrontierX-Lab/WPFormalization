import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualCanonicalBridge

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Polynomial

/-- The already deferred classical multiplier/transfer theorem, retained as
one FIXED common data value so L is shared with Y_Q and the exact trace.
This record has a constructed value below; it adds no new external assumption
and contains no critical estimate, count bound or spectral limit. -/
structure HuangPolynomialData {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (b : HuangBump) where
  length : ℝ
  bound : ℝ
  coefficientBase : ℕ
  degreeExponent : ℕ
  length_ge_one : 1 ≤ length
  bound_nonneg : 0 ≤ bound
  multiplier_gt_one : 1 < huangMultiplierA b
  convolution_tests : ∀ j : ℕ, 1 ≤ j →
    HuangTest (huangConvolutionTest b j) ((j : ℝ) * length) bound
  coefficientBase_pos : 1 ≤ coefficientBase
  degreeExponent_pos : 1 ≤ degreeExponent
  transfer : ∀ (g n Q : ℕ) (p : Polynomial ℝ) (Z E : ℝ), 3 ≤ g → 1 ≤ n → 1 ≤ Q →
    (Polynomial.X * p).natDegree ≤ Q → HuangPolynomialBound b p Z → 0 ≤ E →
    ((n + 1 : ℝ) * (((3 * coefficientBase * Q : ℕ) : ℝ) ^ degreeExponent) /
      (g : ℝ) ≤ 1 / 2) →
    (∀ j : ℕ, 1 ≤ j → j ≤ Q →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j : ℝ) * length) ≤ (g : ℝ) * E) →
    huangPolynomialRemainder G H A b g n Q p length ≤
      (2 * (n + 1 : ℝ) ^ 3 * ((((3 * coefficientBase * Q : ℕ) : ℝ) ^ degreeExponent) ^ 3) /
        (g : ℝ) ^ 2 + (7 : ℝ) ^ Q * (g : ℝ) * E) * Z

def huangClassicalPolynomialData {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (b : HuangBump) : HuangPolynomialData G H A b :=
  Classical.choice (by
    obtain ⟨L, B, hL, hB, ha, ht, C, D, hC, hD, htransfer⟩ :=
      huang_classical_polynomial_transfer_proved G H A b
    exact ⟨⟨L, B, C, D, hL, hB, ha, ht, hC, hD, htransfer⟩⟩)

end WP.V5.Spectral
