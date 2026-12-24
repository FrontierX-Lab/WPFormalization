import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialErrorLimit
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Filter Polynomial

/-- Exact paper-norm version of the new critical polynomial estimate.
The preceding limit theorem proves its coefficient is o(1) for every growing
degree sequence in the envelope, with no new spectral-law assumption. -/
theorem critical_actual_polynomial_trace_norm {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H) (b : HuangBump) :
    ∃ L : ℝ, ∃ C₀ D₀ : ℕ, 1 ≤ L ∧ 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ M : ℝ, 0 < M → ∃ σ : ℝ, 0 < σ ∧ 3 * σ * D₀ < 1 / 2 ∧
        ∀ᶠ g : ℕ in atTop, ∀ (n Q : ℕ) (p : Polynomial ℝ),
          1 ≤ n → 2 ≤ Q → (Q : ℝ) ≤ (g : ℝ) ^ σ →
          (n + 1 : ℝ) ≤ M * sqrt g → (Polynomial.X * p).natDegree ≤ Q →
          huangPolynomialRemainder G H A b g n Q p L ≤
            criticalPolynomialError C₀ D₀ g n Q * huangPolynomialNorm b p := by
  have ha : 0 ≤ huangMultiplierA b := by
    obtain ⟨_L, _B, _hL, _hB, ha, _htest, _C₀, _D₀, _hC, _hD, _htransfer⟩ :=
      huang_classical_polynomial_transfer G H A b
    linarith
  obtain ⟨L, C₀, D₀, hL, hC, hD, hmain⟩ := critical_actual_polynomial_trace G H A b
  refine ⟨L, C₀, D₀, hL, hC, hD, ?_⟩
  intro M hM
  obtain ⟨σ, hσ, hσD, hevent⟩ := hmain M hM
  refine ⟨σ, hσ, hσD, ?_⟩
  filter_upwards [hevent] with g hg
  intro n Q p hn hQ hQg hnM hdeg
  exact hg n Q p (huangPolynomialNorm b p) hn hQ hQg hnM hdeg (huangPolynomialBound_norm b p ha)

end WP.V5.Spectral
