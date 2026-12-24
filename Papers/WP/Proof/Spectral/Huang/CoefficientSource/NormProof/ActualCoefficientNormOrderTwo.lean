import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.ActualSourceCoefficientNormFromPolynomiality
import Papers.WP.Proof.External.Classical.HuangActualCuspQuadratic
import Papers.WP.Proof.External.Classical.HuangActualExpansion

/-! The original norm and cusp growth for the first correction. -/

noncomputable section
universe u v w
namespace WP.V5.Spectral.CoefficientComposite
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof

theorem actual_source_coefficient_norm_order_two {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ∃ C₀ D₀ : ℕ, 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ (Q n : ℕ) (p : Polynomial ℝ), 1 ≤ Q → 1 ≤ n →
        (Polynomial.X*p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A 1 n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1:ℝ)^2 * (((C₀*(Q+2):ℕ):ℝ)^(D₀*2)) * huangPolynomialNorm b p := by
  have hexp := Classical.actual_source_orbital_expansion G H A B W D
  have hpoly (i : ℕ) (_hi : 2 ≤ i) (h : i=2) (f : HuangTestSpace) :
      ∃ q : Polynomial ℝ, q.natDegree ≤ i ∧
        ∀ n : ℕ, q.eval (n:ℝ) = huangCanonicalCoefficients G H A (i-1) n f := by
    subst i
    exact Classical.actual_source_first_correction_polynomiality G H A B W D f
  obtain ⟨C₀,D₀,hC,hD,hBound⟩ :=
    actual_source_coefficient_norm_on_polynomial_orders G H A B W D (· = 2) hexp hpoly b
  exact ⟨C₀,D₀,hC,hD,fun Q n p hQ hn hp => hBound 2 Q n p le_rfl rfl hQ hn hp⟩

end WP.V5.Spectral.CoefficientComposite
