import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.FixedResponse
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.PolynomialBounds
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualWeighted.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResponse
open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource ActualTraceReview Real Polynomial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The literal (J.28) bound and its second-difference version. -/
abbrev ActualDetectorResponseBound {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P} {H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H) (b:HuangBump) (ε:ℝ) : Prop :=
  ∃ C:ℝ,0<C ∧ ∀ (n Q:ℕ),1≤n → detectorWindowDegree b ε≤Q →
    |huangCanonicalCoefficients G H A 1 n
      (huangPolynomialTest b (Polynomial.X*detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q))|≤
        C*(n+1:ℝ)^2 ∧
    |correctionW2 G H A
      (huangPolynomialTest b (Polynomial.X*detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q))|≤C

/-- The exact quadratic coefficient interpolation promotes the three
fixed-cusp detector bounds to the full all-cusp estimate in (J.28). -/
theorem actual_degree_independent_detector_response_of_fixed {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (E : ActualWeightedExtension G H A b) (ε:ℝ)
    (hFixed : ∀ n, n ∈ Finset.Icc 1 3 →
      ∃ C:ℝ,0<C ∧ ∀ Q:ℕ,detectorWindowDegree b ε≤Q →
        |E.functional n (fun x=>(detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q).eval x)|≤C) :
    ActualDetectorResponseBound A b ε := by
  obtain ⟨C1,hC1,h1⟩ := hFixed 1 (by norm_num)
  obtain ⟨C2,hC2,h2⟩ := hFixed 2 (by norm_num)
  obtain ⟨C3,hC3,h3⟩ := hFixed 3 (by norm_num)
  let C:ℝ := (6*C1+8*C2+3*C3)+(C1+2*C2+C3)+1
  have hC:0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro n Q _hn hQ
  have hh := actual_polynomial_response_of_three G H A B W D b E n
    (detectorQuotient (huangMultiplierA b) (detectorTheta b ε) Q) C1 C2 C3
    (h1 Q hQ) (h2 Q hQ) (h3 Q hQ)
  refine ⟨hh.1.trans ?_,hh.2.trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp [C]
    linarith
  · dsimp [C]
    linarith

/-- The original all-cusp response on the bordered WP source. -/
theorem actual_degree_independent_detector_response {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:ClassicalBorderedWPSource W A.bordered) (b:HuangBump)
    (ε:ℝ) (hε:0<ε) (hεq:ε<1/4) :
    ActualDetectorResponseBound A b ε := by
  obtain ⟨E⟩ := ActualSourceWeighted.actual_source_weighted_extension G H A B W D b
  exact actual_degree_independent_detector_response_of_fixed G H A B W D b E ε
    (fun n hn => actual_fixed_detector_response G H A B W D b E n hn ε hε hεq)

end WP.V5.Spectral.ActualResponse
