import Papers.WP.Proof.External.Classical.HuangActualExceptionalRadon
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.SmoothPairing
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Approximation
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualWeighted.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualMeanCorrection
open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Real Filter Polynomial MeasureTheory
open scoped _root_.Topology

/-- Construct an actual realization by FIRST constructing its finite-order
extension from the genuine OWN dyadic proof, and only then applying the
precise approved fixed-cusp eta2 theorem. No chosen old supplier is used. -/
theorem exists_actual_source_exceptional_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    Nonempty (ActualExceptionalRealization G H A b) := by
  obtain ⟨E⟩ := ActualSourceWeighted.actual_source_weighted_extension G H A B W D b
  obtain ⟨V,_hV⟩ := Classical.actual_source_exceptional_radon G H A B W D b E
  exact ⟨V⟩

/-- A single actual eta2 is fixed before ALL smooth tests and critical
sequences. The polynomial approximation is genuinely constructed for each test
before any sequence. The exact actual kappa correction has the c^2/2 weighted
limit with every finite exceptional prefix allowed. This is a coefficient
contribution theorem, not a claim about an assumed spectral moment. -/
theorem exists_actual_source_correction_eta_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump) :
    ∃ V : ActualExceptionalRealization G H A b,
      ∀ (ξ : ℝ→ℝ), ExceptionalTest ξ →
        ∃ a : SmoothPolynomialApproximation b (2*V.extension.exponent+2) ξ,
          ∀ (g n Q : ℕ→ℕ) (c : ℝ), Tendsto g atTop atTop →
            Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c) →
            Tendsto Q atTop atTop →
            Tendsto (fun i=>firstCorrection G H A (n i)
              (huangPolynomialTest b (Polynomial.X*a.polynomial (Q i)))/(g i:ℝ)) atTop
                (𝓝 (c^2/2*∫ x : AboveOne,x.val*ξ x.val ∂V.eta)) := by
  obtain ⟨V⟩ := exists_actual_source_exceptional_realization G H A B W D b
  refine ⟨V,?_⟩
  intro ξ hξ
  obtain ⟨a⟩ := actual_smooth_polynomial_approximation b (2*V.extension.exponent+2) ξ hξ
  refine ⟨a,?_⟩
  intro g n Q c hg hc hQ
  exact actual_source_polynomial_correction_eta_limit G H A B W D b V g n c hg hc
    (fun i=>a.polynomial (Q i)) ξ hξ (fun i=>a.jetError (Q i))
    (by simpa only [Function.comp_def] using a.jet_tendsto.comp hQ)
    (fun i=>a.jet_error (Q i))

end WP.V5.Spectral.ActualMeanCorrection
