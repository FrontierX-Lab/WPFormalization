import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorTargets
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.PositivePolynomialRadon

/-! Exact Root approval a59332d85dee8311a735971a3d528e77a7d626ac993f866784aec4d5de7751f8.
Huang Theorem6.11 physical55-56, only n=1,2,3, composed with the proved
actual-E smooth uniqueness. No full growing-cusp mean/count/response input. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.WPSource

theorem actual_source_fixed_three_exceptional_measures {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) :
    ActualTraceReview.fixedThreeExceptionalMeasuresTarget G H A B W D := by
  intro b E n hn
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  exact NormalSourceMean.fixed_cusp_weighted_radon_of_polynomial_trace G H A B W D b d E n
    (Finset.mem_Icc.mp hn).1

end WP.V5.Spectral.Classical
