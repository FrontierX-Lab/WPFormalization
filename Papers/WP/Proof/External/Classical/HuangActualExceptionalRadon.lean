import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.Targets
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.PositivePolynomialRadon

/-! ONE exact prior component approved by Root502efd74: full Huang6.10-6.11,
physical54-57, eta2 only, with the OWN proved smooth uniqueness/rebase
composition for arbitrary actual finite-order E. No v5 critical conclusion,
real-line local finiteness at1, endpoint-zero atom or full mu_n family. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

theorem actual_source_exceptional_radon {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (E : CriticalMeanSource.ActualWeightedExtension G H A b) :
    ActualRadonTargets.actual_source_radon_target G H A B W D b E := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  exact NormalSourceMean.actual_exceptional_realization_of_polynomial_trace G H A B W D b d E

end WP.V5.Spectral.Classical
