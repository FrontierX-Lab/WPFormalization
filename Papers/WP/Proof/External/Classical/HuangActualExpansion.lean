import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.AdditiveExpansion
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualSupplierTargets

/-! ONE exact independently approved prior input. Root approval
77a3ee7b168c47a576d35a2e0fbef9c62530e6418883e80c905a7b49cc6cc47b:
Huang2611.01477v1 fullTheorem4.8 pp37–38, transported to the SAME actual
marked/FN source and the independent actual inverse-genus coefficients.
No old weak universal G/H/A supplier is licensed by this theorem. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- Exact original additive range and error; all normal common-source data
remain explicit. The proof uses the actual retained expansion and quantitative tail bounds. -/
theorem actual_source_orbital_expansion {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) :
    ActualSupplierTargets.actual_source_expansion_target G H A B W D := by
  exact NormalBorderedRetained.actual_source_additive_expansion_proved G H A B W D

end WP.V5.Spectral.Classical
