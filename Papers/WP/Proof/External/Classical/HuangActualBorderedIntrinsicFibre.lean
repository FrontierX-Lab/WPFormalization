import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibre
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.CarrierTarget

/-! Only Rootfa4678c0f036ed8a2ad6d1d0580d3079465c21d894b5d5b66056991ca4ff7e59.
Huang3.3/3.23-3.25 on SAME normal actual positive-boundary source/full-area
core/individual slots. The old G/H/A-only intrinsic admission is not used. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.WPSource

theorem actual_normal_bordered_intrinsic_fibre {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) :
    ActualTraceReview.actualIntrinsicFibreTarget G H A B W D := by
  exact ActualTraceReview.actualIntrinsicFibre_proved G H A B W D

end WP.V5.Spectral.Classical
