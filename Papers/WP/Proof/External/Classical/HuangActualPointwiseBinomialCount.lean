import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DetectorCount
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorTargets

/-! Only exact Root6256fe49c933d96205dc9895aa14d7ec03b6467e10cf226e6394e86c598c8c30.
Huang6.26: deterministic literal binomial positive compression on SAME B/W/R,
not an expected count, growing-cusp rate, first correction or limit input. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.Classical
open WP.External WP.V5.Local.WPSource

theorem actual_pointwise_binomial_count {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B) :
    ActualTraceReview.pointwiseBinomialCountTarget G H A B W := by
  exact ActualTraceReview.pointwiseBinomialCount_of_original_kernel G H A B W

end WP.V5.Spectral.Classical
