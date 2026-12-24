import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

/-! TYPE-only correction of the old broad intrinsic header. The new normal
D identifies each original positive-boundary WP point with its actual marked
convex core, full area and individual labelled peripheral classes. No fibre
bound, filling equivalence, averaging law or v5 estimate is a new field. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ActualTraceReview
open WP.External WP.V5.Local.WPSource Real

def actualIntrinsicFibreTarget {P:WP.PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P) (H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W:ClassicalWPSource B)
    (_D:WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered) : Prop :=
  ∃ K:ℝ,1 ≤ K ∧ ∀ (h a k:ℕ) (hs:WP.Stable h (a+k)),1 ≤ k →
    ∀ x:Fin k→ℝ,(∀ i,0<x i) → ∀ (f:ℝ→ℝ) (T B0:ℝ),HuangTest f T B0 →
      |huangCarrierFibre G A.bordered h a k hs x f T| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*exp T*B0 ∧
      (2*T<∑ i,x i → huangCarrierFibre G A.bordered h a k hs x f T=0) ∧
      (2*T/Real.pi<(carrierComplexity h a k:ℝ) → huangCarrierFibre G A.bordered h a k hs x f T=0)

end WP.V5.Spectral.ActualTraceReview
