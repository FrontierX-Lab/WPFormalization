import Papers.WP.Proof.Spectral.Huang.ActualDomination.ActualDomination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory WP.External
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:HuangCarrierGeometry G H)
  (B:SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)

include RH

/-- Honest nonnegative expectations at the SAME WP law. This integrates the
proved actual count domination; no limiting mean or integrability estimate is
a field, and a nonintegrable real integral cannot silently become zero. -/
theorem actual_prefix_lintegral_le_huang_count (g n:ℕ)(hs:WP.Stable g n)(t:ℝ)(ht:t < 1/4) :
    (∫⁻X,ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
      {e | e.val ≤ t} ∂wpProbability G g n) ≤
      ∫⁻X,(huangPositiveCount S X t:ENNReal) ∂wpProbability G g n :=
  lintegral_mono (fun X=>actual_low_measure_le_huang_count A B W hGraph S RH g n hs X t ht)

/-- The same upper bound for the existing literal actualLowPoint used in the
critical Target. R only certifies that fixed counting measure and its ordinary
regularity; it is not RH and provides no spectral mean conclusion. -/
theorem actual_point_prefix_lintegral_le_huang_count
    (R:SpectralClassicalRegularity W hGraph)(g n:ℕ)(hs:WP.Stable g n)(t:ℝ)(ht:t < 1/4) :
    (∫⁻X,(actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
      {e | e.val ≤ t} ∂wpProbability G g n) ≤
      ∫⁻X,(huangPositiveCount S X t:ENNReal) ∂wpProbability G g n := by
  change (∫⁻X,ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
    {e | e.val ≤ t} ∂wpProbability G g n) ≤ _
  exact actual_prefix_lintegral_le_huang_count A B W hGraph S RH g n hs t ht

end WP.V5.Spectral.ActualDomination
