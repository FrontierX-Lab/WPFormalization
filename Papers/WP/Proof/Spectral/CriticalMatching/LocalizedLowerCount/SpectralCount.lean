import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.FixedWPCount
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.Topology.Order.IsLocallyClosed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.LocalizedLowerCount
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Joint
open scoped ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
  {hc:CompleteAmbient A}{B:SourceBundle A hc}(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)

/-- The SAME literal positive low spectrum. Only the irrelevant unstable finite
prefix uses zero; every stable target is exactly the original actualLowPoint. -/
def sourcePositiveCount (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  if hs:WP.Stable g n then
    (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
      {e | e.val≤t}
  else 0

lemma sourcePositiveCount_of_stable (g n:ℕ)(hs:WP.Stable g n)(t:ℝ)
    (X:G.Moduli g n (fun _=>0)) : sourcePositiveCount W hGraph R g n t X=
      (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
        {e | e.val≤t} := by
  delta sourcePositiveCount
  rw [dite_eq_left hs]

lemma sourcePositiveCount_measurable (g n:ℕ)(t:ℝ) :
    Measurable (sourcePositiveCount W hGraph R g n t) := by
  classical
  let : LocallyCompactSpace WP.V5.Task2.CriticalMoving.ActualOperator.LowEnergy :=
    (isLocallyClosed_Ico (a := (0:ℝ)) (b := 1/4)).locallyCompactSpace
  by_cases hs:WP.Stable g n
  · have he:sourcePositiveCount W hGraph R g n t=(fun X=>
        (actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X).toMeasure
          {e | e.val≤t}):=funext (sourcePositiveCount_of_stable W hGraph R g n hs t)
    rw [he]
    exact (WP.Probability.pointMeasure_borel_eval_measurable
      (measurableSet_le (by fun_prop) measurable_const)).comp (R.lowMeasurable g n hs)
  · have he:sourcePositiveCount W hGraph R g n t=(fun _=>0):=by
      funext X
      delta sourcePositiveCount
      rw [dite_eq_right hs]
    rw [he]
    exact measurable_const

end WP.V5.Stage1.LocalizedLowerCount
