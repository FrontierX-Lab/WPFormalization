import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents
import Papers.WP.Proof.Probability.FinitePoissonPointMeasure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.ActualPointProcessMatching
open Set Filter MeasureTheory WP.Probability WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open scoped ENNReal _root_.Topology
local instance actualPointCarrierLocallyCompactSpace : LocallyCompactSpace ActualOperator.LowEnergy:=isLocallyClosed_Ico.locallyCompactSpace
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
  {hc:CompleteAmbient A}{B:SourceBundle A hc}(W:ClassicalWPSource B)
  (hGraph:SourceGraphCertificates W)(R:SpectralClassicalRegularity W hGraph)

/-- SAME literal actual positive spectral point measure, including every
multiplicity. Only the irrelevant unstable finite genus prefix is empty. -/
def sourceActualPoint (g n:ℕ)(X:G.Moduli g n (fun _=>0)) : PointMeasure ActualOperator.LowEnergy :=
  if hs:WP.Stable g n then actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X
  else emptyPointMeasure

lemma sourceActualPoint_of_stable (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0)) :
    sourceActualPoint W hGraph R g n X=
      actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X := by
  exact dite_eq_left hs

lemma sourceActualPoint_measurable (g n:ℕ) : Measurable (sourceActualPoint W hGraph R g n) := by
  classical
  by_cases hs:WP.Stable g n
  · have he:sourceActualPoint W hGraph R g n=(fun X=>
      actualLowPoint (literalFamily W hGraph g n hs) (R.lowCounting g n hs) X):=
        funext (sourceActualPoint_of_stable W hGraph R g n hs)
    rw [he]
    exact R.lowMeasurable g n hs
  · have he:sourceActualPoint W hGraph R g n=(fun _=>emptyPointMeasure):=by
      funext X
      exact dite_eq_right hs
    rw [he]
    exact measurable_const

lemma sourceActualPoint_prefix (g n:ℕ)(t:ℝ)(ht:t<1/4)(X:G.Moduli g n (fun _=>0)) :
    (sourceActualPoint W hGraph R g n X).count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht)=
      sourcePositiveCountNat W hGraph R g n t ht X := by
  classical
  by_cases hs:WP.Stable g n
  · rw [sourceActualPoint_of_stable W hGraph R g n hs]
    exact (show sourcePositiveCountNat W hGraph R g n t ht X = _ from dite_eq_left hs).symm
  · unfold sourceActualPoint sourcePositiveCountNat
    rw [dite_eq_right hs,dite_eq_right hs]
    exact emptyPointMeasure_count (ModelGap.lowPrefixWindow t ht)

end WP.V5.Stage1.ActualPointProcessMatching
