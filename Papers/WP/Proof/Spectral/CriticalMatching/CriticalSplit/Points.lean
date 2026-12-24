import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.ActualPoints
import Papers.WP.Proof.Spectral.CriticalMatching.CuspidalDomination

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Stage1.CriticalSplit
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.CriticalMatching
open WP.V5.Stage1.SharpCountMatching WP.Probability
open scoped ENNReal _root_.Topology
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
    {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)
    (R:SpectralClassicalRegularity W hGraph)

/-- The actual residual measure with ALL its actual eigenspace multiplicity.
Stable closed finite prefixes are retained, not relabelled as total points. -/
def actualResidualPoint (g n:ℕ)(X:G.Moduli g n (fun _=>0)) : PointMeasure ActualOperator.LowEnergy:=
  if hs:WP.Stable g n then packageMeasure _
    (Cusps.residualLowMeasure ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X))
    (R.residualCounting g n hs X) else zeroLowPoint

/-- The actual cuspidal measure, including stable closed finite prefixes. -/
def actualCuspidalPoint (g n:ℕ)(X:G.Moduli g n (fun _=>0)) : PointMeasure ActualOperator.LowEnergy:=
  if hs:WP.Stable g n then packageMeasure _
    (Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X))
    (R.cuspidalCounting g n hs X) else zeroLowPoint

lemma actualResidualPoint_measurable (g n:ℕ) : Measurable (actualResidualPoint W hGraph R g n):=by
  classical
  by_cases hs:WP.Stable g n
  · have he:actualResidualPoint W hGraph R g n=(fun X=>packageMeasure _
      (Cusps.residualLowMeasure ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X))
      (R.residualCounting g n hs X)):=by
      funext X
      exact dite_eq_left hs
    rw [he]
    exact R.residualMeasurable g n hs
  · have he:actualResidualPoint W hGraph R g n=(fun _=>zeroLowPoint):=by
      funext X
      exact dite_eq_right hs
    rw [he]
    exact measurable_const

lemma actualCuspidalPoint_measurable (g n:ℕ) : Measurable (actualCuspidalPoint W hGraph R g n):=by
  classical
  by_cases hs:WP.Stable g n
  · have he:actualCuspidalPoint W hGraph R g n=(fun X=>packageMeasure _
      (Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n hs X) (hGraph g n hs X))
      (R.cuspidalCounting g n hs X)):=by
      funext X
      exact dite_eq_left hs
    rw [he]
    exact R.cuspidalMeasurable g n hs
  · have he:actualCuspidalPoint W hGraph R g n=(fun _=>zeroLowPoint):=by
      funext X
      exact dite_eq_right hs
    rw [he]
    exact measurable_const

/-- Exact full-multiplicity split of the SAME source operator. It consumes
only the existing normal spectral decomposition, not a statistical result. -/
lemma actual_source_measure_split (g n:ℕ)(X:G.Moduli g n (fun _=>0)) :
    (sourceActualPoint W hGraph R g n X).toMeasure=
      (actualResidualPoint W hGraph R g n X).toMeasure+
      (actualCuspidalPoint W hGraph R g n X).toMeasure:=by
  by_cases hs:WP.Stable g n
  · rw [sourceActualPoint_of_stable W hGraph R g n hs X,
      actualResidualPoint,dite_eq_left hs,actualCuspidalPoint,dite_eq_left hs]
    exact (R.splitIdentification g n hs X).2.2.2
  · simp only [sourceActualPoint,actualResidualPoint,actualCuspidalPoint,dite_eq_right hs,
      zeroLowPoint,emptyPointMeasure,zero_add]

lemma actual_source_prefix_count_split (g n:ℕ)(t:ℝ)(ht:t<1/4)
    (X:G.Moduli g n (fun _=>0)) :
    sourcePositiveCountNat W hGraph R g n t ht X=
      (actualResidualPoint W hGraph R g n X).count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht)+
      (actualCuspidalPoint W hGraph R g n X).count ActualOperator.LowEnergy (ModelGap.lowPrefixWindow t ht):=by
  apply Nat.cast_injective (R:=ENNReal)
  rw [Nat.cast_add,←PointMeasure.count_spec,←PointMeasure.count_spec,
    ←sourceActualPoint_prefix W hGraph R g n t ht X,←PointMeasure.count_spec,
    actual_source_measure_split W hGraph R g n X,Measure.add_apply]

lemma actualResidualPoint_le_total (g n:ℕ)(X:G.Moduli g n (fun _=>0)) :
    (actualResidualPoint W hGraph R g n X).toMeasure≤
      (sourceActualPoint W hGraph R g n X).toMeasure:=by
  rw [actual_source_measure_split W hGraph R g n X]
  intro E
  rw [Measure.add_apply]
  exact le_add_right le_rfl

lemma actualCuspidalPoint_le_total (g n:ℕ)(X:G.Moduli g n (fun _=>0)) :
    (actualCuspidalPoint W hGraph R g n X).toMeasure≤
      (sourceActualPoint W hGraph R g n X).toMeasure:=by
  rw [actual_source_measure_split W hGraph R g n X]
  intro E
  rw [Measure.add_apply]
  exact le_add_left le_rfl

end WP.V5.Stage1.CriticalSplit
