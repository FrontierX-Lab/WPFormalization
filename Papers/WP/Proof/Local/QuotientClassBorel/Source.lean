import Papers.WP.Proof.Local.QuotientClassBorel.Borel

/-! Actual source-parameter class maps under the EXISTING same-object
SourceBundle. The root here is explicitly the fixed quotient identity frame;
this file does not replace uniform-area rooting or a Brownian/trimmed law. -/
noncomputable section
set_option autoImplicit false
universe u v w
open MeasureTheory
open scoped NNReal
namespace WP.V5.Local.QuotientClassBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking
variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

theorem measurable_fixed_frame_sourceClass (C : QuotientClassicalGeometry)
    (B : SourceBundle A hcomplete) (g n : ℕ) (hs : WP.Stable g n) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => quotientClass C (B.group g n hs X)) :=
  (measurable_quotientClass_proved C).comp (B.measurableGroup g n hs).subtype_mk

theorem measurable_fixed_frame_sourceBallClass (C : QuotientClassicalGeometry)
    (B : SourceBundle A hcomplete) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => quotientBall C (B.group g n hs X) r) :=
  (measurable_quotientBall C r).comp (B.measurableGroup g n hs).subtype_mk

/-- A genuine source pushforward: probability uses the actual measurable map,
never merely the default ProbabilityMeasure.map instance. This is fixed-frame
rooting; the paper's separate uniform-area root bind retains its unique owner. -/
theorem fixed_frame_sourceBall_pushforward_isProbability (C : QuotientClassicalGeometry)
    (B : SourceBundle A hcomplete) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (hpos : G.wpMeasure g n (fun _ => 0) Set.univ ≠ 0) :
    IsProbabilityMeasure ((wpProbability G g n).map
      (fun X : G.Moduli g n (fun _ => 0) => quotientBall C (B.group g n hs X) r)) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fixed_frame_sourceBallClass C B g n hs r).aemeasurable).mpr inferInstance

end WP.V5.Local.QuotientClassBorel
