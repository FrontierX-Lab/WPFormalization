import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Optimization
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Root
import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions

/-! Actual fixed chain quotient and physical orbit quotient, with exactly
the original root and unnormalized area. No new geometry/law fields. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftQuotientBallTransfer
open MeasureTheory Common VertexRoot GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry

def graftPointed (g : GraftedData) (G : GraftMetricRegularity g) : PointedMeasured where
  Carrier := GraftedSurface g G
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := graftedAreaRoot g G
  measure := graftedArea g G

def graftProper (g : GraftedData) (R : GraftDevelopingRealization g) : ProperPointedMeasured where
  toPointedMeasured := graftPointed g R.regular.metric
  proper := R.regular.proper
  locallyFinite := R.regular.locallyFinite

/-- The normal realization identifies these SAME carriers, not an
arbitrary completed space or a separately chosen probability model. -/
theorem actual_realization_rooted_measure_isometry (C : QuotientClassicalGeometry)
    (g : GraftedData) (R : GraftDevelopingRealization g) :
    RootedMeasuredIsometry (graftPointed g R.regular.metric)
      (quotientPointedAt C (actualGraftGroup R.atlas R.holonomy)
        (projection (actualGraftGroup R.atlas R.holonomy) g.mark.2.2.val)).toPointedMeasured := by
  exact ⟨R.isometry,R.root_develops,R.area_preserving.map_eq⟩

def codeMarkedPointed (q : FiniteUniformRootMark.MarkedCode)
    (R : DevelopingRealization (.inl (FiniteUniformRootMark.forgetMark q))) : PointedMeasured where
  Carrier := GluedSurface (.inl (FiniteUniformRootMark.forgetMark q)) R.regular.metric
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := pieceMap (.inl (FiniteUniformRootMark.forgetMark q)) R.regular.metric
    (FiniteAnySidePriorProposal.finiteMarkedVertex q) q.2.2.2.2
  measure := gluedArea (.inl (FiniteUniformRootMark.forgetMark q)) R.regular.metric

/-- The original finite selected AREA point, not the incoming cusp/edge
root. No zero frame, midpoint or relative label offset is substituted. -/
theorem actual_code_realization_rooted_measure_isometry (C : QuotientClassicalGeometry)
    (q : FiniteUniformRootMark.MarkedCode)
    (R : DevelopingRealization (.inl (FiniteUniformRootMark.forgetMark q))) :
    RootedMeasuredIsometry (codeMarkedPointed q R)
      (quotientPointedAt C (actualGroup R.atlas R.holonomy)
        (projection (actualGroup R.atlas R.holonomy)
          (R.atlas.chart (FiniteAnySidePriorProposal.finiteMarkedVertex q) • q.2.2.2.2.val))).toPointedMeasured := by
  exact ⟨R.isometry,R.onPieces _ _,R.area_preserving.map_eq⟩

end WP.V5.Brownian.BC.GraftQuotientBallTransfer
