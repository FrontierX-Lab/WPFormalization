import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMixedSlicePhysicalTwist

/-! Changing a based oriented representative of an unchanged physical
cut keeps the exact same original marked measurable coordinates. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Stage1.CoherentLift

universe u v w

/-- Rebase the chosen upstairs lifts of any of the original physical
reference cuffs, preserving the same full marked chart and measure. -/
def original_bordered_measurable_physical_chart_of_same_traces
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W) {g n : ℕ} (st : Stable g n)
    {D E : ReferencePants (W.typeData g n st).reference (W.typeData g n st).referencePeripheral g}
    {L : Fin n → ℝ} (C₀ : MeasurablePhysicalFNCoordinates D L)
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hTrace : ∀ i, curveTrace (D.axis i) = curveTrace (E.axis i)) :
    MeasurablePhysicalFNCoordinates E L where
  chart := C₀.chart
  physicalTwists rho i t := by
    obtain ⟨f,_,_,_,hExist,_⟩ := original_bordered_joint_physical_waist_action W J st E i l
    exact (hExist rho t).imp (fun _ h => h.1)
  actualLength rho i := (original_same_trace_measurable_chart_reads_physical_cuff l C₀ i i (hTrace i)).1 rho
  actualTwist rho tau i t h := (original_same_trace_measurable_chart_reads_physical_cuff l C₀ i i (hTrace i)).2 rho tau t h

#print axioms original_bordered_measurable_physical_chart_of_same_traces

end WP.V5.BoundaryRelabelProposal
