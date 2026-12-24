import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricOnceCrossingCuff
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedWPPantsMoveChain
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMixedSlicePhysicalTwist

/-! The original marked measure is preserved for any two physical charts
whose single changed cuff crosses exactly once on the actual surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel FiniteCut.MarkedCut

section ReferenceOnly

variable {R₀ : CofiniteSurfaceGroup} {g n : ℕ} {P₀ : PeripheralSystem R₀.val n}
  {D E : ReferencePants R₀ P₀ g} {L : Fin n → ℝ}

set_option maxHeartbeats 900000 in
-- The two actual auxiliary-coordinate structures must elaborate in one slice.
/-- The exact original S move comes from the single projected intersection
after aligning the new based axis and preserving its full chart. -/
theorem exists_original_measurable_reference_once_crossing_cuff_move
    (l : SL2Lift (Deck R₀.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hTrace : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hMeet : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Nonempty)
    (hOne : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton) :
    ∃ (E' : ReferencePants R₀
      P₀ g)
      (hE' : ∀ j, curveTrace (E.axis j) = curveTrace (E'.axis j)),
      let C' := original_measurable_physical_chart_of_same_traces l C₁ hE'
      OriginalMarkedPantsMeasureMove ⟨D, C₀⟩ ⟨E', C'⟩ := by
  have hf := actual_reference_native_finite_area R₀ l
  obtain ⟨E', hE', S, T, hS, hT⟩ :=
    exists_actual_aligned_geometric_once_crossing_cuff R₀ l D E hf e hMeet hOne
  have hKeep (j : {j // j ≠ e}) : curveTrace (D.axis j.val) = curveTrace (E'.axis j.val) :=
    (hTrace j).trans (hE' j.val)
  exact ⟨E', hE', OriginalMarkedPantsMeasureMove.torus e hKeep S T hS hT⟩

/-- One transverse projected intersection and identical spectator traces
give equality of the original measurable measures with any choice of lift. -/
theorem original_measurable_reference_once_crossing_cuff_measure
    (l : SL2Lift (Deck R₀.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hTrace : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hMeet : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Nonempty)
    (hOne : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton) :
    C₀.measure = C₁.measure := by
  obtain ⟨E', hE', hMove⟩ :=
    exists_original_measurable_reference_once_crossing_cuff_move l C₀ C₁ e
      hTrace hMeet hOne
  exact actual_marked_pants_path_preserves_measure l (Relation.ReflTransGen.single hMove)

end ReferenceOnly

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {g n : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
variable {D E : ReferencePants (W.typeData g n st).reference
  (W.typeData g n st).referencePeripheral g} {L : Fin n → ℝ}

/-- Rebase each actual projected cuff and its physical action using only
the original auxiliary surface source. The measurable chart is identical. -/
def original_measurable_physical_chart_of_same_traces_native
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C : MeasurablePhysicalFNCoordinates D L)
    (hTrace : ∀ i, curveTrace (D.axis i) = curveTrace (E.axis i)) :
    MeasurablePhysicalFNCoordinates E L :=
  original_measurable_physical_chart_of_same_traces l C hTrace

set_option maxHeartbeats 900000 in
-- The two actual auxiliary-coordinate structures must elaborate in one slice.
/-- The exact original S move comes from the single projected intersection
after aligning the new based axis and preserving its full chart. -/
theorem exists_original_measurable_geometric_once_crossing_cuff_move
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hTrace : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hMeet : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Nonempty)
    (hOne : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton) :
    ∃ (E' : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g)
      (hE' : ∀ j, curveTrace (E.axis j) = curveTrace (E'.axis j)),
      let C' := original_measurable_physical_chart_of_same_traces_native W st l C₁ hE'
      OriginalMarkedPantsMeasureMove ⟨D, C₀⟩ ⟨E', C'⟩ := by
  exact exists_original_measurable_reference_once_crossing_cuff_move l C₀ C₁ e hTrace hMeet hOne

/-- One transverse projected intersection and identical spectator traces
give equality of the original measurable measures with any choice of lift. -/
theorem original_measurable_geometric_once_crossing_cuff_measure
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hTrace : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hMeet : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Nonempty)
    (hOne : (curveTrace (D.axis e) ∩ curveTrace (E.axis e)).Subsingleton) :
    C₀.measure = C₁.measure := by
  exact original_measurable_reference_once_crossing_cuff_measure l C₀ C₁ e hTrace hMeet hOne

end WP.V5.BoundaryRelabelProposal
