import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricTwoCrossingMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStraightenedMarkingWP

/-! Paths of original geometric pants decompositions lift to the actual
measured A and S moves, with exact changes of based representatives. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The two original sides of a named cuff belong to distinct pants. -/
def OriginalNativeCuffNonloop (D : ReferencePants R P g) (i : Fin (pantsDimension g n)) : Prop :=
  let C := actualReferencePantsCut R l P D
  let T := cutData l.group C.classes C.injective C.simple C.disjoint
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)
  T.edgeVertex (i, 0) ≠ T.edgeVertex (i, 1)

/-- One actual elementary geometric move or a choice of new labels and
based lifts of the same original projected geodesics. -/
inductive OriginalGeometricPantsMove :
    ReferencePants R P g → ReferencePants R P g → Prop
  | reorder {D E} (σ : Equiv.Perm (Fin (pantsDimension g n)))
      (hTrace : ∀ i, curveTrace (E.axis i) = curveTrace (D.axis (σ i))) :
      OriginalGeometricPantsMove D E
  | torus {D E} (i : Fin (pantsDimension g n))
      (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
      (hMeet : (curveTrace (D.axis i) ∩ curveTrace (E.axis i)).Nonempty)
      (hOne : (curveTrace (D.axis i) ∩ curveTrace (E.axis i)).Subsingleton) :
      OriginalGeometricPantsMove D E
  | fourEnded {D E} (i : Fin (pantsDimension g n))
      (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
      (hNe : curveTrace (E.axis i) ≠ curveTrace (D.axis i))
      (p q : OrbitSurface R.val) (hPQ : p ≠ q)
      (hTwo : curveTrace (E.axis i) ∩ curveTrace (D.axis i) = {p,q})
      (hOld : OriginalNativeCuffNonloop l D i) (hNew : OriginalNativeCuffNonloop l E i) :
      OriginalGeometricPantsMove D E

/-- Every exact physical move can be reversed on the same marked surface. -/
theorem OriginalGeometricPantsMove.symm {D E : ReferencePants R P g}
    (h : OriginalGeometricPantsMove l D E) : OriginalGeometricPantsMove l E D := by
  cases h with
  | reorder σ hTrace =>
    refine .reorder σ.symm (fun j => ?_)
    simpa only [Equiv.apply_symm_apply] using (hTrace (σ.symm j)).symm
  | torus i hTrace hMeet hOne =>
    exact .torus i (fun j => (hTrace j).symm)
      (by rwa [inter_comm]) (by rwa [inter_comm])
  | fourEnded i hTrace hNe p q hPQ hTwo hOld hNew =>
    exact .fourEnded i (fun j => (hTrace j).symm) hNe.symm p q hPQ
      (by rwa [inter_comm]) hNew hOld

set_option maxHeartbeats 1100000 in
-- The two dependent moves require simultaneous rebasing of the physical charts.
/-- Lift a geometric elementary step to actual measured steps, using the
literal signed periods of the original based intermediate cuffs. -/
theorem actual_reference_geometric_pants_move_lifts_to_measured_path
    (l₀ : SL2Lift (Deck R.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    {D E : ReferencePants R P g} {L : Fin n → ℝ}
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (h : OriginalGeometricPantsMove l₀ D E) :
    Relation.ReflTransGen OriginalUnorderedPantsMeasureMove ⟨D,C₀⟩ ⟨E,C₁⟩ := by
  cases h with
  | reorder σ hTrace =>
    exact Relation.ReflTransGen.single (Or.inr ⟨σ,hTrace⟩)
  | torus i hTrace hMeet hOne =>
    obtain ⟨E',hE',hMove⟩ :=
      exists_original_measurable_reference_once_crossing_cuff_move l₀ C₀ C₁ i hTrace hMeet hOne
    let C' := original_measurable_physical_chart_of_same_traces l₀ C₁ hE'
    let X : OriginalMarkedPantsChart P g L := ⟨E',C'⟩
    have hl : OriginalUnorderedPantsMeasureMove ⟨D,C₀⟩ X := Or.inl hMove
    have hr : OriginalUnorderedPantsMeasureMove X ⟨E,C₁⟩ := Or.inr ⟨Equiv.refl _,hE'⟩
    exact (Relation.ReflTransGen.single hl).tail hr
  | fourEnded i hTrace hNe p q hPQ hTwo hOld hNew =>
    obtain ⟨D',E',hD',hE',hMove⟩ :=
      exists_original_measurable_reference_two_crossing_cuff_move l₀ C₀ C₁ i
        hTrace hNe p q hPQ hTwo hOld hNew
    let X : OriginalMarkedPantsChart P g L :=
      ⟨D',original_measurable_physical_chart_of_same_traces l₀ C₀ hD'⟩
    let Y : OriginalMarkedPantsChart P g L :=
      ⟨E',original_measurable_physical_chart_of_same_traces l₀ C₁ hE'⟩
    have hl : OriginalUnorderedPantsMeasureMove ⟨D,C₀⟩ X :=
      Or.inr ⟨Equiv.refl _,fun j => (hD' j).symm⟩
    have hm : OriginalUnorderedPantsMeasureMove X Y := Or.inl hMove
    have hr : OriginalUnorderedPantsMeasureMove Y ⟨E,C₁⟩ :=
      Or.inr ⟨Equiv.refl _,hE'⟩
    exact ((Relation.ReflTransGen.single hl).tail hm).tail hr

/-- Lift a finite path of original physical geometric decompositions to
the marked measured paths. Each intermediate chart can be chosen freely. -/
theorem actual_reference_geometric_pants_paths_lift
    (l₀ : SL2Lift (Deck R.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    {D E : ReferencePants R P g} {L : Fin n → ℝ}
    (hCharts : ∀ D : ReferencePants R P g, Nonempty (MeasurablePhysicalFNCoordinates D L))
    (h : Relation.ReflTransGen (OriginalGeometricPantsMove l₀) D E)
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L) :
    Relation.ReflTransGen OriginalUnorderedPantsMeasureMove ⟨D,C₀⟩ ⟨E,C₁⟩ := by
  induction h with
  | refl =>
    exact Relation.ReflTransGen.single (Or.inr ⟨Equiv.refl _,fun _ => rfl⟩)
  | @tail E₀ E₁ _ hMove ih =>
    obtain ⟨C⟩ := hCharts E₀
    exact (ih C).trans (actual_reference_geometric_pants_move_lifts_to_measured_path l₀ C C₁ hMove)

/-- Connectivity by geometric moves on the marked surface gives original
marked measure invariance once the actual physical charts exist. -/
theorem actual_marked_WP_invariant_of_reference_geometric_pants_paths
    (l₀ : SL2Lift (Deck R.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    (F : BorderedWP.ClassicalFNCoordinates D L) (M : GeometricMarkingGroup P)
    (hCharts : ∀ E : ReferencePants R P g, Nonempty (MeasurablePhysicalFNCoordinates E L))
    (hPaths : ∀ (a : M.geometricAut) (E : ReferencePants R P g),
      (∀ i, (E.axis i).deck = a.val (D.axis i).deck) →
        Relation.ReflTransGen (OriginalGeometricPantsMove l₀) D E) :
    ∀ a : MappingClass P M, MeasurePreserving
      (BorderedWP.move P L (BorderedWP.actualBorderedInversePrecompositionAction P L M) a)
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) := by
  apply actual_marked_WP_invariant_of_unordered_pants_paths l₀ F M
  intro a E hDeck
  obtain ⟨C⟩ := hCharts E
  exact ⟨C, actual_reference_geometric_pants_paths_lift l₀ hCharts
    (hPaths a E hDeck) (.ofClassical F) C⟩

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (st : Stable g n)

local notation "R₀" => (W.typeData g n st).reference
local notation "P₀" => (W.typeData g n st).referencePeripheral

set_option maxHeartbeats 1100000 in
-- Elaborate the underlying actual rebased charts in the two dependent move cases.
/-- Lift a geometric elementary step to actual measured steps, using the
literal signed periods of the original based intermediate cuffs. -/
theorem actual_geometric_pants_move_lifts_to_measured_path
    (l₀ : SL2Lift (Deck (R₀).val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    {D E : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g} {L : Fin n → ℝ}
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (h : OriginalGeometricPantsMove l₀ D E) :
    Relation.ReflTransGen OriginalUnorderedPantsMeasureMove ⟨D,C₀⟩ ⟨E,C₁⟩ := by
  exact actual_reference_geometric_pants_move_lifts_to_measured_path l₀ C₀ C₁ h

/-- Lift a finite path of original physical geometric decompositions to
the marked measured paths. Each intermediate chart can be chosen freely. -/
theorem actual_geometric_pants_paths_lift
    (l₀ : SL2Lift (Deck (R₀).val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    {D E : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g} {L : Fin n → ℝ}
    (hCharts : ∀ D : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g, Nonempty (MeasurablePhysicalFNCoordinates D L))
    (h : Relation.ReflTransGen (OriginalGeometricPantsMove l₀) D E)
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L) :
    Relation.ReflTransGen OriginalUnorderedPantsMeasureMove ⟨D,C₀⟩ ⟨E,C₁⟩ := by
  exact actual_reference_geometric_pants_paths_lift l₀ hCharts h C₀ C₁

/-- Connectivity by geometric moves on the marked surface gives original
marked measure invariance once the actual physical charts exist. -/
theorem actual_marked_WP_invariant_of_geometric_pants_paths
    (l₀ : SL2Lift (Deck (R₀).val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    {D : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g} {L : Fin n → ℝ}
    (F : BorderedWP.ClassicalFNCoordinates D L) (M : GeometricMarkingGroup P₀)
    (hCharts : ∀ E : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g, Nonempty (MeasurablePhysicalFNCoordinates E L))
    (hPaths : ∀ (a : M.geometricAut) (E : ReferencePants (W.typeData g n st).reference
      (W.typeData g n st).referencePeripheral g),
      (∀ i, (E.axis i).deck = a.val (D.axis i).deck) →
        Relation.ReflTransGen (OriginalGeometricPantsMove l₀) D E) :
    ∀ a : MappingClass P₀ M, MeasurePreserving
      (BorderedWP.move P₀ L (BorderedWP.actualBorderedInversePrecompositionAction P₀ L M) a)
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) := by
  exact actual_marked_WP_invariant_of_reference_geometric_pants_paths l₀ F M hCharts hPaths

end WP.V5.BoundaryRelabelProposal
