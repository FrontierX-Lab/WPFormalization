import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeRoot
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.SlotDictionary

/-! The measured native pruning root retains the exact indexed lengths of
the original cut curves along its intrinsic boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set _root_.Topology WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Stage1 WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {o : T.Orbit g n r}
  {f : Fin r → H.Primitive g n X} (ho : T.orbitMem o X f)

set_option maxHeartbeats 2000000 in
-- The native factory and the completion slot dictionary share dependent cut indices.
/-- Each boundary slot of the measured native root has the length of its
corresponding original cut edge. The correspondence retains the original
half-side index through the completion's boundary slot equivalence. -/
theorem exists_native_pruning_root_boundary_length (root : Fin (T.cut o).components)
    (hcuts : ∀ e, ∃ U, (T.cut o).IsSide e U) :
    let B := A.model g n X
    let R := (Cuts.cut o X f ho).piece root
    ∃ Q : IntrinsicPiece B,
      Q.point '' intrinsicInterior Q.model = R.point '' intrinsicInterior R.model ∧
      IsClosedEmbedding Q.point ∧
      (∀ s, Q.model.surface.area s ≤ B.surface.area (Q.point '' s)) ∧
      IntrinsicRegionData B Q ∧
      ∃ e : SameImageCompletionData Q R,
        ∀ j, Q.model.curves.length (Q.boundary.curve j) =
          H.length (f (((Cuts.cut o X f ho).halfSideEquiv root
            (IntrinsicCompletion.slotEquiv e j)).val.1)) := by
  let B := A.model g n X
  let R := (Cuts.cut o X f ho).piece root
  let hc := AC.complete_domain g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group UpperHalfPlane := source_lift_free B.surface l
  let F := physicalCut A X f
  let hs := physicalCut_simple A T AC o X f ho
  let hd := physicalCut_disjoint A T AC o X f ho
  obtain ⟨x, hx, hY, ⟨e⟩⟩ :=
    exists_original_component_native_completion A T AC Cuts o X f ho l root
  let Q := IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd x hx
  have hEq : Q.point '' intrinsicInterior Q.model = R.point '' intrinsicInterior R.model := by
    dsimp only [Q, IntrinsicULift.sourceFiniteCutPiece]
    rw [IntrinsicULift.sourcePiece_image]
    let FSL := cutClasses B.surface hc B.curves l F
    let hsl := PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F hs
    let hdl := PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F hd
    change (sourceIsometry B.surface hc l) ''
      (closedPieceAmbientMap l.group FSL x '' intrinsicInterior
        (OriginalBD.borderedGeometry l.group FSL x hx
          (source_lift_finite_area B.surface hc l) hsl hdl)) = _
    rw [IntrinsicBoundary.ambient_image_interior]
    exact hY
  have hEmb : IsClosedEmbedding Q.point := by
    have he : Q.point = R.point ∘ e.point := funext fun p => (e.ambient p).symm
    rw [he]
    exact (planar_cut_piece_closed_embedding A T AC Cuts ho root hcuts).comp
      e.point.toHomeomorph.isClosedEmbedding
  refine ⟨Q, hEq, hEmb, native_source_cut_area_le_image B hc l F hs hd x hx hEmb,
    IntrinsicULift.sourceFiniteCutPiece_region B hc l F hs hd x hx, e, ?_⟩
  intro j
  rw [← Q.length_preserved, native_completion_slot_label A T AC Cuts o X f ho l root x hx e j,
    (Cuts.cut o X f ho).boundary_eq, A.length_eq]

/-- A uniform pruning cutoff also bounds every intrinsic boundary circle
of the same measured, closed native root. -/
theorem exists_native_pruning_root_boundary_le (root : Fin (T.cut o).components)
    (hcuts : ∀ e, ∃ U, (T.cut o).IsSide e U) {δ : ℝ} (hshort : ∀ i, H.length (f i) ≤ δ) :
    let B := A.model g n X
    let R := (Cuts.cut o X f ho).piece root
    ∃ Q : IntrinsicPiece B,
      Q.point '' intrinsicInterior Q.model = R.point '' intrinsicInterior R.model ∧
      IsClosedEmbedding Q.point ∧
      (∀ s, Q.model.surface.area s ≤ B.surface.area (Q.point '' s)) ∧
      IntrinsicRegionData B Q ∧ Nonempty (SameImageCompletionData Q R) ∧
      ∀ j, Q.model.curves.length (Q.boundary.curve j) ≤ δ := by
  obtain ⟨Q, hEq, hEmb, hArea, hRegion, e, hlen⟩ :=
    exists_native_pruning_root_boundary_length A T AC Cuts ho root hcuts
  exact ⟨Q, hEq, hEmb, hArea, hRegion, ⟨e⟩, fun j => (hlen j).le.trans (hshort _)⟩

end WP.V5.EndpointCuts
