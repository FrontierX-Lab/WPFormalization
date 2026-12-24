import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalSidesEmbedding
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalSidesNativeArea

/-! The original pruning root has a canonical measured realization from
the native finite cut of the same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set _root_.Topology WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Local.Joint WP.V5.Local.CoreSL WP.Critical.PantsCluster

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {o : T.Orbit g n r}
  {f : Fin r → H.Primitive g n X} (ho : T.orbitMem o X f)

/-- The native model of the root of the given pruning cut occupies exactly
its original open region. It embeds the entire closed piece and its side
areas transfer to the original surface. -/
theorem exists_native_pruning_root (root : Fin (T.cut o).components)
    (hcuts : ∀ e, ∃ U, (T.cut o).IsSide e U) :
    let B := A.model g n X
    let R := (Cuts.cut o X f ho).piece root
    ∃ Q : IntrinsicPiece B,
      Q.point '' intrinsicInterior Q.model = R.point '' intrinsicInterior R.model ∧
      IsClosedEmbedding Q.point ∧
      (∀ s, Q.model.surface.area s ≤ B.surface.area (Q.point '' s)) ∧
      IntrinsicRegionData B Q ∧ Nonempty (SameImageCompletionData Q R) := by
  let B := A.model g n X
  let R := (Cuts.cut o X f ho).piece root
  let hc := AC.complete_domain g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group UpperHalfPlane := source_lift_free B.surface l
  let F := physicalCut A X f
  let hs := physicalCut_simple A T AC o X f ho
  let hd := physicalCut_disjoint A T AC o X f ho
  obtain ⟨x, hx, _, ⟨e⟩⟩ :=
    exists_original_component_native_completion A T AC Cuts o X f ho l root
  let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd x hx
  have he : Q.point = R.point ∘ e.point := funext fun p => (e.ambient p).symm
  have hi : e.point '' intrinsicInterior Q.model = intrinsicInterior R.model := by
    ext p
    rw [intrinsic_interior_eq_compl_boundary, intrinsic_interior_eq_compl_boundary]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact fun h => hq ((e.boundary q).mpr h)
    · intro hp
      obtain ⟨q, rfl⟩ := e.point.surjective p
      exact ⟨q, fun h => hp ((e.boundary q).mp h), rfl⟩
  have hEq : Q.point '' intrinsicInterior Q.model = R.point '' intrinsicInterior R.model := by
    rw [he, Set.image_comp, hi]
  have hEmb : IsClosedEmbedding Q.point := by
    rw [he]
    exact (planar_cut_piece_closed_embedding A T AC Cuts ho root hcuts).comp
      e.point.toHomeomorph.isClosedEmbedding
  exact ⟨Q, hEq, hEmb, native_source_cut_area_le_image B hc l F hs hd x hx hEmb,
    WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece_region B hc l F hs hd x hx, ⟨e⟩⟩

end WP.V5.EndpointCuts
