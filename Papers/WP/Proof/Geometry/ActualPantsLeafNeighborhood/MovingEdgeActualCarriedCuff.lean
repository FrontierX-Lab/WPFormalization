import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCutCarriedBoundary
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Geometry.ActualCutCoarsening

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.SourceLoops WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "E" => sourceIsometry (B).surface hc l
local notation "e" => primitiveEquiv (B).surface hc (B).curves l
local notation "F" => cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
local notation "Q" => Cuts.cut o X κ hκ
local instance movingCarriedCuffDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance movingCarriedCuffFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

include l in
/-- A free representative on an actual open cut piece determines an
incident half-side of the exact physical cuff, not just its class. -/
theorem moving_edge_actual_carried_loop_cuff_incidence
    (s : Fin k) (c : Fin (T.cut o).components) (f : ClosedLoop (B).surface.Point)
    (hf : (primitiveLoop B (A.primitiveEquiv g n X (κ s))).UnorientedFreelyHomotopic f)
    (hPlace : f.trace ⊆ pruningPieceInterior (Q) c) :
    ∃ b : Fin 2, (T.cut o).edgeVertex (s,b) = c := by
  classical
  let γ := A.primitiveEquiv g n X (κ s)
  let b := e γ
  let a := axisToSL (B).surface l ((B).curves.representative γ)
  obtain ⟨x,hx,hCore⟩ := exists_original_component_native_image A T AC o X κ hκ l (Q) c
  have hF : b ∈ F := Finset.mem_map.mpr ⟨γ,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,rfl⟩
  have hEq : Classes.classOf l.group (Classes.representative l.group b) = Classes.classOf l.group a := by
    rw [Classes.class_representative]
    rfl
  have hPull := mapLoop_unoriented (E).symm hf
  rw [pull_source_primitiveLoop] at hPull
  have hClass := ClosedLoop.unoriented_trans
    ((FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mpr hEq) hPull
  have hCore' : E '' ambientComponentImage l.group F x = pruningPieceInterior (Q) c := hCore
  have hInside : (mapLoop (E).symm f).trace ⊆ ambientComponentImage l.group F x := by
    rw [mapLoop_trace]
    apply (Set.image_subset_image_iff (E).injective).mp
    rw [Set.image_image,hCore']
    simpa only [IsometryEquiv.apply_symm_apply, Set.image_id'] using hPlace
  have hFront := moving_edge_carried_cut_cuff_in_actual_frontier l.group F x hx b hF _
    hClass hInside
  have hNative := image_mono (f := E) hFront
  have hEFront : E '' frontier (ambientComponentImage l.group F x) =
      frontier (E '' ambientComponentImage l.group F x) := (E).toHomeomorph.image_frontier _
  rw [primitiveEquiv_trace (B).surface hc (B).curves l γ,hEFront,hCore'] at hNative
  obtain ⟨y,hy⟩ := WP.Critical.PantsCluster.primitive_trace_nonempty B γ
  obtain ⟨s',j,hj,hOther⟩ :=
    (mem_pruningPiece_frontier (ho := hκ) AC Cuts).mp (hNative hy)
  have hEq : s' = s := by
    by_contra hne
    have hd := (AC.disjoint_iff g n X _ _ ((T.orbit_injective o X κ hκ).ne hne)).mp
      (T.orbit_disjoint o X κ hκ s' s hne)
    exact Set.disjoint_left.mp hd hOther hy
  exact ⟨j,hEq ▸ hj⟩

end WP.V5.Stage1.LeafNeighborhood
