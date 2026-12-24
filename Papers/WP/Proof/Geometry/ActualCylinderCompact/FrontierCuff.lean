import Papers.WP.Proof.Geometry.ActualCylinderCompact.SelectedWaist
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeOpen
import Papers.WP.Proof.Critical.PantsClusterDomain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CylinderCompact
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric
open WP.V5.Stage1.NativeCusp WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Every SAME actual quotient frontier representative outside the graph
projects to the selected original physical cuff. Relative component
closedness and genuine interior recognition discharge the extra physical
boundary possibility; it is not assumed away or replaced by zero measure. -/
theorem actual_boundary_face_frontier_selected_cuff
    (c:graphFaces B hc l s z hz N hN hNon)
    (e:(LoopCircle × Ici (0:ℝ))≃ₜgraphFaceRegion B hc l s z hz N hN hNon c)
    (j:Fin (Q).model.boundaries)
    (hj:range (fun v:LoopCircle=>(e (v,⟨0,by simp⟩)).val)=
      (Q).model.curves.trace ((Q).boundary.curve j))
    (x w:ℍ)
    (hw:OrbitSurface.projection (componentGroup K
      (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) w∈
      frontier (OrbitSurface.projection (componentGroup K
        (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) ''
        connectedComponentIn (OrbitSurface.projection K ⁻¹'
          (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x))
    (hng:(Q).model.surface.project w∉nativeGraph B hc l s z hz N hN hNon):
    (Q).model.surface.project w∈(Q).model.curves.trace ((Q).boundary.curve j):=by
  let C:=graphFaceRegion B hc l s z hz N hN hNon c
  let U:=J '' C
  have hnative:=actual_frontier_representative_native B hc l s z hz N hN hNon c x w hw
  have hpi:=CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hnative.1
  have hfront:OrbitSurface.projection K w∈frontier U:=
    component_quotient_frontier_maps_frontier K U x hw
  have hpcl:(Q).model.surface.project w∈closure C:=by
    have hcl:OrbitSurface.projection K w∈J '' closure C:=
      (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).closure_image_eq C ▸ hfront.1
    obtain ⟨p,hp,hpJ⟩:=hcl
    have he:p=(Q).model.surface.project w:=
      (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective (hpJ.trans hpi.symm)
    exact he ▸ hp
  have hpC:(Q).model.surface.project w∈C:=by
    by_contra hn
    exact hng (actual_native_face_frontier_subset_graph B hc l s z hz N hN hNon c
      ⟨hpcl,fun hi=>hn (interior_subset hi)⟩)
  exact actual_boundary_cylinder_physical_point_selected_cuff B hc l s z hz N hN hNon C e j hj
    ⟨(Q).model.surface.project w,hpC⟩ (hnative.2.resolve_left hng)

/-- The original hC source supplies ONE selected slot before ALL lift
components and ALL frontier representatives; no independent cuff label is
added to the source interface. -/
theorem actual_boundary_face_frontier_selected_cuff_exists
    (c:graphFaces B hc l s z hz N hN hNon)
    (hC:IsBoundaryFillingCylinder (Q).model (Q).boundary
      (graphFaceRegion B hc l s z hz N hN hNon c)):
    ∃j:Fin (Q).model.boundaries,∀(x w:ℍ),
      OrbitSurface.projection (componentGroup K
        (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) w∈
      frontier (OrbitSurface.projection (componentGroup K
        (J '' graphFaceRegion B hc l s z hz N hN hNon c) x) ''
        connectedComponentIn (OrbitSurface.projection K ⁻¹'
          (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)→
      (Q).model.surface.project w∉nativeGraph B hc l s z hz N hN hNon→
      (Q).model.surface.project w∈(Q).model.curves.trace ((Q).boundary.curve j):=by
  obtain ⟨j,e,hj⟩:=hC
  exact ⟨j,fun x w hw hng=>actual_boundary_face_frontier_selected_cuff B hc l s z hz N hN hNon
    c e j hj x w hw hng⟩

end WP.V5.Stage1.CylinderCompact
