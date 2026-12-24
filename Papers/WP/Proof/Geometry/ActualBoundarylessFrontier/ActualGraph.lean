import Papers.WP.Proof.Geometry.ActualBoundarylessFrontier.Topology
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeOpen
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativePoints

noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
namespace WP.V5.Stage1.BoundarylessFrontier
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric CyclicFrontier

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

/-- Same actual face, genuine ambient openness, and the already-proved
relative frontier theorem remove the extra physical-subspace boundary. -/
theorem actual_open_face_frontier_graph
    (c : graphFaces B hc l s z hz N hN hNon)
    (hopen : IsOpen (J '' graphFaceRegion B hc l s z hz N hN hNon c)) :
    frontier (J '' graphFaceRegion B hc l s z hz N hN hNon c) ⊆
      J '' nativeGraph B hc l s z hz N hN hNon :=
  (closedEmbedding_frontier_open_image J
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon) _ hopen).trans
      (image_mono (actual_native_face_frontier_subset_graph B hc l s z hz N hN hNon c))

theorem actual_open_component_frontier_graph
    (c : graphFaces B hc l s z hz N hN hNon)
    (hopen : IsOpen (J '' graphFaceRegion B hc l s z hz N hN hNon c)) (x : ℍ) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    frontier A ⊆ SubgroupLoops.inclusion H K (componentGroup_le K U x) ⁻¹'
      (J '' nativeGraph B hc l s z hz N hN hNon) :=
  (component_quotient_frontier_maps_frontier K _ x).trans
    (preimage_mono (actual_open_face_frontier_graph B hc l s z hz N hN hNon c hopen))

/-- Cusp branch: ambient openness is PRODUCED from the actual source
cylinder. No cusp/cuff disjointness or holonomy premise is assumed. -/
theorem actual_cusp_component_frontier_graph
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    frontier A ⊆ SubgroupLoops.inclusion H K (componentGroup_le K U x) ⁻¹'
      (J '' nativeGraph B hc l s z hz N hN hNon) := by
  obtain ⟨⟨e⟩,_⟩ := hC
  have ho := (NativeCusp.actual_cusp_cylinder_open_interior B hc l s z hz N hN hNon _ e).2.1
  exact actual_open_component_frontier_graph B hc l s z hz N hN hNon c ho x

/-- Plane branch: the actual metric lift supplies ambient openness;
topology alone is not silently promoted to a metric chart. -/
theorem actual_plane_component_frontier_graph
    (c : graphFaces B hc l s z hz N hN hNon)
    (he : Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c) ≃ₜ ℂ)) (x : ℍ) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    frontier A ⊆ SubgroupLoops.inclusion H K (componentGroup_le K U x) ⁻¹'
      (J '' nativeGraph B hc l s z hz N hN hNon) := by
  obtain ⟨L,hLo,hLi,_⟩ := actual_plane_face_metric_lift B hc l s z hz N hN hNon c he
  have himg : OrbitSurface.projection K '' range L =
      J '' graphFaceRegion B hc l s z hz N hN hNon c := by
    ext p
    constructor
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      exact ⟨q.val,q.property,(hLi q).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨L ⟨q,hq⟩,mem_range_self _,hLi ⟨q,hq⟩⟩
  have ho : IsOpen (J '' graphFaceRegion B hc l s z hz N hN hNon c) :=
    himg ▸ (OrbitSurface.isOpenQuotientMap_projection K).isOpenMap _ hLo.isOpen_range
  exact actual_open_component_frontier_graph B hc l s z hz N hN hNon c ho x

end WP.V5.Stage1.BoundarylessFrontier
