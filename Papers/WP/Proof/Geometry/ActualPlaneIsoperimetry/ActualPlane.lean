import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.TrivialComponent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.PlaneArea
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.HyperbolicH1
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
  (z:ℍ) (hz:B.surface.project z∈carrier B s)
variable (N:EmbeddedNetwork.{u,0} B.surface.Point) [hConn:PreconnectedSpace N.support]
  (hN:N.support=carrier B s) (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group
  (CorePI1.actualBoundaryCut B hc l s z hz N hN hNon) z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local notation "C" => graphFaces B hc l s z hz N hN hNon
include hConn
local instance sourceDiscrete:DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance sourceFree:IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l

/-- The actual plane model supplies contractibility of the SAME full-orbit
face image. No metric conclusion is inferred from the model homeomorphism. -/
theorem actual_plane_face_group_bot (c:C)
    (he:Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c)≃ₜℂ))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' graphFaceRegion B hc l s z hz N hN hNon c):
    componentGroup K (J '' graphFaceRegion B hc l s z hz N hN hNon c) x=⊥:=by
  let A:=graphFaceRegion B hc l s z hz N hN hNon c
  let U:=J '' A
  let eJ: A≃ₜU:=(actual_full_orbit_isometry B hc l s z hz N hN hNon).isEmbedding.homeomorphImage A
  let eU:U≃ₜℂ:=eJ.symm.trans he.some
  let :ContractibleSpace U:=eU.contractibleSpace
  let :LocallyPathConnectedSpace U:=eU.symm.locallyPathConnectedSpace
  exact componentGroup_eq_bot_of_contractible K U x hx

/-- Genuine same-cover finite-area representation of an ACTUAL plane face.
The quotient is literally by its computed trivial component subgroup. -/
theorem actual_plane_face_cover_area (c:C)
    (he:Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c)≃ₜℂ))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' graphFaceRegion B hc l s z hz N hN hNon c):
    let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H:=componentGroup K U x
    let A:=OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI :DiscreteTopology H:=SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI :IsCancelSMul H ℍ:=SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    MeasurableSet A ∧ OrbitSurface.area H A=
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      OrbitSurface.area H A≠⊤:=by
  let A0:=graphFaceRegion B hc l s z hz N hN hNon c
  let U:=J '' A0
  let H:=componentGroup K U x
  let :DiscreteTopology H:=SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let :IsCancelSMul H ℍ:=SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  let eJ:A0≃ₜU:=(actual_full_orbit_isometry B hc l s z hz N hN hNon).isEmbedding.homeomorphImage A0
  let eU:U≃ₜℂ:=eJ.symm.trans he.some
  let :PathConnectedSpace U:=eU.symm.pathConnectedSpace
  have hU:MeasurableSet U:=
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).measurableEmbedding.measurableSet_image.mpr
      (actual_native_face_region_measurable B hc l s z hz N hN hNon c)
  have harea:OrbitSurface.area H (OrbitSurface.projection H ''
      connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x)=(Q).model.surface.area A0:=
    (component_area_eq_region K U hU x hx).trans
      (actual_native_area_eq_orbit_image B hc l s z hz N hN hNon A0).symm
  refine ⟨component_quotient_image_measurableSet K U hU x hx,harea,?_⟩
  rw [harea]
  exact ne_top_of_le_ne_top (Q).model.surface.finite_area (measure_mono (subset_univ _))

/-- OWN PLANE branch: the literal native face area is bounded by the full
frontier H1 of its SAME actual component quotient. All normal cover,
Borel, local frontier-length and density hypotheses are derived internally. -/
theorem actual_plane_face_area_le_model_frontier (c:C)
    (he:Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c)≃ₜℂ))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' graphFaceRegion B hc l s z hz N hN hNon c):
    let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H:=componentGroup K U x
    let A:=OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI :DiscreteTopology H:=SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI :IsCancelSMul H ℍ:=SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c)≤
      (Measure.hausdorffMeasure 1:Measure (OrbitSurface H)) (frontier A):=by
  let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
  let H:=componentGroup K U x
  let W:=connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  let A:=OrbitSurface.projection H '' W
  let :DiscreteTopology H:=SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let :IsCancelSMul H ℍ:=SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  have hH:H=⊥:=actual_plane_face_group_bot B hc l s z hz N hN hNon c he x hx
  have hU:MeasurableSet U:=
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).measurableEmbedding.measurableSet_image.mpr
      (actual_native_face_region_measurable B hc l s z hz N hN hNon c)
  have hW:MeasurableSet W:=component_measurableSet K U hU x hx
  have ht:=trivial_quotient_area_frontier H hH W hW
  obtain ⟨_hA,ha,hfinite⟩:=actual_plane_face_cover_area B hc l s z hz N hN hNon c he x hx
  have hfW:(volume:Measure ℍ) W≠⊤:=by rwa [←ht.1]
  have hb:=finite_area_plane_set_le_frontier_hausdorff_one W hW hfW
    (fun T hT hp=>ne_of_lt (actual_lifted_face_euclidean_frontier_local_finite B hc l s z hz N
      hN hNon c x T hT hp))
  exact (ha.symm.trans ht.1).le.trans (hb.trans ht.2.symm.le)

end WP.V5.Stage1.PlaneArea
