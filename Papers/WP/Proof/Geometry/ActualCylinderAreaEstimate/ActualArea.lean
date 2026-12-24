import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.RelativeArea
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.FrontierWaist
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.ActualFrontier
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.CuffGenerator
import Papers.WP.Proof.Geometry.ActualCylinderRelativeArea.AxisWaist
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeOpen
import Papers.WP.Proof.Critical.PantsClusterDomain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CylinderAreaEstimate
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric
open WP.V5.Stage1.CylinderArea WP.V5.Stage1.HyperbolicH1
open WP.V5.Stage1.CyclicFrontier
open WP.V5.Stage1.NativeFaceConvex
open WP.V5.Stage1.NativeCusp WP.V5.Stage1.CylinderCompact WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric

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

/-- OWN actual boundary-cylinder PER-FACE area estimate, on the SAME
finite-area native face and same proper Borel model region. Actual source
cuff/period, all-frontier waist, compact GG, weighted quotient area/H1 and
finite weighted-area limit are supplied internally; no desired budget or
full-half-cylinder metric model is assumed. -/
theorem actual_boundary_face_area_le_model_graph
    (c:graphFaces B hc l s z hz N hN hNon)
    (hC:IsBoundaryFillingCylinder (Q).model (Q).boundary
      (graphFaceRegion B hc l s z hz N hN hNon c))
    (x:ℍ) (hx:OrbitSurface.projection K x∈J '' graphFaceRegion B hc l s z hz N hN hNon c):
    let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H:=componentGroup K U x
    let W:=connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    let A:=OrbitSurface.projection H '' W
    letI :DiscreteTopology H:=SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI :IsCancelSMul H ℍ:=SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c)≤
      (Measure.hausdorffMeasure 1:Measure (OrbitSurface H))
        (frontier A∩SubgroupLoops.inclusion H K (componentGroup_le K U x) ⁻¹'
          (J '' nativeGraph B hc l s z hz N hN hNon)):=by
  let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
  let H:=componentGroup K U x
  let W:=connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  let A:=OrbitSurface.projection H '' W
  let T:Set (OrbitSurface H):=frontier A∩SubgroupLoops.inclusion H K
    (componentGroup_le K U x) ⁻¹' (J '' nativeGraph B hc l s z hz N hN hNon)
  let :DiscreteTopology H:=SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let :IsCancelSMul H ℍ:=SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  obtain ⟨hA,ha,hfinite,_himage⟩:=actual_cylindrical_face_cover_area B hc l s z hz N hN hNon c (Or.inl hC) x hx
  obtain ⟨j,e,hj⟩:=hC
  obtain ⟨g,hg,hgroup,_hperiod,hwaist⟩:=actual_boundary_face_frontier_waist B hc l s z hz N hN hNon c e j hj x hx
  have hT:MeasurableSet T:=isClosed_frontier.measurableSet.inter
    ((SubgroupLoops.inclusion H K (componentGroup_le K U x)).continuous.measurable
      (((nativeGraph_compact B hc l s z hz N hN hNon).image
        (actual_full_orbit_isometry B hc l s z hz N hN hNon).continuous).isClosed.measurableSet))
  have hU:MeasurableSet U:=
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).measurableEmbedding.measurableSet_image.mpr
      (actual_native_face_region_measurable B hc l s z hz N hN hNon c)
  have hW:MeasurableSet W:=component_measurableSet K U hU x hx
  have hpre:OrbitSurface.projection H ⁻¹' A=W:=preimage_imageDomain H W (componentGroup_invariant K U x)
  have hlocal:∀Kc:Set ℍ,IsCompact Kc→(Measure.hausdorffMeasure 1:Measure ℍ)
      (frontier (OrbitSurface.projection H ⁻¹' A)∩Kc)<⊤:=by
    rw [hpre]
    exact actual_component_lift_frontier_compact_hyperbolicH1_lt_top B hc l s z hz N hN hNon c x
  have hz:∀w:ℍ,OrbitSurface.projection H w∈frontier A→OrbitSurface.projection H w∉T→
      (normalizedPoint g hg w).re=0:=by
    intro w hw hn
    apply hwaist w hw
    intro hG
    have hdom: w∈(Q).model.surface.domain:=
      (actual_frontier_representative_native B hc l s z hz N hN hNon c x w hw).1
    have hpi:=CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hdom
    apply hn
    refine ⟨hw,?_⟩
    exact ⟨(Q).model.surface.project w,hG,hpi⟩
  have hb:=actual_cyclic_subset_area_le_graph H g hg hgroup A T hA hT inter_subset_left hfinite hz hlocal
  exact ha.symm.le.trans hb

end WP.V5.Stage1.CylinderAreaEstimate
