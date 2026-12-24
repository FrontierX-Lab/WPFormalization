import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.ActualFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Topology MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.HyperbolicH1
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier
open WP.V5.Stage1.NativeFaceConvex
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
local notation "G" => nativeGraph B hc l s z hz N hN hNon
local notation "C" => graphFaces B hc l s z hz N hN hNon


attribute [local instance] actualLift_discrete actualLift_free

/-- Inside the open positive half-plane, the coordinate frontier is
EXACTLY the image of the original frontier. Extra real-axis accumulation
points are not silently deleted from the Euclidean frontier globally. -/
theorem coordinate_frontier_inter_positive_compact (W:Set ℍ) (T:Set ℂ)
    (hT:T⊆range UpperHalfPlane.coe):
    frontier (UpperHalfPlane.coe '' W)∩T=
      UpperHalfPlane.coe '' (frontier W∩(UpperHalfPlane.coe ⁻¹' T)):=by
  have hp:UpperHalfPlane.coe ⁻¹' frontier (UpperHalfPlane.coe '' W)=frontier W:=by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      UpperHalfPlane.continuous_coe,preimage_image_eq _ UpperHalfPlane.coe_injective]
  ext w
  constructor
  · rintro ⟨hw,hwT⟩
    obtain ⟨z,rfl⟩:=hT hwT
    exact ⟨z,⟨hp ▸ hw,hwT⟩,rfl⟩
  · rintro ⟨z,⟨hz,hzT⟩,rfl⟩
    refine ⟨?_,hzT⟩
    change z∈UpperHalfPlane.coe ⁻¹' frontier (UpperHalfPlane.coe '' W)
    rwa [hp]

/-- The actual lifted face coordinate region is Borel, from the SAME
normal native face and true quotient component. No Borel-region field
or arbitrary independently chosen model is assumed. -/
theorem actual_lifted_face_coordinate_region_measurable (c:C) (x:ℍ):
    MeasurableSet (UpperHalfPlane.coe '' connectedComponentIn (OrbitSurface.projection K ⁻¹'
      (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x):=by
  apply UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
  let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
  by_cases hx:OrbitSurface.projection K x∈U
  · apply component_measurableSet K U ?_ x hx
    exact (actual_native_full_orbit_closedEmbedding B hc l s z hz N
      hN hNon).measurableEmbedding.measurableSet_image.mpr
        (actual_native_face_region_measurable B hc l s z hz N hN hNon c)
  · rw [connectedComponentIn_eq_empty (show x∉OrbitSurface.projection K ⁻¹' U from hx)]
    exact MeasurableSet.empty

/-- The precise ACTUAL compact-local Euclidean frontier finiteness needed
by the positive-buffer compact-test GG consumer. Only compact sets
contained in H are admitted; no false global real-axis assertion occurs. -/
theorem actual_lifted_face_euclidean_frontier_local_finite
    (c:C) (x:ℍ) (T:Set ℂ) (hT:IsCompact T) (hpos:T⊆{w:ℂ|0<w.im}):
    (Measure.hausdorffMeasure 1:Measure ℂ)
      (frontier (UpperHalfPlane.coe '' connectedComponentIn (OrbitSurface.projection K ⁻¹'
        (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)∩T)<⊤:=by
  have hrange:T⊆range UpperHalfPlane.coe:=by
    intro w hw
    exact ⟨⟨w,hpos hw⟩,rfl⟩
  have hpre:IsCompact (UpperHalfPlane.coe ⁻¹' T):=UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr (by
    rw [image_preimage_eq_inter_range,inter_eq_self_of_subset_left hrange]
    exact hT)
  rw [coordinate_frontier_inter_positive_compact _ T hrange]
  exact actual_component_lift_frontier_compact_coordinateH1_lt_top B hc l s z hz N hN hNon c x _ hpre

end WP.V5.Stage1.HyperbolicH1
