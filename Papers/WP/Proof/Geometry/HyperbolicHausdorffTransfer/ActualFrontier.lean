import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.CompactCuts
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativePoints
import Papers.WP.Proof.Geometry.ActualNativePlaneConvexity.NativeCatalogue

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
include hConn


local instance actualLift_discrete:DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance actualLift_free:IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
local notation "Fa" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "D" => FiniteCut.pieceDomain l.group Fa z

/-- ALL original lifted face frontiers are contained in TWO genuine
finite-geodesic lift families: the native graph and the original physical
core boundary. Neither a polygon nor graph/cuff disjointness is assumed. -/
theorem actual_component_lift_frontier_two_finite_cuts:
    ∃Fg:Finset (Classes.Primitive K),∀(c:C)(x:ℍ),
      frontier (connectedComponentIn (OrbitSurface.projection K ⁻¹'
        (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)⊆
        FiniteCut.upstairsCut K Fg ∪ FiniteCut.upstairsCut l.group Fa:=by
  obtain ⟨Fg,hFg⟩:=exists_actual_native_cut_catalogue B hc l s z hz N
    hN hNon
  refine ⟨Fg,?_⟩
  intro c x w hw
  let U:=J '' graphFaceRegion B hc l s z hz N hN hNon c
  let H:=componentGroup K U x
  let W:=connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  have hq:OrbitSurface.projection H w∈frontier (OrbitSurface.projection H '' W):=by
    change w∈OrbitSurface.projection H ⁻¹' frontier (imageDomain H W)
    rw [preimage_frontier H W (componentGroup_invariant K U x)]
    exact hw
  obtain ⟨hwd,hbranch⟩:=actual_frontier_representative_native B hc l s z hz N
    hN hNon c x w hq
  rcases hbranch with hG | hP
  · left
    change OrbitSurface.projection K w∈FiniteCut.cutTrace K Fg
    rw [←hFg]
    exact ⟨(Q).model.surface.project w,hG,CorePI1.actualFullOrbitMap_project B hc l s z hz N
      hN hNon w hwd⟩
  · right
    rw [←PhysicalBoundary.actualCoreSpaceHomeomorph_preimage_boundary B hc l s z hz N
      hN hNon] at hP
    change J ((Q).model.surface.project w)∈frontier (imageDomain K D) at hP
    rw [CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w hwd] at hP
    have hwD:w∈frontier D:=by
      change w∈OrbitSurface.projection K ⁻¹' frontier (imageDomain K D) at hP
      rwa [preimage_frontier K D (FiniteCut.pieceDomain_invariant l.group Fa z)] at hP
    exact FiniteCut.pieceDomain_frontier_subset_cut l.group Fa z
      (CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon) hwD

/-- Genuine compact-local hyperbolic H1 finiteness for EVERY actual
lifted face frontier, including cyclic/cusp and physical-cuff branches. -/
theorem actual_component_lift_frontier_compact_hyperbolicH1_lt_top
    (c:C) (x:ℍ) (T:Set ℍ) (hT:IsCompact T):
    (Measure.hausdorffMeasure 1:Measure ℍ)
      (frontier (connectedComponentIn (OrbitSurface.projection K ⁻¹'
        (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)∩T)<⊤:=by
  obtain ⟨Fg,hF⟩:=actual_component_lift_frontier_two_finite_cuts B hc l s z hz N hN hNon
  have hs:(frontier (connectedComponentIn (OrbitSurface.projection K ⁻¹'
      (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)∩T)⊆
      (FiniteCut.upstairsCut K Fg∩T) ∪ (FiniteCut.upstairsCut l.group Fa∩T):=by
    rintro w ⟨hw,hwT⟩
    exact ((hF c x hw).imp (fun h=>⟨h,hwT⟩) (fun h=>⟨h,hwT⟩))
  apply lt_of_le_of_lt (measure_mono hs)
  apply lt_of_le_of_lt (measure_union_le _ _)
  exact ENNReal.add_lt_top.mpr ⟨actual_finite_cut_compact_hyperbolicH1_lt_top K Fg T hT,
    actual_finite_cut_compact_hyperbolicH1_lt_top l.group Fa T hT⟩

/-- The SAME lifted frontier is locally Euclidean H1 finite on every
compact subset of H; no finiteness near the real axis is asserted. -/
theorem actual_component_lift_frontier_compact_coordinateH1_lt_top
    (c:C) (x:ℍ) (T:Set ℍ) (hT:IsCompact T):
    (Measure.hausdorffMeasure 1:Measure ℂ) (UpperHalfPlane.coe ''
      (frontier (connectedComponentIn (OrbitSurface.projection K ⁻¹'
        (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)∩T))<⊤:=
  coordinateH1_compact_lt_top _ T hT
    (actual_component_lift_frontier_compact_hyperbolicH1_lt_top B hc l s z hz N hN hNon c x T hT)

end WP.V5.Stage1.HyperbolicH1
