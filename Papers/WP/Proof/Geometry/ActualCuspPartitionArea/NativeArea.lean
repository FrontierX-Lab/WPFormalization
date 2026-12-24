import Papers.WP.Proof.Geometry.ActualCuspPartitionArea.CuspArea
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.WidthDictionary

noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Pointwise ENNReal
namespace WP.V5.Stage1.CuspPartitionArea
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric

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

/-- The same actual native cusp face has its area represented by the
concrete normalized cusp partition upstairs. The actual primitive/width
and partition are produced internally; no desired area/partition field enters. -/
theorem actual_native_cusp_partition_area
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    ∃ P : SL(2,ℝ), Measurable (cuspWeight P) ∧
      (∀ w : ℍ, ∑' gamma : H, cuspWeight P (gamma • w) = 1) ∧
      MeasurableSet A ∧
      (∫⁻ w in OrbitSurface.projection H ⁻¹' A, cuspWeight P w) =
        (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      (∫⁻ w in OrbitSurface.projection H ⁻¹' A, cuspWeight P w) ≠ ⊤ := by
  let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
  let H := componentGroup K U x
  let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  obtain ⟨delta,_,_,_,hgroup,P,q,_,_,_,_,hunit,hA,harea,hfin,_,_⟩ :=
    NativeCusp.actual_cusp_face_width_metric_area B hc l s z hz N hN hNon c hC x hx
  obtain ⟨P1,eps,heps,hform,_⟩ := hunit
  have hgroup' : H = Subgroup.zpowers (delta : SL(2,ℝ)) := hgroup
  have hpart : ∀ w : ℍ, ∑' gamma : H, cuspWeight P1 (gamma • w) = 1 := by
    intro w
    rw [hgroup']
    exact actual_unit_width_cusp_partition P1 delta eps heps hform w
  have hreg := actual_orbit_partition_region_area H (cuspWeight P1)
    (cuspWeight_measurable P1) hpart A hA
  refine ⟨P1,cuspWeight_measurable P1,hpart,hA,hreg.trans harea,?_⟩
  rw [hreg]
  exact hfin

end WP.V5.Stage1.CuspPartitionArea
