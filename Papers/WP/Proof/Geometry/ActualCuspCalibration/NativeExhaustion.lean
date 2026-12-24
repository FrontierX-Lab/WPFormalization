import Papers.WP.Proof.Geometry.ActualCuspCalibration.WeightedExhaustion
import Papers.WP.Proof.Geometry.ActualCuspCalibration.BoundaryUnfolding
import Papers.WP.Proof.Geometry.ActualCuspPartitionArea.NativeArea

noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Pointwise ENNReal
namespace WP.V5.Stage1.CuspCalibration
open Set _root_.Topology MeasureTheory Filter
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CuspPartitionArea
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces WP.V5.Stage1.CyclicMetric

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The SAME actual cusp face produces ONE frame shared by the bulk
exhaustion, intrinsic error, and WHOLE-frontier H1 unfolding. No desired
area/boundary estimate, model identification, or finiteness of the
infinite unweighted periodic lift is a premise. -/
theorem actual_native_cusp_exhaustion_and_boundary_unfold
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let W := connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    let A := OrbitSurface.projection H '' W
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    ∃ P : SL(2,ℝ),
      (∀ w : ℍ, ∑' gamma : H, cuspWeight P (gamma • w) = 1) ∧
      (∫⁻ w in W, cuspWeight P w) =
        (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
      (∫⁻ w in W, cuspWeight P w) ≠ ⊤ ∧
      Tendsto (fun n : ℕ => ∫ w in W,
        periodicCuspTest (n+1 : ℝ) ((P⁻¹ • w : ℍ) : ℂ) -
          (P⁻¹ • w : ℍ).im *
            fderiv ℝ (periodicCuspTest (n+1 : ℝ)) ((P⁻¹ • w : ℍ) : ℂ) Complex.I)
        atTop (𝓝 (((Q).model.surface.area
          (graphFaceRegion B hc l s z hz N hN hNon c)).toReal)) ∧
      (∫⁻ w in frontier W, cuspWeight P w ∂(Measure.hausdorffMeasure 1 : Measure ℍ)) =
        (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier A) := by
  let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
  let H := componentGroup K U x
  let W := connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  let A := OrbitSurface.projection H '' W
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  obtain ⟨P,hP,hpart,_hA,harea,hfin⟩ :=
    actual_native_cusp_partition_area B hc l s z hz N hN hNon c hC x hx
  have hinv := componentGroup_invariant K U x
  have hpre : OrbitSurface.projection H ⁻¹' A = W := preimage_imageDomain H W hinv
  have harea' : (∫⁻ w in W, cuspWeight P w) =
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) := by
    rwa [hpre] at harea
  have hfin' : (∫⁻ w in W, cuspWeight P w) ≠ ⊤ := by rwa [hpre] at hfin
  have hlim := cusp_periodic_divergence_tendsto_weighted_area P W hfin'
  rw [harea'] at hlim
  refine ⟨P,hpart,harea',hfin',hlim,?_⟩
  have hb := orbit_partition_region_hausdorff H (cuspWeight P) hP hpart
    (frontier A) isClosed_frontier.measurableSet
  have hfr : OrbitSurface.projection H ⁻¹' frontier A = frontier W :=
    preimage_frontier H W hinv
  rwa [hfr] at hb

end WP.V5.Stage1.CuspCalibration
