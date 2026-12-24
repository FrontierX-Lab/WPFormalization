import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Frame
import Papers.WP.Proof.Geometry.ActualCuspCalibration.NativeExhaustion

noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Pointwise ENNReal
namespace WP.V5.Stage1.CuspCoordinate
open Set _root_.Topology MeasureTheory Filter
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.CuspCalibration WP.V5.Stage1.CuspPartitionArea
open WP.V5.Stage1.HyperbolicH1
open WP.V5.Stage1.StrongTrace WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric
open WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier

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

/-- OWN actual cusp-face area bound. The primitive parabolic, normalized
frame, weighted-area exhaustion, whole-frontier H1 unfolding, actual
coordinate GG and metric/area transfers are all supplied internally.
There is no desired area, model-Cheeger, cap-flux or normalization premise. -/
theorem actual_cusp_face_area_le_model_frontier
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let W := connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    let A := OrbitSurface.projection H '' W
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier A) := by
  let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
  let H := componentGroup K U x
  let W := connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
  let A := OrbitSurface.projection H '' W
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
  obtain ⟨P,_hpart,harea,hfin,hlim,hboundary⟩ :=
    actual_native_cusp_exhaustion_and_boundary_unfold B hc l s z hz N hN hNon c hC x hx
  have hU : MeasurableSet U :=
    (actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).measurableEmbedding.measurableSet_image.mpr
      (actual_native_face_region_measurable B hc l s z hz N hN hNon c)
  have hW : MeasurableSet W := component_measurableSet K U hU x hx
  have hloc : ∀ T : Set ℍ, IsCompact T →
      (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier W ∩ T) < ⊤ :=
    actual_component_lift_frontier_compact_hyperbolicH1_lt_top B hc l s z hz N hN hNon c x
  have hb (n : ℕ) : ENNReal.ofReal |∫ w in W,
      periodicCuspTest (n+1 : ℝ) ((P⁻¹ • w : ℍ) : ℂ) -
        (P⁻¹ • w : ℍ).im * fderiv ℝ (periodicCuspTest (n+1 : ℝ))
          ((P⁻¹ • w : ℍ) : ℂ) Complex.I| ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface H)) (frontier A) := by
    rw [← hboundary]
    exact framed_periodic_divergence_le_boundary P W hW hloc (n+1 : ℝ) (by positivity)
  have hfiniteArea : (Q).model.surface.area
      (graphFaceRegion B hc l s z hz N hN hNon c) ≠ ⊤ := by rwa [harea] at hfin
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim.abs
  have habs : |((Q).model.surface.area
      (graphFaceRegion B hc l s z hz N hN hNon c)).toReal| =
      ((Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c)).toReal :=
    abs_of_nonneg ENNReal.toReal_nonneg
  rw [habs,ENNReal.ofReal_toReal hfiniteArea] at ht
  exact le_of_tendsto ht (Eventually.of_forall hb)

end WP.V5.Stage1.CuspCoordinate
