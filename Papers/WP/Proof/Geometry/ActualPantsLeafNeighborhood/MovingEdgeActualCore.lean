import Papers.WP.Proof.Geometry.CarrierMonodromy.ConvexCore
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreRefinedRoot
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreFrontierCoverage

/-! Recover the actual refined root from the effective convex core of the
same compact neighborhood and the true augmentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LeafNeighborhood

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CarrierMonodromy
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
  (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N)
  (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
  (z : ℍ) (hz : B.surface.project z ∈ D.region)
local instance movingActualCoreDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingActualCoreFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "G" => carrierPSL B.surface hc l D.region z hz
local notation "H" => carrierSubgroup B.surface hc l D.region z hz
local notation "C" => CoreCover.coreDomain G

/-- The actual augmented root is the core of the original neighborhood's
effective image, once its based monodromy lies in the actual refined
stabilizer. The only geometric finiteness input is the registered
ordinary theorem for finitely generated noncyclic Fuchsian groups. -/
theorem actual_refined_root_eq_neighborhood_effective_core
    [PathConnectedSpace D.region] [LocallyPathConnectedSpace D.region]
    (hFG : Subgroup.FG H) (hNon : ¬IsCyclic H)
    (F : Finset (Classes.Primitive l.group)) (hzF : z ∈ cutOpen l.group F)
    (hSub : H ≤ pieceGroup l.group F z)
    (hW : ∀ b ∈ essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l),
      primitiveEquiv B.surface hc B.curves l b ∈ F) :
    cutComponent l.group F z = interior C ∧ pieceDomain l.group F z = C := by
  obtain ⟨⟨o,ho⟩,hGeo,hArea,hF⟩ := carrierPSL_finite_core_geometry B.surface hc l D.region z hz hFG hNon
  have hInv : Invariant H C :=
    FGCore.core_invariant G (carrierCoherentLift B.surface hc l D.region z hz)
  have hClosed := CoreCover.coreDomain_closed G
  have hConv := CoreCover.coreDomain_convex G
  have hB := CompactCoreBoundary.boundary_compact_of_projected_frontier H C hInv hClosed hF
  have hFront : IsCompact (frontier (imageDomain H C)) := by
    rw [← CompactCoreBoundary.projected_frontier_eq H C hInv]
    exact hF
  exact actual_refined_root_eq_core_of_frontier l.group F z hzF C hClosed hConv o ho
    (carrierPSL_core_subset_actual_refined_root B.surface hc l D.region z hz F hzF hSub)
    (actual_neighborhood_core_frontier_subset_tightened_cut B hc l N D CY z hz
      hFG hNon C hInv hClosed hConv hGeo hArea hFront hB o ho F hW)

end WP.V5.Stage1.LeafNeighborhood
