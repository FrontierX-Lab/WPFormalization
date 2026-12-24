import Papers.WP.Proof.Geometry.ActualInvariantChamberCoverArea
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualRootEuler

/-! For a two-generator contact neighborhood, a selected component of
area at least one pair of pants cannot have a proper covering chamber
with the same upstairs domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.LeafNeighborhood

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CarrierMonodromy
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops WP.V5.Stage1.StrongTrace

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
  (N : EmbeddedNetwork.{u, 0} B.surface.Point) (D : NeighborhoodData N)
  (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
  (z : ℍ) (hz : B.surface.project z ∈ D.region)
local instance refinedRootLiftDiscrete : DiscreteTopology l.group :=
  source_lift_discrete B.surface l
local instance refinedRootLiftFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "G" => carrierPSL B.surface hc l D.region z hz
local notation "H" => carrierSubgroup B.surface hc l D.region z hz
local notation "C" => CoreCover.coreDomain G
local notation "hH" => carrierSubgroup_le B.surface hc l D.region z hz
local instance : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group hH
local instance : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group hH

set_option maxHeartbeats 1600000 in
-- The actual area and the core topology travel through different chosen lifts.
/-- If all tightened contact frontiers are old seams and the actual refined
component has area at least two pi, a two-generator carrier is the entire
actual refined component group. -/
theorem actual_refined_root_eq_two_generator_neighborhood_subgroup
    [PathConnectedSpace D.region] [LocallyPathConnectedSpace D.region]
    (t : Finset H) (ht : Subgroup.closure (t : Set H) = ⊤) (hTwo : t.card ≤ 2)
    (hNon : ¬IsCyclic H)
    (F : Finset (Classes.Primitive l.group)) (hzF : z ∈ cutOpen l.group F)
    (hSub : H ≤ pieceGroup l.group F z)
    (hArea : ENNReal.ofReal (2 * Real.pi) ≤
      OrbitSurface.area (pieceGroup l.group F z)
        (imageDomain (pieceGroup l.group F z) (pieceDomain l.group F z)))
    (hW : ∀ b ∈ essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l),
      primitiveEquiv B.surface hc B.curves l b ∈ F) :
    H = pieceGroup l.group F z := by
  have hFG : Subgroup.FG H := by
    apply (Group.fg_iff_subgroup_fg H).mp
    exact ⟨t,ht⟩
  have hEq := (actual_refined_root_eq_neighborhood_effective_core B hc l N D CY z hz hFG hNon
    F hzF hSub hW).2
  obtain ⟨⟨o,ho⟩,hGeo,hAreaH,hF⟩ :=
    carrierPSL_finite_core_geometry B.surface hc l D.region z hz hFG hNon
  have hInv : Invariant H C :=
    FGCore.core_invariant G (carrierCoherentLift B.surface hc l D.region z hz)
  have hClosed := CoreCover.coreDomain_closed G
  have hConv := CoreCover.coreDomain_convex G
  have hB := CompactCoreBoundary.boundary_compact_of_projected_frontier H C hInv hClosed hF
  let K := CoreDoubleSeam.borderedGeometry H C hInv hClosed hConv hGeo o ho hB hAreaH
  have hCore : K.surface.area univ = OrbitSurface.area H (imageDomain H C) := by
    rw [CoreDoubleSeam.borderedGeometry_surface H C hInv hClosed hConv hGeo o ho hB hAreaH]
    exact canonicalArea_univ H C hInv hClosed
  have hRank := CoreDoubleSeam.core_negativeEuler_add_one_le_generators H C hInv hClosed hConv
    hGeo o ho hB hAreaH t ht
  have hRank' : K.negativeEuler ≤ 1 := by
    change K.negativeEuler + 1 ≤ t.card at hRank
    omega
  have hRankReal : (K.negativeEuler : ℝ) ≤ 1 := by exact_mod_cast hRank'
  let J := pieceGroup l.group F z
  let P := pieceDomain l.group F z
  have hAreaJ : OrbitSurface.area J (imageDomain J P) ≠ ⊤ :=
    pieceDomain_finite_area l.group (source_lift_finite_area B.surface hc l) F z hzF
  have hPosJ : OrbitSurface.area J (imageDomain J P) ≠ 0 := by
    have hp : 0 < ENNReal.ofReal (2 * Real.pi) := ENNReal.ofReal_pos.mpr (by positivity)
    exact (hp.trans_le hArea).ne'
  have hBound : OrbitSurface.area H (imageDomain H P) ≤ OrbitSurface.area J (imageDomain J P) := by
    rw [show P = C from hEq,← hCore,K.gauss_bonnet]
    apply le_trans _ (hEq ▸ hArea)
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hRankReal,Real.pi_pos])
  exact actual_invariant_chamber_eq_of_subgroup_area_le J H hSub P
    (pieceDomain_invariant l.group F z) (pieceDomain_closed l.group F z) hPosJ hAreaJ hBound

end WP.V5.Stage1.LeafNeighborhood
