import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualCore
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConvexCoreEuler
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeNeighborhoodLocalPaths
import Papers.WP.Proof.Geometry.CarrierMonodromy.Neighborhood
import Papers.WP.Proof.Geometry.ActualRNRegion.Paths

/-! The Euler estimate for the actual augmented physical root, in terms
of the finite generators of its actual neighborhood's monodromy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LeafNeighborhood

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CarrierMonodromy
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops WP.V5.Stage1.StrongTrace

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
  (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N)
  (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
  (z : ℍ) (hz : B.surface.project z ∈ D.region)
local instance movingRootEulerDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingRootEulerFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "G" => carrierPSL B.surface hc l D.region z hz
local notation "H" => carrierSubgroup B.surface hc l D.region z hz
local notation "C" => CoreCover.coreDomain G
local notation "hH" => carrierSubgroup_le B.surface hc l D.region z hz
local instance movingRootEulerSubgroupDiscrete : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group hH
local instance movingRootEulerSubgroupFree : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group hH

/-- With the entire physical core matched to the same actual augmented
root, its fine-cut Euler characteristic is bounded by its genuine
carrier generators. The H₀ correction retains the sharp minus one. -/
theorem actual_refined_root_negativeEuler_add_one_le_carrier_generators
    [PathConnectedSpace D.region] [LocallyPathConnectedSpace D.region]
    (t : Finset H) (ht : Subgroup.closure (t : Set H) = ⊤) (hNon : ¬IsCyclic H)
    (F : Finset (Classes.Primitive l.group)) (hzF : z ∈ cutOpen l.group F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hSub : H ≤ pieceGroup l.group F z)
    (hW : ∀ b ∈ essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l),
      primitiveEquiv B.surface hc B.curves l b ∈ F) :
    (FiniteCut.OriginalBD.borderedGeometry l.group F z hzF
      (source_lift_finite_area B.surface hc l) hs hd).negativeEuler + 1 ≤ t.card := by
  have hFG : Subgroup.FG H := by
    apply (Group.fg_iff_subgroup_fg H).mp
    exact ⟨t,ht⟩
  have hEq := (actual_refined_root_eq_neighborhood_effective_core B hc l N D CY z hz hFG hNon
    F hzF hSub hW).2
  obtain ⟨⟨o,ho⟩,hGeo,hArea,hF⟩ := carrierPSL_finite_core_geometry B.surface hc l D.region z hz hFG hNon
  have hInv : Invariant H C :=
    FGCore.core_invariant G (carrierCoherentLift B.surface hc l D.region z hz)
  have hClosed := CoreCover.coreDomain_closed G
  have hConv := CoreCover.coreDomain_convex G
  have hB := CompactCoreBoundary.boundary_compact_of_projected_frontier H C hInv hClosed hF
  exact (Nat.add_le_add_right (CoreDoubleSeam.refined_negativeEuler_le_core_of_equal_domain H C
    hInv hClosed hConv hGeo o ho hB hArea l.group F z hzF (source_lift_finite_area B.surface hc l)
    hs hd hSub hEq) 1).trans
    (CoreDoubleSeam.core_negativeEuler_add_one_le_generators H C hInv hClosed hConv hGeo o ho hB hArea t ht)

/-- The original collars and the actual spine deformation suffice for
the topology of the compact neighborhood. Its matrix subgroup inherits
the genuine matrix generator bound, including the connected Euler correction. -/
theorem actual_refined_root_negativeEuler_add_one_le_matrix_generators
    [PreconnectedSpace N.support] (hC : SpineCollars D) (hzN : B.surface.project z ∈ N.support)
    (r : Finset SL(2,ℝ)) (hr : Subgroup.closure (r : Set SL(2,ℝ)) = H)
    (hNon : ¬IsCyclic H)
    (F : Finset (Classes.Primitive l.group)) (hzF : z ∈ cutOpen l.group F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hSub : H ≤ pieceGroup l.group F z)
    (hW : ∀ b ∈ essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l),
      primitiveEquiv B.surface hc B.curves l b ∈ F) :
    (FiniteCut.OriginalBD.borderedGeometry l.group F z hzF
      (source_lift_finite_area B.surface hc l) hs hd).negativeEuler + 1 ≤ r.card := by
  classical
  have hmem (a : r) : (a.val : SL(2,ℝ)) ∈ H := hr ▸ Subgroup.subset_closure a.property
  let t : Finset H := r.attach.image (fun a => ⟨a.val,hmem a⟩)
  have hImage : (H).subtype '' (t : Set H) = (r : Set SL(2,ℝ)) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
      exact q.property
    · intro hx
      exact ⟨⟨x,hmem ⟨x,hx⟩⟩,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
  have ht : Subgroup.closure (t : Set H) = ⊤ := by
    apply Subgroup.map_injective (H).subtype_injective
    rw [MonoidHom.map_closure,hImage,hr,Subgroup.map_top,Subgroup.range_subtype]
  let : PathConnectedSpace D.region := RNRegion.region_pathConnected N D ⟨_,hzN⟩
  let : LocallyPathConnectedSpace ℍ := Axial.CyclicCoordinates.planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace B.surface.Point :=
    (sourceIsometry B.surface hc l).toHomeomorph.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace D.region := collared_neighborhood_locallyPathConnected N D hC
  exact (actual_refined_root_negativeEuler_add_one_le_carrier_generators B hc l N D CY z hz
    t ht hNon F hzF hs hd hSub hW).trans (Finset.card_image_le.trans_eq (Finset.card_attach (s := r)))

/-- The original collars and the actual spine deformation suffice for
the topology of the compact neighborhood. Its matrix subgroup inherits
the graph's generator bound, so the same root has Euler at most the
number of original edges minus one. -/
theorem actual_refined_root_negativeEuler_add_one_le_spine_edges
    [PreconnectedSpace N.support] (hC : SpineCollars D) (hzN : B.surface.project z ∈ N.support)
    (hNon : ¬IsCyclic H)
    (F : Finset (Classes.Primitive l.group)) (hzF : z ∈ cutOpen l.group F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hSub : H ≤ pieceGroup l.group F z)
    (hW : ∀ b ∈ essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l),
      primitiveEquiv B.surface hc B.curves l b ∈ F) :
    (FiniteCut.OriginalBD.borderedGeometry l.group F z hzF
      (source_lift_finite_area B.surface hc l) hs hd).negativeEuler + 1 ≤ Nat.card N.Edge := by
  obtain ⟨s,hsGen,hCard⟩ := carrierSubgroup_generators_of_fixed_homeomorph B.surface hc l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hz
  exact (actual_refined_root_negativeEuler_add_one_le_matrix_generators B hc l N D CY z hz
    hC hzN s hsGen hNon F hzF hs hd hSub hW).trans hCard

end WP.V5.Stage1.LeafNeighborhood
