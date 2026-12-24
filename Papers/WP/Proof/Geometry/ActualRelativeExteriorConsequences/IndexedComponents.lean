import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.Finiteness

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.ExteriorConsequences
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.SupportRelativeCandidate WP.External.ShortComplementaryRegionGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local instance partitionLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance partitionLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D

/-- The actual original complement component indexed by a literal
BoundaryCycle of the SAME rotation/network. -/
def actualCycleComponent
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) : Set (Space K C) :=
  RelativeIncidence.outsideComponent (U hD)
    ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm a)

/-- Each literal cycle has exactly its WHOLE original attaching circle. -/
theorem actualCycleComponent_attachment
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    closure (actualCycleComponent B hc l s z hz N hN hNon D hD a) \
      actualCycleComponent B hc l s z hz N hN hNon D hD a =
      indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a) := by
  have h := CollarInjectivity.actualOutsideEquiv_attachment B hc l s z hz N hN hNon D hD
    ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm a)
  simpa only [actualCycleComponent, actualOutsideCycleEquiv, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply, Equiv.symm_symm] using h

/-- The EXACT adopted disk/physical-annulus/cusp classification for EVERY
original cycle, with original physical-boundary labels and full attaching
circles. The normal actual pi1 SURJECTION is supplied in the reused own
producer, not assumed on a replacement network or on an arbitrary curve. -/
theorem actualCycleComponent_models
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    RelativeDisk (actualCycleComponent B hc l s z hz N hN hNon D hD a)
        (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)) ∨
      (∃ j, RelativeBoundaryAnnulus (actualCycleComponent B hc l s z hz N hN hNon D hD a)
        (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))
        (indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j)) ∨
      RelativeCusp (actualCycleComponent B hc l s z hz N hN hNon D hD a)
        (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)) := by
  have h := CollarInjectivity.actual_component_relative_models B hc l s z hz N hN hNon D hD
    ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm a)
  have hi : RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD
      ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm a) =
      Fintype.equivFin (D.rotation.BoundaryCycle N) a := by
    rw [← actualOutsideCycleEquiv_index]
    exact congrArg (Fintype.equivFin (D.rotation.BoundaryCycle N))
      ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).apply_symm_apply a)
  rw [hi] at h
  exact h

/-- Every indexed component is an actual nonempty complement component. -/
theorem actualCycleComponent_nonempty
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    (actualCycleComponent B hc l s z hz N hN hNon D hD a).Nonempty := by
  exact ⟨_, mem_connectedComponentIn
    (RelativeIncidence.outsideRepresentative (U hD)
      ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm a)).property⟩

/-- Literal cycle labels distinguish actual complement components. -/
theorem actualCycleComponent_pairwise_disjoint
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Pairwise (fun a b : D.rotation.BoundaryCycle N =>
      Disjoint (actualCycleComponent B hc l s z hz N hN hNon D hD a)
        (actualCycleComponent B hc l s z hz N hN hNon D hD b)) := by
  intro a b hab
  exact CollarInjectivity.outsideComponent_disjoint (U hD) _ _
    (fun he => hab ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm.injective he))

/-- All and only the SAME actual outside points occur; no hidden extra
component, isolated index, or changed region is permitted. -/
theorem actualCycleComponent_iUnion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (⋃ a : D.rotation.BoundaryCycle N,
      actualCycleComponent B hc l s z hz N hN hNon D hD a) = (U hD)ᶜ := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    exact CollarInjectivity.outsideComponent_subset_compl (U hD) _ ha
  · intro hp
    let c : ConnectedComponents {p : Space K C // p ∉ (U hD)} :=
      ConnectedComponents.mk ⟨p, hp⟩
    apply mem_iUnion.mpr
    refine ⟨actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD c, ?_⟩
    change p ∈ RelativeIncidence.outsideComponent (U hD)
      ((actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm
        (actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD c))
    rw [Equiv.symm_apply_apply]
    exact (RelativeIncidence.outsideComponent_mk (U hD) p hp).symm ▸ mem_connectedComponentIn hp

/-- The original actual classification as a complete finite labelled
partition, not just separately existing models or cardinalities. -/
theorem actualCycleComponent_partition
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (∀ a : D.rotation.BoundaryCycle N,
      (actualCycleComponent B hc l s z hz N hN hNon D hD a).Nonempty) ∧
    Pairwise (fun a b : D.rotation.BoundaryCycle N =>
      Disjoint (actualCycleComponent B hc l s z hz N hN hNon D hD a)
        (actualCycleComponent B hc l s z hz N hN hNon D hD b)) ∧
    (⋃ a : D.rotation.BoundaryCycle N,
      actualCycleComponent B hc l s z hz N hN hNon D hD a) = (U hD)ᶜ :=
  ⟨actualCycleComponent_nonempty B hc l s z hz N hN hNon D hD,
    actualCycleComponent_pairwise_disjoint B hc l s z hz N hN hNon D hD,
    actualCycleComponent_iUnion B hc l s z hz N hN hNon D hD⟩

/-- Actual components are open in the SAME closed-core space, including
its physical boundary. No boundaryless-manifold instance is asserted. -/
theorem actualCycleComponent_isOpen
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    IsOpen (actualCycleComponent B hc l s z hz N hN hNon D hD a) := by
  let : LocallyConnectedSpace (Space K C) := RelativeIncidence.convexQuotient_locallyConnected K C
    (FiniteCut.pieceDomain_invariant l.group F z) (FiniteCut.pieceDomain_geodesicallyConvex l.group F z)
  exact (RNRegion.genericRegion_compact B hc l s z hz N hN hNon D hD).isClosed.isOpen_compl.connectedComponentIn

/-- The full topological frontier is exactly the ORIGINAL attaching circle,
not merely a nonempty subarc or a closure-incidence relation. -/
theorem actualCycleComponent_frontier
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    frontier (actualCycleComponent B hc l s z hz N hN hNon D hD a) =
      indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a) := by
  rw [(actualCycleComponent_isOpen B hc l s z hz N hN hNon D hD a).frontier_eq]
  exact actualCycleComponent_attachment B hc l s z hz N hN hNon D hD a

end WP.V5.Stage1.ExteriorConsequences
