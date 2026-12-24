import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.CuspData

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.StrongTrace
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
local instance applicationLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance applicationLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D

/-- Actual SAME-D models retain all original physical boundary labels;
the cusp branch additionally carries an ACTUAL proper closed cusp end with
its exact whole closure range. Nothing is inferred from an open annulus. -/
theorem actual_outside_models_with_proper_cusp
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    RelativeDisk (V hD a) (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)) ∨
      (∃ j, RelativeBoundaryAnnulus (V hD a)
        (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))
        (indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j)) ∨
      (RelativeCusp (V hD a) (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)) ∧
        ∃ f : ClosedLoop (Space K C), ∃ CE : CuspEndBoundedBy f,
          f.trace = indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a) ∧
          Set.range CE.map = closure (V hD a)) := by
  rcases ExteriorConsequences.actualCycleComponent_models B hc l s z hz N hN hNon D hD a with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨h,?_⟩)
    apply relativeCusp_proper_data (U hD) (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))
      (RNRegion.genericRegion_regular_closed B hc l s z hz N hN hNon D hD)
      (ExteriorConsequences.actualCycleComponent_isOpen B hc l s z hz N hN hNon D hD a)
      (CollarInjectivity.outsideComponent_subset_compl (U hD) _) _ h
    exact (RelativeIncidence.indexedCircle_subset_frontier (E hD) _).trans
      (frontier_subset_closure.trans_eq
        (RNRegion.genericRegion_compact B hc l s z hz N hN hNon D hD).isClosed.closure_eq)

/-- One ACTUALLY PRODUCED strong neighborhood on this same support,
carried consistently through the trace-complement range/disjointness
proofs. No collar premise is added to this desired existence conclusion. -/
theorem actual_support_trace_partition_exists
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    ∃ D : NeighborhoodData N,
      ∃ hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model,
      ∃ hC : SpineCollars D,
        (⋃ a : D.rotation.BoundaryCycle N,
          tracePiece B hc l s z hz N hN hNon D hD hC a) =
            (nativeGraph B hc l s z hz N hN hNon)ᶜ ∧
        Pairwise (fun a b : D.rotation.BoundaryCycle N =>
          Disjoint (tracePiece B hc l s z hz N hN hNon D hD hC a)
            (tracePiece B hc l s z hz N hN hNon D hD hC b)) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  exact ⟨D,hD,hC,tracePiece_iUnion B hc l s z hz N hN hNon D hD hC,
    tracePiece_pairwise_disjoint B hc l s z hz N hN hNon D hD hC⟩

/-- The genuine proper closed cusp-end range, transported only through
THE SAME native-core homeomorphism, lies in its SAME assembled trace set.
The exact closure-range premise is furnished by the preceding actual cusp
producer; it is not a new end/classification field on an ambient source. -/
theorem properCusp_range_in_tracePiece
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (f : ClosedLoop (Space K C)) (CE : CuspEndBoundedBy f)
    (hRange : Set.range CE.map = closure (V hD a)) :
    (RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon) ⁻¹' Set.range CE.map ⊆
      tracePiece B hc l s z hz N hN hNon D hD hC a := by
  rw [hRange,(RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon).preimage_closure]
  exact closure_outerPiece_subset_tracePiece B hc l s z hz N hN hNon D hD hC a

end WP.V5.Stage1.StrongTrace
