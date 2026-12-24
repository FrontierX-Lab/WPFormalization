import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Existence
import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.NativeCardinality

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
local instance strongLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance strongLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
/-- One genuine strong RN of THIS actual graph, contained in THIS actual
support. The same existential D carries both containment and its collar;
the weak arbitrary D in older theorems is not changed or strengthened. -/
theorem actual_support_collared_neighborhood
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    ∃ D : NeighborhoodData N,
      D.region ⊆ (Q).point '' intrinsicInterior (Q).model ∧ SpineCollars D := by
  apply actual_source_collared_small_neighborhood B hc l N ha _ (Q).image_open
  rw [hN]
  intro p hp
  obtain ⟨δ, hδ, hpδ⟩ := mem_iUnion₂.mp hp
  exact CoreAmbientCut.actualCorePiece_contains B hc l s z hz N hN hNon δ hδ hpδ

/-- The SAME strong actual D enters the proved original exterior bijection.
This is a genuine existence application, not a collar prerequisite added to
the desired statement, and no arbitrary old D is silently upgraded. -/
theorem actual_support_collared_neighborhood_and_incidence
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    ∃ D : NeighborhoodData N,
      ∃ hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model,
        SpineCollars D ∧
        Nonempty (ConnectedComponents {p : Space K C //
            p ∉ RNRegion.genericRegion B hc l s z hz N hN hNon D hD} ≃
          D.rotation.BoundaryCycle N) := by
  obtain ⟨D,hD,hC⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  exact ⟨D,hD,hC,⟨ExteriorConsequences.actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD⟩⟩

end WP.V5.Stage1.StrongTrace
