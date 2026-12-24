import Papers.WP.Proof.Geometry.ActualTraceComponents.Closed

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.TraceComponents
open StrongTrace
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
local instance connectedLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance connectedLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local instance circlePreconnected : PreconnectedSpace LoopCircle := by
  exact loopCircleHomeomorphAddCircle.symm.surjective.denseRange.preconnectedSpace
    loopCircleHomeomorphAddCircle.symm.continuous

local instance rayPreconnected : PreconnectedSpace (Ici (0 : ℝ)) :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici

/-- The original outer piece is genuinely preconnected: it is the SAME
outside connected component through the actual core homeomorphism. -/
theorem outerPiece_preconnected
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (a : D.rotation.BoundaryCycle N) :
    IsPreconnected (outerPiece B hc l s z hz N hN hNon D hD a) :=
  (H).isPreconnected_preimage.mpr isPreconnected_connectedComponentIn

/-- The actual inward half-collar is connected, with no connected-fibre
field or manifold input. -/
theorem innerCollar_range_preconnected
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    IsPreconnected (Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a)) :=
  isPreconnected_range (innerCollar B hc l s z hz N hN hNon D hD hC a).continuous

/-- The closed outer model and inward collar meet on the SAME original
zero circle, so their whole assembled trace set is genuinely connected. -/
theorem tracePiece_preconnected
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    IsPreconnected (tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  let t : LoopCircle := Quot.mk loopCircleEndpoint (0 : unitInterval)
  let p := innerCollar B hc l s z hz N hN hNon D hD hC a (t,⟨0,by simp⟩)
  have hp : p ∈ closure (outerPiece B hc l s z hz N hN hNon D hD a) :=
    ((innerCollar_zero_range_eq_attachment B hc l s z hz N hN hNon D hD hC a).subset ⟨t,rfl⟩).1
  rw [tracePiece_eq_closed_outer_union]
  exact (outerPiece_preconnected B hc l s z hz N hN hNon D hD a).closure.union
    p hp ⟨(t,⟨0,by simp⟩),rfl⟩ (innerCollar_range_preconnected B hc l s z hz N hN hNon D hD hC a)

theorem tracePiece_nonempty
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    (tracePiece B hc l s z hz N hN hNon D hD hC a).Nonempty :=
  ⟨_,Or.inr ⟨(Quot.mk loopCircleEndpoint (0 : unitInterval),⟨0,by simp⟩),rfl⟩⟩

/-- The exact set stays entirely off the same original graph. -/
theorem tracePiece_subset_complement
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    tracePiece B hc l s z hz N hN hNon D hD hC a ⊆ Jᶜ := by
  intro p hp
  exact (tracePiece_iUnion B hc l s z hz N hN hNon D hD hC).subset (mem_iUnion.mpr ⟨a,hp⟩)

/-- Actual connectedness in the literal graph-complement topology. -/
theorem tracePiece_preconnected_in_complement
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    IsPreconnected ((Subtype.val : {p : (Q).model.surface.Point | p ∉ J} → (Q).model.surface.Point) ⁻¹'
      tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : (Subtype.val : {p : (Q).model.surface.Point | p ∉ J} → (Q).model.surface.Point) ''
      (Subtype.val ⁻¹' tracePiece B hc l s z hz N hN hNon D hD hC a) =
      tracePiece B hc l s z hz N hN hNon D hD hC a := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p,tracePiece_subset_complement B hc l s z hz N hN hNon D hD hC a hp⟩,hp,rfl⟩
  rw [he]
  exact tracePiece_preconnected B hc l s z hz N hN hNon D hD hC a

end WP.V5.Stage1.TraceComponents
