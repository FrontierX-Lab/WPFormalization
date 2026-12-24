import Papers.WP.Proof.Geometry.ActualTraceComponents.Topology
import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Application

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
local instance closedLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance closedLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

/-- The same inward collar as a map into the ACTUAL graph complement. -/
def innerInComplement
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    C(LoopCircle × Ici (0 : ℝ),{p : (Q).model.surface.Point | p ∉ J}) where
  toFun p := ⟨innerCollar B hc l s z hz N hN hNon D hD hC a p,
    (innerCollar_range_subset B hc l s z hz N hN hNon D hD hC a ⟨p,rfl⟩).2⟩
  continuous_toFun := (innerCollar B hc l s z hz N hN hNon D hD hC a).continuous.subtype_mk _

/-- The WHOLE inward ray is closed embedded after deleting the SAME graph.
The proof uses only closedness of the actual RN and its proved homeomorphism. -/
theorem innerInComplement_isClosedEmbedding
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    _root_.Topology.IsClosedEmbedding (innerInComplement B hc l s z hz N hN hNon D hD hC a) := by
  let e := nativeCycleSpineHomeomorph B hc l s z hz N hN hNon D hD hC
  exact (residual_inclusion_isClosedEmbedding (R hD) J
    (RNRegion.nativeRegion_compact B hc l s z hz N hN hNon D hD).isClosed).comp
      (e.isClosedEmbedding.comp (collar_slice_isClosedEmbedding a))

/-- Exact range in the actual complement, with no loss of any parameter. -/
theorem innerInComplement_range
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    Set.range (innerInComplement B hc l s z hz N hN hNon D hD hC a) =
      (Subtype.val : {p : (Q).model.surface.Point | p ∉ J} → (Q).model.surface.Point) ⁻¹'
        Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q,rfl⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,Subtype.ext hq⟩

/-- The same set equals the union of the CLOSED outer model and inward
collar, because the full original attaching circle is already included. -/
theorem tracePiece_eq_closed_outer_union
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    tracePiece B hc l s z hz N hN hNon D hD hC a =
      closure (outerPiece B hc l s z hz N hN hNon D hD a) ∪
        Set.range (innerCollar B hc l s z hz N hN hNon D hD hC a) := by
  apply Set.Subset.antisymm
  · exact union_subset_union subset_closure Subset.rfl
  · exact union_subset (closure_outerPiece_subset_tracePiece B hc l s z hz N hN hNon D hD hC a)
      subset_union_right

/-- ACTUAL relative closedness of each assembled set in the WHOLE graph
complement. No desired closed-fibre hypothesis is assumed. -/
theorem tracePiece_closed_in_complement
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    IsClosed ((Subtype.val : {p : (Q).model.surface.Point | p ∉ J} → (Q).model.surface.Point) ⁻¹'
      tracePiece B hc l s z hz N hN hNon D hD hC a) := by
  rw [tracePiece_eq_closed_outer_union,preimage_union,← innerInComplement_range]
  exact (isClosed_closure.preimage continuous_subtype_val).union
    (innerInComplement_isClosedEmbedding B hc l s z hz N hN hNon D hD hC a).isClosed_range

end WP.V5.Stage1.TraceComponents
