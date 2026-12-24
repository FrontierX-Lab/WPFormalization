import Papers.WP.Proof.Geometry.ActualTraceFillingModels.WholeAlternatives
import Papers.WP.Proof.Geometry.ActualSupportFilling.Interior

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.PrimitiveFilling
open StrongTrace TraceComponents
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
local instance nativeTraceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance nativeTraceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "J" => nativeGraph B hc l s z hz N hN hNon
/-- The TRUE actual carrier range is the whole point-preimage of the
original graph INSIDE this SAME core interior. No global boundary embedding
or trace-surjectivity premise is assumed. -/
theorem nativeGraph_point_dictionary :
    J = {p : (Q).model.surface.Point | (Q).point p ∈ N.support ∧ p ∈ intrinsicInterior (Q).model} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon q).symm ▸ q.property,
      CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon q⟩
  · rintro ⟨hpN,hpI⟩
    let q : N.support := ⟨(Q).point p,hpN⟩
    exact ⟨q,(Q).interior_injective
      (CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon q) hpI
      (CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon q)⟩

/-- Every point of THIS actual original primitive trace lies in the SAME
actual open support, by the actual graph map, not by a new containment field. -/
theorem original_trace_contained (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) :
    B.curves.trace γ ⊆ (Q).point '' intrinsicInterior (Q).model := by
  intro p hp
  let q : N.support := ⟨p,hTrace.symm ▸ hp⟩
  exact ⟨CorePI1.actualCarrierPoint B hc l s z hz N hN hNon q,
    CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon q,
    CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon q⟩

/-- Literal native primitive and ENTIRE interior trace, supplied by the
already constructed SAME actual intrinsic piece and region dictionary. -/
theorem exists_native_primitive (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) :
    ∃ β : (Q).model.curves.Primitive,(Q).primitiveProjection β=γ ∧
      (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model :=
  SupportFilling.exists_native_primitive_interior (Q)
    (CoreAmbientCut.actualCorePiece_region B hc l s z hz N hN hNon) γ
    (original_trace_contained B hc l s z hz N hN hNon γ hTrace)

/-- Exact WHOLE native primitive trace equals the actual finite graph range.
The primitive is the same projected source class; phase/reversal data remain
those of the original intrinsic piece, not an arbitrary loop or graph. -/
theorem nativeGraph_eq_primitive_trace (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) (β : (Q).model.curves.Primitive)
    (hβ : (Q).primitiveProjection β=γ)
    (hβI : (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model) :
    J = (Q).model.curves.trace β := by
  rw [nativeGraph_point_dictionary]
  ext p
  constructor
  · rintro ⟨hpN,hpI⟩
    have hpγ : (Q).point p ∈ B.curves.trace γ := hTrace ▸ hpN
    rw [←hβ,WP.Critical.PantsCluster.intrinsicPiece_trace_projection] at hpγ
    obtain ⟨q,hq,hqp⟩ := hpγ
    exact (Q).interior_injective (hβI hq) hpI hqp ▸ hq
  · intro hp
    have hpg : (Q).point p ∈ B.curves.trace γ := by
      rw [←hβ,WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
      exact ⟨p,hp,rfl⟩
    exact ⟨hTrace.symm ▸ hpg,hβI hp⟩

/-- A source nonsimple primitive cannot become any ORIGINAL physical
boundary slot of its actual own support. No waist label is invented. -/
theorem native_primitive_ne_physical (γ : B.curves.Primitive) (hns : ¬SimpleTrace B γ)
    (β : (Q).model.curves.Primitive) (hβ : (Q).primitiveProjection β=γ)
    (j : Fin (Q).model.boundaries) : β ≠ (Q).boundary.curve j := by
  intro he
  have hs := (Q).boundary_simple j
  rw [←he,hβ] at hs
  exact hns hs

end WP.V5.Stage1.PrimitiveFilling
