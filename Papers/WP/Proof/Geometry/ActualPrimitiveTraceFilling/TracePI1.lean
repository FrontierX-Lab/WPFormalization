import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.NativeTrace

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
local instance tracePi1LiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance tracePi1LiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "J" => nativeGraph B hc l s z hz N hN hNon
/-- The SAME actual finite graph embeds in its own core. Injectivity is
proved by the original ambient triangle; boundary slots need not embed in
the ambient surface. -/
theorem actualCarrierPoint_isClosedEmbedding :
    _root_.Topology.IsClosedEmbedding (CorePI1.actualCarrierPoint B hc l s z hz N hN hNon) := by
  let : CompactSpace N.support := isCompact_iff_compactSpace.mp N.support_compact
  apply (CorePI1.actualCarrierPoint B hc l s z hz N hN hNon).continuous.isClosedEmbedding
  intro p q he
  apply Subtype.ext
  exact (CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon p).symm.trans
    ((congrArg (Q).point he).trans (CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon q))

/-- A genuine homeomorphism from THIS actual graph to the WHOLE literal
native primitive trace. All intersection-switching graph loops survive;
the cyclic parametrizing circle is never substituted for this trace. -/
def actualTraceHomeomorph (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) (β : (Q).model.curves.Primitive)
    (hβ : (Q).primitiveProjection β=γ)
    (hβI : (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model) :
    N.support ≃ₜ (Q).model.curves.trace β :=
  (actualCarrierPoint_isClosedEmbedding B hc l s z hz N hN hNon).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (nativeGraph_eq_primitive_trace B hc l s z hz N hN hNon γ hTrace β hβ hβI))

/-- Literal pointwise actual map, including every trace intersection. -/
theorem actualTraceHomeomorph_val (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) (β : (Q).model.curves.Primitive)
    (hβ : (Q).primitiveProjection β=γ)
    (hβI : (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model) (p : N.support) :
    (actualTraceHomeomorph B hc l s z hz N hN hNon γ hTrace β hβ hβI p).val =
      CorePI1.actualCarrierPoint B hc l s z hz N hN hNon p := rfl

/-- TRUE inclusion-pi1 SURJECTIVITY of the WHOLE trace of THIS primitive
into its OWN actual support at EVERY basepoint. This comes from the proved
same-graph monodromy image, not a different all-generator network or the
cyclic subgroup of the parametrized closed geodesic. -/
theorem primitive_trace_inclusion_pi1_surjective (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) (β : (Q).model.curves.Primitive)
    (hβ : (Q).primitiveProjection β=γ)
    (hβI : (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model)
    (p : (Q).model.curves.trace β) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C((Q).model.curves.trace β,(Q).model.surface.Point)) p) := by
  let E := actualTraceHomeomorph B hc l s z hz N hN hNon γ hTrace β hβ hβI
  let i : C((Q).model.curves.trace β,(Q).model.surface.Point) := ⟨Subtype.val,continuous_subtype_val⟩
  let e : C(N.support,(Q).model.curves.trace β) := ⟨E,E.continuous⟩
  have hs := CorePI1.actualCarrierPoint_pi1_surjective B hc l s z hz N hN hNon (E.symm p)
  change Function.Surjective (FundamentalGroup.map (i.comp e) (E.symm p)) at hs
  rw [CorePI1.pi1_map_comp] at hs
  have hh : Function.Surjective (FundamentalGroup.map i (E (E.symm p))) := by
    intro a
    obtain ⟨b,hb⟩ := hs a
    exact ⟨FundamentalGroup.map e (E.symm p) b,hb⟩
  rw [E.apply_symm_apply] at hh
  exact hh

end WP.V5.Stage1.PrimitiveFilling
