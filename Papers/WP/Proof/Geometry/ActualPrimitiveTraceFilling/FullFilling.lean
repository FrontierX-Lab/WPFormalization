import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.TracePI1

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
local instance fillingLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance fillingLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "J" => nativeGraph B hc l s z hz N hN hNon
/-- Literal FullFilling of the WHOLE native primitive trace on its OWN
actual support. All graph complement models are substituted using the
proved SAME trace equality, never inserted as a desired filling field. -/
theorem native_primitive_fullFilling (γ : B.curves.Primitive)
    (hTrace : N.support = B.curves.trace γ) (β : (Q).model.curves.Primitive)
    (hβ : (Q).primitiveProjection β=γ)
    (hβI : (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model)
    (ha : ∀ a : N.Edge,∃ axis : ℝ → ℍ,Isometry axis ∧
      ∀ t,N.curve a t=B.surface.project (axis t)) :
    WP.External.ShortFullFillingGeometry.FullFilling (Q).model (Q).boundary β := by
  have heq := nativeGraph_eq_primitive_trace B hc l s z hz N hN hNon γ hTrace β hβ hβI
  intro p hp
  have hpJ : p ∉ J := by rwa [heq]
  have h := TraceModels.actual_graph_complement_full_alternatives B hc l s z hz N hN hNon ha p hpJ
  rw [heq] at h
  exact h

/-- SAME actual native primitive, original projected class, full interior
trace, exclusion of EVERY original physical boundary slot, actual trace-pi1
SURJECTION into its OWN Q at every basepoint, and literal FullFilling. -/
theorem exists_native_nonsimple_full_filling (γ : B.curves.Primitive) (hns : ¬SimpleTrace B γ)
    (hTrace : N.support = B.curves.trace γ)
    (ha : ∀ a : N.Edge,∃ axis : ℝ → ℍ,Isometry axis ∧
      ∀ t,N.curve a t=B.surface.project (axis t)) :
    ∃ β : (Q).model.curves.Primitive,(Q).primitiveProjection β=γ ∧
      (Q).model.curves.trace β ⊆ intrinsicInterior (Q).model ∧
      (∀ j : Fin (Q).model.boundaries,β ≠ (Q).boundary.curve j) ∧
      (∀ p : (Q).model.curves.trace β,Function.Surjective (FundamentalGroup.map
        (⟨Subtype.val,continuous_subtype_val⟩ : C((Q).model.curves.trace β,(Q).model.surface.Point)) p)) ∧
      WP.External.ShortFullFillingGeometry.FullFilling (Q).model (Q).boundary β := by
  obtain ⟨β,hβ,hβI⟩ := exists_native_primitive B hc l s z hz N hN hNon γ hTrace
  exact ⟨β,hβ,hβI,native_primitive_ne_physical B hc l s z hz N hN hNon γ hns β hβ,
    primitive_trace_inclusion_pi1_surjective B hc l s z hz N hN hNon γ hTrace β hβ hβI,
    native_primitive_fullFilling B hc l s z hz N hN hNon γ hTrace β hβ hβI ha⟩

end WP.V5.Stage1.PrimitiveFilling
