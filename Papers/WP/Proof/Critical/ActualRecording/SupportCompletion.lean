import Papers.WP.Proof.Geometry.ActualFiniteCutCompletion.CommonCut
import Papers.WP.Proof.Geometry.ActualCorePI1.Coordinates

/-! Completion and formal slots for the SAME constructed support and the
literal actual finite cut supplied by its native boundary. This does NOT
identify an arbitrary weak CutComponentRealization by its image alone. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.ActualCompletion
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "HS" => CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon
local notation "HD" => CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon
local notation "HZ" => CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
/-- The SAME actual cut creator, not an arbitrary weak piece record. -/
def supportCutPiece (z₂ : ℍ) (hz₂ : z₂ ∈ FiniteCut.cutOpen l.group F) : IntrinsicPiece B :=
  IntrinsicULift.sourcePiece B hc l
    (FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z₂ hz₂ HF HS HD)

/-- Constructed SAME-Q-to-actual-cut completion: no desired isometry, slot
bijection, local-isometry inverse or π₁ result is a source hypothesis. -/
def actualSupportCompletion (z₂ : ℍ) (hz₂ : z₂ ∈ FiniteCut.cutOpen l.group F)
    (hΩ : (Q).point '' intrinsicInterior (Q).model =
      (supportCutPiece B hc l s z hz N hN hNon z₂ hz₂).point ''
        intrinsicInterior (supportCutPiece B hc l s z hz N hN hNon z₂ hz₂).model) :
    SameImageCompletionData Q (supportCutPiece B hc l s z hz N hN hNon z₂ hz₂) :=
  sourceSameCutCompletion B hc l F HS HD z z₂ HZ hz₂ hΩ

/-- Full original metric/boundary/slot dictionary for this SAME actual
support and native cut model. Formal slots with equal ambient classes are
retained by a bijection. The π₁ map is that of this actual completion only. -/
theorem actualSupportCompletion_dictionary (z₂ : ℍ) (hz₂ : z₂ ∈ FiniteCut.cutOpen l.group F)
    (hΩ : (Q).point '' intrinsicInterior (Q).model =
      (supportCutPiece B hc l s z hz N hN hNon z₂ hz₂).point ''
        intrinsicInterior (supportCutPiece B hc l s z hz N hN hNon z₂ hz₂).model) :
    let R := supportCutPiece B hc l s z hz N hN hNon z₂ hz₂
    let e := actualSupportCompletion B hc l s z hz N hN hNon z₂ hz₂ hΩ
    (∀ p, R.point (e.point p)=(Q).point p) ∧
      (∀ p, p ∈ intrinsicBoundary (Q).model ↔ e.point p ∈ intrinsicBoundary R.model) ∧
      (∀ j : Fin (Q).model.boundaries,
        (Q).primitiveProjection ((Q).boundary.curve j) =
          R.primitiveProjection (R.boundary.curve (IntrinsicCompletion.slotEquiv e j)) ∧
        (Q).model.curves.length ((Q).boundary.curve j) =
          R.model.curves.length (R.boundary.curve (IntrinsicCompletion.slotEquiv e j)) ∧
        e.point '' (Q).model.curves.trace ((Q).boundary.curve j) =
          R.model.curves.trace (R.boundary.curve (IntrinsicCompletion.slotEquiv e j))) ∧
      (∀ p, Function.Bijective (FundamentalGroup.map
        (⟨e.point,e.point.continuous⟩ : C((Q).model.surface.Point,R.model.surface.Point)) p)) := by
  dsimp only
  refine ⟨(actualSupportCompletion B hc l s z hz N hN hNon z₂ hz₂ hΩ).ambient,
    (actualSupportCompletion B hc l s z hz N hN hNon z₂ hz₂ hΩ).boundary,?_,?_⟩
  · intro j
    exact ⟨sourceSameCutCompletion_slot_label B hc l F HS HD z z₂ HZ hz₂ hΩ j,
      sourceSameCutCompletion_slot_length B hc l F HS HD z z₂ HZ hz₂ hΩ j,
      IntrinsicCompletion.slotEquiv_trace _ j⟩
  · exact IntrinsicCompletion.completion_pi1_bijective _

end WP.V5.Stage1.ActualCompletion
