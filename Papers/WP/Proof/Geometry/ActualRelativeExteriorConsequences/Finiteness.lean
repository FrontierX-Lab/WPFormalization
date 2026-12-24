import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Actual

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
local instance consequenceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance consequenceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D

/-- The SAME actual outside-component type is genuinely finite. This is
proved before any use of Nat.card, so its infinite-type zero convention is
never used to disguise an infinite family. -/
theorem actualOutside_finite
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Finite (ConnectedComponents {p : Space K C // p ∉ (U hD)}) :=
  Finite.of_equiv (Fin (Fintype.card (D.rotation.BoundaryCycle N)))
    (CollarInjectivity.actualOutsideEquiv B hc l s z hz N hN hNon D hD).symm

/-- Exact cardinality with all original support/network and rotation labels. -/
theorem actualOutside_card
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Nat.card (ConnectedComponents {p : Space K C // p ∉ (U hD)}) =
      Fintype.card (D.rotation.BoundaryCycle N) :=
  Nat.card_eq_of_equiv_fin (CollarInjectivity.actualOutsideEquiv B hc l s z hz N hN hNon D hD)

/-- The SAME bijection, retaining literal BoundaryCycle labels rather than
just the auxiliary Fin enumeration. No new end/cusp/boundary catalogue is
chosen or assumed. -/
def actualOutsideCycleEquiv
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    ConnectedComponents {p : Space K C // p ∉ (U hD)} ≃ D.rotation.BoundaryCycle N :=
  (CollarInjectivity.actualOutsideEquiv B hc l s z hz N hN hNon D hD).trans
    (Fintype.equivFin (D.rotation.BoundaryCycle N)).symm

/-- The cycle-labelled bijection has exactly the original attachment index. -/
theorem actualOutsideCycleEquiv_index
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : ConnectedComponents {p : Space K C // p ∉ (U hD)}) :
    Fintype.equivFin (D.rotation.BoundaryCycle N)
      (actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD c) =
      RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD c := by
  exact (Fintype.equivFin (D.rotation.BoundaryCycle N)).apply_symm_apply _

end WP.V5.Stage1.ExteriorConsequences
