import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualModels
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.OneSide

/-! OWN actual outside-component incidence bijection. The point/index map is
EXACTLY the previously frozen actual supplier, now proved injective by
actual two-half-collar gluing and genuine planar openness. No incidence,
root/support, filling or statistical conclusion is made a source field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CollarInjectivity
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
local instance incidenceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance incidenceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D

/-- DISTINCT original outside components cannot share their actual RN
frontier-circle index. This is the OWN one-exterior-side application on the
SAME actual support/network and its regular-closed compact native region. -/
theorem actualOutsideIndex_injective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Function.Injective (RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD) := by
  intro c d he
  by_contra hcd
  have hCModel := actual_component_relative_models B hc l s z hz N hN hNon D hD c
  have hDModel := actual_component_relative_models B hc l s z hz N hN hNon D hD d
  rw [he] at hCModel
  exact core_relative_regions_cannot_share_attachment K C
    (RNRegion.genericRegion_regular_closed B hc l s z hz N hN hNon D hD)
    (outsideComponent_subset_compl (U hD) c) (outsideComponent_subset_compl (U hD) d)
    (RelativeIncidence.indexedCircle_subset_frontier (E hD)
      (RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD d))
    (outsideComponent_disjoint (U hD) c d hcd) hCModel hDModel

/-- The ACTUAL original outside components and original whole RN frontier
circle indices are in bijection. Forward map is the SAME frozen actual
index; neither a count equality nor an arbitrary catalogue is substituted. -/
def actualOutsideEquiv
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    ConnectedComponents {p : Space K C // p ∉ (U hD)} ≃
      Fin (Fintype.card (D.rotation.BoundaryCycle N)) :=
  Equiv.ofBijective (RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD)
    ⟨actualOutsideIndex_injective B hc l s z hz N hN hNon D hD,
      RelativeIncidence.actualOutsideIndex_surjective B hc l s z hz N hN hNon D hD⟩

/-- Literal original labels and same original actual component. -/
theorem actualOutsideEquiv_apply
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : ConnectedComponents {p : Space K C // p ∉ (U hD)}) :
    actualOutsideEquiv B hc l s z hz N hN hNon D hD c =
      RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD c := rfl

/-- The original WHOLE attaching circle, with exact original actual index,
is retained by the genuine bijection. -/
theorem actualOutsideEquiv_attachment
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : ConnectedComponents {p : Space K C // p ∉ (U hD)}) :
    closure (RelativeIncidence.outsideComponent (U hD) c) \ RelativeIncidence.outsideComponent (U hD) c =
      indexedCircle (E hD) (actualOutsideEquiv B hc l s z hz N hN hNon D hD c) :=
  RelativeIncidence.actualOutsideIndex_spec B hc l s z hz N hN hNon D hD c

end WP.V5.Stage1.CollarInjectivity
