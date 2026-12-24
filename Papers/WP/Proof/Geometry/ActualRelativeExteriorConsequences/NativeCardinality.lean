import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.IndexedComponents

noncomputable section
namespace WP.V5.Stage1.ExteriorConsequences

/-- Genuine pi0 transport through a given SAME-space homeomorphism. -/
def connectedComponentsEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, Homeomorph.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [Continuous.connectedComponentsMap_mk, Homeomorph.apply_symm_apply]

end WP.V5.Stage1.ExteriorConsequences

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
local instance nativeLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance nativeLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D

local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D

/-- Only the proved ULift representation of the SAME actual core is
removed. This maps the actual native outside to the SAME generic outside,
not to a different metric quotient or a differently chosen support. -/
def nativeOutsideHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    {p : (Q).model.surface.Point // p ∉ (R hD)} ≃ₜ {p : Space K C // p ∉ (U hD)} :=
  (H).subtype (fun p => by
    change p ∉ (R hD) ↔ (H) p ∉ (H) '' (R hD)
    exact not_congr (H).injective.mem_set_image.symm)

/-- Actual native components retain the exact original network cycle labels
through the SAME actual core homeomorphism. -/
def nativeOutsideCycleEquiv
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    ConnectedComponents {p : (Q).model.surface.Point // p ∉ (R hD)} ≃
      D.rotation.BoundaryCycle N :=
  (connectedComponentsEquiv (nativeOutsideHomeomorph B hc l s z hz N hN hNon D hD)).trans
    (actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD)

/-- Pointwise label transport is exactly the original native point map. -/
theorem nativeOutsideCycleEquiv_mk
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : {p : (Q).model.surface.Point // p ∉ (R hD)}) :
    nativeOutsideCycleEquiv B hc l s z hz N hN hNon D hD (ConnectedComponents.mk p) =
      actualOutsideCycleEquiv B hc l s z hz N hN hNon D hD
        (ConnectedComponents.mk (nativeOutsideHomeomorph B hc l s z hz N hN hNon D hD p)) := rfl

/-- The SAME actual native connected-component set maps onto the WHOLE
original generic component. This is a component dictionary, not merely a
cardinality statement or independent existence of models. -/
theorem nativeOutside_component_image
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : {p : (Q).model.surface.Point // p ∉ (R hD)}) :
    (H) '' connectedComponentIn (R hD)ᶜ p.val =
      connectedComponentIn (U hD)ᶜ ((H) p.val) := by
  have h := (H).image_connectedComponentIn (s := (R hD)ᶜ) (x := p.val) p.property
  rw [(H).image_compl] at h
  exact h

/-- Genuine finiteness in the ORIGINAL native universe. -/
theorem nativeOutside_finite
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Finite (ConnectedComponents {p : (Q).model.surface.Point // p ∉ (R hD)}) :=
  Finite.of_equiv (D.rotation.BoundaryCycle N)
    (nativeOutsideCycleEquiv B hc l s z hz N hN hNon D hD).symm

/-- Exact original native component count, preserving all original cycle
labels and the actual support/network. -/
theorem nativeOutside_card
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Nat.card (ConnectedComponents {p : (Q).model.surface.Point // p ∉ (R hD)}) =
      Fintype.card (D.rotation.BoundaryCycle N) := by
  exact Nat.card_eq_of_equiv_fin
    ((nativeOutsideCycleEquiv B hc l s z hz N hN hNon D hD).trans
      (Fintype.equivFin (D.rotation.BoundaryCycle N)))

/-- The actual finite exterior count obeys the already proved original
rotation/dart bound, with the SAME network edges and multiplicities. -/
theorem actualOutside_card_le_twice_edges
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Nat.card (ConnectedComponents {p : Space K C // p ∉ (U hD)}) ≤
      2 * Nat.card N.Edge := by
  rw [actualOutside_card B hc l s z hz N hN hNon D hD]
  simpa only [Nat.card_eq_fintype_card] using D.rotation.boundaryCycle_card_le N

/-- The same actual edge bound in the ORIGINAL native universe. -/
theorem nativeOutside_card_le_twice_edges
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Nat.card (ConnectedComponents {p : (Q).model.surface.Point // p ∉ (R hD)}) ≤
      2 * Nat.card N.Edge := by
  rw [nativeOutside_card B hc l s z hz N hN hNon D hD]
  simpa only [Nat.card_eq_fintype_card] using D.rotation.boundaryCycle_card_le N

end WP.V5.Stage1.ExteriorConsequences
