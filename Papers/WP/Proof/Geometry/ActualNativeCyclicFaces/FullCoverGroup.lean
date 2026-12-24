import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.NativeCylinder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : WP.Critical.ShortConfiguration.EmbeddedNetwork.{u,0} B.surface.Point)
  [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Literal subgroup equality in the ORIGINAL SL ambient group, with the
same physical cuff period and the genuine complete cyclic-cover coordinate
shift. This is a coordinate identity, not an assertion that the product
coordinate topology supplies the hyperbolic metric or area. -/
theorem actual_boundary_full_cover_group_and_shift
    (C : Set (Q).model.surface.Point)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary C) :
    ∃ j : Fin (Q).model.boundaries,
      let beta := (Q).boundary.curve j
      let u := Classes.representative K beta.down
      let δ := (deckEquiv K).symm u.deck
      ∃ hh : 2 < |Matrix.trace (δ : SL(2,ℝ)).val|,
        (MulAction.stabilizer K (connectedComponentIn
          (OrbitSurface.projection K ⁻¹' (J '' C)) (u.axis 0))).map (K).subtype =
            Subgroup.zpowers (δ : SL(2,ℝ)) ∧
        translationLength (δ : SL(2,ℝ)) = (Q).model.curves.length beta ∧
        ∀ n : ℤ, ∀ p : ℍ,
          coordinates (δ : SL(2,ℝ)) hh ((δ : SL(2,ℝ))^n • p) =
            ((coordinates (δ : SL(2,ℝ)) hh p).1,
              (coordinates (δ : SL(2,ℝ)) hh p).2 + n * (Q).model.curves.length beta) := by
  obtain ⟨j,hgroup,hperiod⟩ := actual_boundary_region_stabilizer_physical_period B hc l s z hz N hN hNon C hC
  let beta := (Q).boundary.curve j
  let u := Classes.representative K beta.down
  let δ := (deckEquiv K).symm u.deck
  have hdeck : u.deck = deckEquiv K δ := ((deckEquiv K).apply_symm_apply u.deck).symm
  have hh := representedAxis_hyperbolic K u δ hdeck
  refine ⟨j,hh,?_,hperiod,?_⟩
  · rw [hgroup,MonoidHom.map_zpowers]
    rfl
  · intro n p
    have h := coordinates_zpow (δ : SL(2,ℝ)) hh n p
    rwa [hperiod] at h

end WP.V5.Stage1.CyclicFaces
