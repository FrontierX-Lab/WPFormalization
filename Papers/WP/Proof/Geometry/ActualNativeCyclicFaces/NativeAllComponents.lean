import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.FullCoverGroup
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.ComponentTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicModel.Axial
open StrongTrace NativeFaces NativeFaceMetric NativeFaceConvex

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- EVERY actual boundary-face lift component has the ORIGINAL physical
cuff as its primitive generator, transported by ONE genuine original deck.
The SAME transporter relates the actual components and stabilizers. The
matrix subgroup and positive physical period are kept literally. -/
theorem actual_boundary_full_cover_all_components
    (C : Set (Q).model.surface.Point)
    (hC : IsBoundaryFillingCylinder (Q).model (Q).boundary C)
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' C) :
    ∃ j : Fin (Q).model.boundaries,
      let beta := (Q).boundary.curve j
      let u := Classes.representative K beta.down
      let δ := (deckEquiv K).symm u.deck
      ∃ b : K,
        b • connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' C)) (u.axis 0) =
          connectedComponentIn (OrbitSurface.projection K ⁻¹' (J '' C)) x ∧
        MulAction.stabilizer K (connectedComponentIn
          (OrbitSurface.projection K ⁻¹' (J '' C)) x) = Subgroup.zpowers (b * δ * b⁻¹) ∧
        (MulAction.stabilizer K (connectedComponentIn
          (OrbitSurface.projection K ⁻¹' (J '' C)) x)).map (K).subtype =
            Subgroup.zpowers ((b * δ * b⁻¹ : K) : SL(2,ℝ)) ∧
        translationLength ((b * δ * b⁻¹ : K) : SL(2,ℝ)) = (Q).model.curves.length beta ∧
        2 < |Matrix.trace (((b * δ * b⁻¹ : K) : SL(2,ℝ))).val| := by
  obtain ⟨j,e,he⟩ := hC
  let beta := (Q).boundary.curve j
  let u := Classes.representative K beta.down
  let δ := (deckEquiv K).symm u.deck
  let U := J '' C
  let ee := e.trans ((actual_full_orbit_isometry B hc l s z hz N hN hNon).isEmbedding.homeomorphImage C)
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle :=
    (show Function.Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace
      continuous_quot_mk
  let : ContractibleSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace U := ee.locallyPathConnectedSpace
  let : PathConnectedSpace U := ee.pathConnectedSpace
  have htrace : (Q).model.curves.trace beta ⊆ C := by
    rw [←he]
    rintro p ⟨t,rfl⟩
    exact (e (t,⟨0,by simp⟩)).property
  have hU (t : ℝ) : OrbitSurface.projection K (u.axis t) ∈ U := by
    have ht : OrbitSurface.projection K (u.axis t) ∈ Classes.trace K beta.down :=
      ⟨u.axis t,mem_range_self t,rfl⟩
    rw [←actual_native_trace_full_orbit B hc l s z hz N hN hNon beta] at ht
    exact image_mono htrace ht
  let H0 := MulAction.stabilizer K (connectedComponentIn (OrbitSurface.projection K ⁻¹' U) (u.axis 0))
  obtain ⟨g,hg⟩ := connected_stabilizer_eq_zpowers_of_boundary_cylinder K U ee (u.axis 0) (hU 0)
  let : IsCyclic H0 := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H0).mpr ⟨g,hg.symm⟩
  obtain ⟨hH0,hperiod⟩ := cyclic_subgroup_containing_axis_eq_zpowers K H0 u
    (primitive_axis_deck_mem_connected_stabilizer K U u hU)
  obtain ⟨b,hb,hConj⟩ := subregion_stabilizer_deck_conjugacy K U (u.axis 0) x (hU 0) hx
  have hH : MulAction.stabilizer K (connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x) =
      Subgroup.zpowers (b * δ * b⁻¹) := by
    rw [hConj]
    change H0.map (MulAut.conj b).toMonoidHom = _
    rw [hH0,MonoidHom.map_zpowers]
    rfl
  have hp : translationLength (((b * δ * b⁻¹ : K) : SL(2,ℝ))) = (Q).model.curves.length beta := by
    change translationLength ((b : SL(2,ℝ)) * (δ : SL(2,ℝ)) * (b : SL(2,ℝ))⁻¹) = _
    rw [translationLength_conjugate,hperiod,actual_native_full_class_period B hc l s z hz N hN hNon]
    rfl
  have hhyper := representedAxis_hyperbolic K u δ ((deckEquiv K).apply_symm_apply u.deck).symm
  refine ⟨j,b,hb,hH,?_,hp,?_⟩
  · rw [hH,MonoidHom.map_zpowers]
    rfl
  · change 2 < |Matrix.trace (((b : SL(2,ℝ)) * (δ : SL(2,ℝ)) * (b : SL(2,ℝ))⁻¹)).val|
    rwa [trace_conjugate]

end WP.V5.Stage1.CyclicFaces
