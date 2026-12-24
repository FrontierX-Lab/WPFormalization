import Papers.WP.Proof.Local.DisjointCarriers.Incidences
import Papers.WP.Proof.Local.ConnectedCarrier.Image
import Papers.WP.Proof.Local.ClusterHulls.ProjectedHulls
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Profiles

/-! The original pair of nonsimple primitive geodesics determines one
physical cut. Its two carrier components and the opposite sides of
shared boundary geodesics are recovered inside that cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Stage1.DisjointCarriers
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.ConnectedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

/-- The actual minimal carrier of a single nonsimple geodesic is in the
existing physical carrier catalogue. -/
def nonsimpleCarrierImage (γ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) :
    CarrierImage B hc (originalSupportingPieces B hc l) := by
  let S := actualNonsimpleSupport B hc l γ hγ
  refine ⟨S.piece.point '' intrinsicInterior S.piece.model,?_⟩
  apply supporting_piece_image_mem_allFilledImages B hc _ {γ} (Finset.singleton_nonempty γ) _ _ S
  · rw [← actualPrimitiveNetwork_support_carrier B hc l γ]
    exact isPreconnected_iff_preconnectedSpace.mpr (actualPrimitiveNetwork_preconnected B hc l γ)
  · exact Or.inr ⟨γ,Finset.mem_singleton_self γ,hγ⟩

/-- The two original trace sets have disjoint physical carrier interiors. -/
theorem actual_nonsimple_carrier_images_disjoint
    (γ δ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ)
    (hTraces : Disjoint (B.curves.trace γ) (B.curves.trace δ)) :
    Disjoint (nonsimpleCarrierImage B hc l γ hγ).val (nonsimpleCarrierImage B hc l δ hδ).val := by
  apply WP.V5.Local.ClusterHulls.supporting_interiors_disjoint B hc {γ} {δ}
    (actualNonsimpleSupport B hc l γ hγ) (actualNonsimpleSupport B hc l δ hδ)
  simpa [carrier] using hTraces

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- The forward direction of Lemma T.1 on the original complete surface.
The actual two marked carrier children use the canonical union cut.
The opposite sides of any shared slot give its two original incidences. -/
theorem actual_nonsimple_pair_joint_cut {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
    (γ δ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ)
    (hTraces : Disjoint (B.curves.trace γ) (B.curves.trace δ)) :
    let SP := originalSupportingPieces B hc l
    let Y := nonsimpleCarrierImage B hc l γ hγ
    let Z := nonsimpleCarrierImage B hc l δ hδ
    let hYZ := actual_nonsimple_carrier_images_disjoint B hc l γ δ hγ hδ hTraces
    let U := boundaryCatalogue B (normalizedPiece B hc l SP Y)
    let V := boundaryCatalogue B (normalizedPiece B hc l SP Z)
    let F := U ∪ V
    let kappa := nativeEdges B hc l F
    let hi := nativeEdges_injective B hc l F
    let hs := nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l SP SP Y Z)
    let hd := nativeEdges_disjoint B hc l F (fun a ha b hb hab =>
      disjoint_carrier_union_catalogue_disjoint B hc l SP SP Y Z hYZ a b ha hb hab)
    let D := cutData B hc l kappa hi hs hd beta
    Disjoint Y.val Z.val ∧
      (∀ a ∈ U, a ∉ V → Disjoint (B.curves.trace a) (closure Z.val)) ∧
      (∀ a ∈ V, a ∉ U → Disjoint (B.curves.trace a) (closure Y.val)) ∧
      (∀ a : Fin D.components, WP.Stable (D.genus a) (D.boundaryCount a)) ∧
      D.ConnectedWithin Finset.univ ∧
      ∃ c d : Fin D.components, c ≠ d ∧
        Y.val = (pieceAt B hc l kappa hi hs hd beta c).point ''
          intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
        Z.val = (pieceAt B hc l kappa hi hs hd beta d).point ''
          intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model ∧
        (∀ e : Fin F.card, ∃ b : Fin 2, D.edgeVertex (e,b) = c ∨ D.edgeVertex (e,b) = d) ∧
        ∀ e : Fin F.card, sourceCurve B hc l kappa e ∈ U ∩ V ↔
          ∃ b b' : Fin 2, b ≠ b' ∧ D.edgeVertex (e,b) = c ∧ D.edgeVertex (e,b') = d := by
  intro SP Y Z hYZ U V F kappa hi hs hd D
  refine ⟨hYZ, ?_, ?_, cut_stable B hc l kappa hi hs hd beta,
    cut_connected B hc l kappa hi hs hd beta, ?_⟩
  · exact carrier_boundary_disjoint_closed_other B hc l SP SP Y Z hYZ
  · exact carrier_boundary_disjoint_closed_other B hc l SP SP Z Y hYZ.symm
  obtain ⟨c,d,hcd,hY,hZ,hEdges⟩ := disjoint_carriers_actual_children_cover_all_edges B hc l beta SP SP Y Z hYZ
  refine ⟨c,d,hcd,hY,hZ,hEdges,?_⟩
  intro e
  have hU := actual_child_boundary_iff_edge_incidence B hc l beta kappa hi hs hd
    (normalizedPiece B hc l SP Y) (normalizedRegion B hc l SP Y) (normalizedBoundary B hc l SP Y) c
    ((normalized_image B hc l SP Y).trans hY) e
  have hV := actual_child_boundary_iff_edge_incidence B hc l beta kappa hi hs hd
    (normalizedPiece B hc l SP Z) (normalizedRegion B hc l SP Z) (normalizedBoundary B hc l SP Z) d
    ((normalized_image B hc l SP Z).trans hZ) e
  rw [Finset.mem_inter,hU,hV]
  constructor
  · rintro ⟨⟨b,hb⟩,⟨b',hb'⟩⟩
    refine ⟨b,b',?_,hb,hb'⟩
    rintro rfl
    exact hcd (hb.symm.trans hb')
  · rintro ⟨b,b',_,hb,hb'⟩
    exact ⟨⟨b,hb⟩,⟨b',hb'⟩⟩

end WP.V5.Stage1.DisjointCarriers
