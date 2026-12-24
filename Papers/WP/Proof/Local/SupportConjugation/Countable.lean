import Papers.WP.Proof.Local.SupportConjugation.Family

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration

/-- Genuine countability of the actual source primitive catalogue, obtained
from its exact deck/class dictionary, not assumed as a countable test list. -/
theorem sourcePrimitive_countable (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    (h : DeckRegularity S) : Countable C.Primitive := by
  let := h.discrete
  let : Countable S.Γ := Countable.of_equiv (sourceDeck S) (sourceDeckEquiv S).toEquiv
  apply Function.Injective.countable (f := fun gamma : C.Primitive => (C.representative gamma).deck)
  intro gamma delta he
  have hc : C.classOf (C.representative gamma)=C.classOf (C.representative delta) := by
    apply (C.class_eq_iff _ _).mpr
    exact ⟨1,Or.inl (by simpa using he.symm)⟩
  simpa only [C.class_representative] using hc

/-- All actual nonannular support IMAGES produced by finite closed-word
catalogues form this precise geometric set, without an arbitrary carrier
index or a quotient-model field. -/
def allFilledImages (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) : Set (Set B.surface.Point) :=
  {U | ∃ F : Finset B.curves.Primitive, U ∈ filledImages B hc P F}

lemma filledImages_finite (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (F : Finset B.curves.Primitive) :
    (filledImages B hc P F).Finite := by
  let I := {c : CurveCluster B (finiteCatalogCurve B F) //
    2 ≤ (clusterPrimitives B (finiteCatalogCurve B F) c).card ∨
      ∃ gamma ∈ clusterPrimitives B (finiteCatalogCurve B F) c, ¬SimpleTrace B gamma}
  let image : I → Set B.surface.Point := fun c =>
    (P.support _ (clusterPrimitives_nonempty B _ c.val)
      (clusterPrimitives_preconnected B _ c.val) c.property).piece.point ''
      intrinsicInterior (P.support _ (clusterPrimitives_nonempty B _ c.val)
        (clusterPrimitives_preconnected B _ c.val) c.property).piece.model
  have he : filledImages B hc P F=range image := by
    ext U
    constructor
    · rintro ⟨c,hn,hU⟩
      exact ⟨⟨c,hn⟩,hU.symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨c.val,c.property,rfl⟩
  rw [he]
  exact Set.finite_range image

/-- A countable actual carrier-image index is DERIVED from the true source
catalogue. This supports later nonnegative reindexing but does not itself
identify intrinsic tuples, cosets or WP moduli fibers. -/
theorem allFilledImages_countable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (h : DeckRegularity B.surface) :
    (allFilledImages B hc P).Countable := by
  let := sourcePrimitive_countable B.surface B.curves h
  have he : allFilledImages B hc P=⋃ F : Finset B.curves.Primitive, filledImages B hc P F := by
    ext U
    simp only [allFilledImages,mem_ofPred_eq,mem_iUnion]
  rw [he]
  exact Set.countable_iUnion fun F => (filledImages_finite B hc P F).countable

lemma filledInterior_mem_allFilledImages (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : WP.V5.Local.ClusterBoundaries.SupportCluster B hc h W D) :
    WP.V5.Local.FilledComponent.filledInterior B hc h W D P s ∈ allFilledImages B hc P := by
  refine ⟨WP.V5.Local.WordClusters.catalog B hc h W D,?_⟩
  rw [filledImages_word_catalog]
  exact ⟨s,rfl⟩

abbrev CarrierImage (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) := ↥(allFilledImages B hc P)

theorem carrierImage_countable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (h : DeckRegularity B.surface) : Countable (CarrierImage B hc P) :=
  (allFilledImages_countable B hc P h).to_subtype

end WP.V5.Local.SupportConjugation
