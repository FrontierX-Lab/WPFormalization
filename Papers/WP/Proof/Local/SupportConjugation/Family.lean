import Papers.WP.Proof.Local.SupportConjugation.Catalog
import Papers.WP.Proof.Local.FilledComponent.SourceCutAvoidance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration

/-- A literal enumeration of a finite actual closed-geodesic catalogue. -/
def finiteCatalogCurve (B : BorderedGeometry.{u,v}) (F : Finset B.curves.Primitive)
    (i : Fin F.card) : B.curves.Primitive := ((F.equivFin.symm i)).val

/-- Actual nonannular supporting IMAGES built by the existing genuine
geometric creator on all connected components of this finite trace graph.
This is a geometric set definition, not a decoder or a tuple-law field. -/
def filledImages (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (F : Finset B.curves.Primitive) : Set (Set B.surface.Point) :=
  {U | ∃ (c : CurveCluster B (finiteCatalogCurve B F))
      (hn : 2 ≤ (clusterPrimitives B (finiteCatalogCurve B F) c).card ∨
        ∃ gamma ∈ clusterPrimitives B (finiteCatalogCurve B F) c, ¬SimpleTrace B gamma),
    U=(P.support _ (clusterPrimitives_nonempty B _ c)
      (clusterPrimitives_preconnected B _ c) hn).piece.point ''
      intrinsicInterior (P.support _ (clusterPrimitives_nonempty B _ c)
        (clusterPrimitives_preconnected B _ c) hn).piece.model}

lemma filledImages_word_catalog (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) :
    filledImages B hc P (catalog B hc h W D)=
      {U | ∃ s : SupportCluster B hc h W D, U=filledInterior B hc h W D P s} := by
  ext U
  constructor
  · rintro ⟨c,hn,hU⟩
    exact ⟨⟨c,hn⟩,hU⟩
  · rintro ⟨s,hU⟩
    exact ⟨s.val,s.property,hU⟩

/-- The SAME actual unrooted supporting-image family is unchanged under
ONE common actual deck conjugator. No component/coset uniqueness or orbit
integration theorem is smuggled into the definition. -/
theorem filled_support_images_conjugate
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (P : SupportingPieceClassics B hc) (h : DeckRegularity B.surface)
    (g : Deck (sourceGroup B.surface h)) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) :
    {U | ∃ s : SupportCluster B hc h (conjugateWords (g : PSL2) W)
        (conjugateFamily (sourceGroup B.surface h) g W D),
      U=filledInterior B hc h (conjugateWords (g : PSL2) W)
        (conjugateFamily (sourceGroup B.surface h) g W D) P s}=
      {U | ∃ s : SupportCluster B hc h W D, U=filledInterior B hc h W D P s} := by
  rw [←filledImages_word_catalog,←filledImages_word_catalog]
  apply congrArg (filledImages B hc P)
  exact closedWordCatalog_conjugate B.surface hc B.curves h g W D

end WP.V5.Local.SupportConjugation
