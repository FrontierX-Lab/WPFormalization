import Papers.WP.Proof.Local.SupportCut.BoundaryGeometry

/-! On the actual connected nonannular word-support piece, the hyperbolic
words avoid its actual deduplicated boundary cut. Their ellipticity is PROVED,
not a new supporting-creator field or a list of independent conjugacies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (P : SupportingPieceClassics B hc)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
  (hne : (closedWordCatalog B.surface hc h B.curves W D).Nonempty)
  (hconn : IsPreconnected (⋃ w : axialWords W, closedWordTrace B.surface w.val))
  (hnonan : 2 ≤ (closedWordCatalog B.surface hc h B.curves W D).card ∨
    ∃ c ∈ closedWordCatalog B.surface hc h B.curves W D, ¬SimpleTrace B c)

local notation "Q" => (wordSupport B hc h P W D hne hconn hnonan).piece

theorem supportBoundary_isSimpleCut :
    IsSimpleCut (sourceGroup B.surface h) (boundaryAxes Q h) :=
  boundaryAxes_isSimpleCut Q hc h (wordSupport B hc h P W D hne hconn hnonan).boundary

theorem wordTrace_avoids_supportBoundary (w : axialWords W) :
    Disjoint (projection (sourceGroup B.surface h) '' axisSet w.val)
      (downstairsCut (sourceGroup B.surface h) (boundaryAxes Q h)) := by
  rw [← sourceRead_wordTrace B.surface hc h w.val,
    boundaryCut_eq_read_frontier Q hc h (wordSupport B hc h P W D hne hconn hnonan).region]
  apply (Set.disjoint_image_iff (sourceRead B.surface hc h).injective).2
  have hf : Disjoint ((Q).point '' intrinsicInterior (Q).model)
      (frontier ((Q).point '' intrinsicInterior (Q).model)) :=
    (disjoint_frontier_iff_isOpen.mpr (Q).image_open).symm
  exact hf.mono_left (wordSupport_contains B hc h P W D hne hconn hnonan w)

def axialWordDeck {Gamma : SurfaceGroup} {W' : Finset PSL2}
    (D' : WordRootFamily Gamma W') (w : axialWords W') : Deck Gamma := by
  refine ⟨w.val, ?_⟩
  have hm := Gamma.val.group.pow_mem (D' w).root.deck.property (D' w).multiplicity
  exact (D' w).power_eq ▸ hm

/-- Genuine hyperbolic-word ellipticity for the actual supporting-boundary
cut. It leaves the fixed component existential; it is not yet the common
supporting vertex/coset conclusion. -/
theorem every_axial_word_fixes_component (w : axialWords W) :
    ∃ c : Vertex (sourceGroup B.surface h) (boundaryAxes Q h),
      componentAction (sourceGroup B.surface h) (boundaryAxes Q h) (axialWordDeck D w) c = c := by
  apply axis_avoids_cut_elliptic
  · exact (Finset.mem_filter.mp w.property).2
  · exact wordTrace_avoids_supportBoundary B hc h P W D hne hconn hnonan w

end WP.V5.Local.SupportCut
