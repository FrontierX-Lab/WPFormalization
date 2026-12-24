import Papers.WP.Proof.Local.PhysicalCosets.Words
import Papers.WP.Proof.Local.SupportEquivalence.Equivalence
import Papers.WP.Proof.Local.CarrierWords.Catalog

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.PhysicalCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets WP.V5.Local.CarrierWords WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

lemma support_cluster_has_interior_word (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (E : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (t : SupportCluster B hc h W E) :
    ∃ w : axialWords W, B.curves.trace (closedWordClass B.surface hc h B.curves W E w) ⊆
      filledInterior B hc h W E SP t := by
  obtain ⟨gamma,hg⟩ := clusterCurves_nonempty B hc h W E t.val
  obtain ⟨w,hw⟩ := catalog_class_has_word B hc h W E gamma (cluster_class_mem_catalog B hc h W E t.val gamma hg)
  refine ⟨w,?_⟩
  rw [hw]
  exact (clusterSupport B hc h W E SP t.val t.property).contains gamma hg

/-- Once an ACTUAL nonannular physical support image is fixed, the whole
based tuple has at most one actual reference-subgroup coset. An interior
axial word and proved vertex root closure supply uniqueness, uniformly for
noncyclic and cyclic-nonsimple tuples. No primitivity/injectivity/j>0 or
normalizer/coset conclusion is an extra premise or source field. -/
theorem physical_support_reference_coset_unique (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h W D)
    {j : ℕ} (a : Fin j → PSL2) (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (t : SupportCluster B hc h (shortBasedWords a) E)
    (hSame : filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s)
    (g k : Deck (sourceGroup B.surface h))
    (hg : tupleGeneratedGroup a ≤
      ((referenceStabilizer B hc h W D SP s).map (MulAut.conj g).toMonoidHom).map
        (sourceGroup B.surface h).val.group.subtype)
    (hk : tupleGeneratedGroup a ≤
      ((referenceStabilizer B hc h W D SP s).map (MulAut.conj k).toMonoidHom).map
        (sourceGroup B.surface h).val.group.subtype) :
    (QuotientGroup.mk g : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s)=
      QuotientGroup.mk k := by
  obtain ⟨w,hInside⟩ := support_cluster_has_interior_word B hc h (shortBasedWords a) E SP t
  rw [hSame] at hInside
  have hAvoid (i) : Disjoint (filledInterior B hc h W D SP s)
      (B.curves.trace (fullCutClass B hc h W D SP i)) :=
    filledInterior_disjoint_cut_class B hc h W D SP s _ (fullCutClass_mem B hc h W D SP i)
  have hCut := liftedInterior_subset_cutOpen B hc h W D SP s (referencePoint_mem B hc h W D SP s)
  let c0 := cutReferenceVertex B hc h W D SP s hCut
  have hS := referenceStabilizer_eq_cut B hc h W D SP s hCut
  have hFix (b : Deck (sourceGroup B.surface h))
      (hb : tupleGeneratedGroup a ≤
        ((referenceStabilizer B hc h W D SP s).map (MulAut.conj b).toMonoidHom).map
          (sourceGroup B.surface h).val.group.subtype) :
      tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D SP)
        (componentAction (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) b c0)).map
          (sourceGroup B.surface h).val.group.subtype := by
    rwa [componentStabilizer_move,←hS]
  have hVertices := interior_word_common_vertex_unique B hc h (fullCutClass B hc h W D SP)
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D SP)
    (filledInterior B hc h W D SP s) hAvoid a E w hInside
    (componentAction (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) g c0)
    (componentAction (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) k c0) (hFix g hg) (hFix k hk)
  have he := congrArg (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D SP)) hVertices
  rw [componentRegion_move,componentRegion_move,reference_region_eq_filled_component] at he
  exact set_orbit_cosets_eq_of_smul_eq _ _ g k he

end WP.V5.Local.PhysicalCosets
