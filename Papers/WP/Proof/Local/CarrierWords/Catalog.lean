import Papers.WP.Proof.Local.CarrierWords.Tuple

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierWords
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters
open WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut WP.V5.Local.Complement
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCut WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem catalog_class_has_word (q : B.curves.Primitive) (hq : q ∈ catalog B hc h W D) :
    ∃ w : axialWords W, closedWordClass B.surface hc h B.curves W D w = q := by
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hq
  exact ⟨w,hw⟩

theorem cluster_class_mem_catalog (c : Cluster B hc h W D) (q : B.curves.Primitive)
    (hq : q ∈ clusterCurves B hc h W D c) : q ∈ catalog B hc h W D := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hq
  rw [← he]
  exact ((catalog B hc h W D).equivFin.symm i).property

theorem wordCluster_eq_of_class_mem (w : axialWords W) (c : Cluster B hc h W D)
    (hq : closedWordClass B.surface hc h B.curves W D w ∈ clusterCurves B hc h W D c) :
    wordCluster B hc h W D w = c := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hq
  have hii : i = wordIndex B hc h W D w :=
    catalogCurve_injective B hc h W D (he.trans (catalogCurve_wordIndex B hc h W D w).symm)
  change WP.FiniteIntersectionClusters.cluster _ (wordIndex B hc h W D w) = c
  rw [← hii]
  exact (WP.FiniteIntersectionClusters.mem_members _ _ _).mp hi

theorem all_nonannular_clusters_equal
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hR : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ⊆ liftedInterior B hc h W D P s)
    (hfix : ∀ w : axialWords W, axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
    (d : Cluster B hc h W D) (hd : Nonannular B hc h W D d) : d = s.val := by
  obtain ⟨q,hq⟩ := clusterCurves_nonempty B hc h W D d
  obtain ⟨w,hw⟩ := catalog_class_has_word B hc h W D q (cluster_class_mem_catalog B hc h W D d q hq)
  have hwd : wordCluster B hc h W D w = d := wordCluster_eq_of_class_mem B hc h W D w d (hw.symm ▸ hq)
  exact hwd.symm.trans (nonannular_word_uses_same_support B hc h W D P c s hR w (hfix w) (hwd.symm ▸ hd))

theorem annular_class_is_same_support_boundary
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hR : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ⊆ liftedInterior B hc h W D P s)
    (hfix : ∀ w : axialWords W, axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
    (q : B.curves.Primitive) (hq : q ∈ annularClasses B hc h W D) :
    q ∈ boundaryClasses (clusterSupport B hc h W D P s.val s.property).piece := by
  obtain ⟨d,hd,hSimple⟩ := (Finset.mem_filter.mp hq).2
  obtain ⟨w,hw⟩ := catalog_class_has_word B hc h W D q (Finset.mem_filter.mp hq).1
  have hwd := wordCluster_eq_of_class_mem B hc h W D w d
    (hw.symm ▸ (show q ∈ clusterCurves B hc h W D d by rw [hd]; simp))
  have hAnn : Annular B hc h W D (wordCluster B hc h W D w) := hwd.symm ▸ ⟨q,hd,hSimple⟩
  obtain ⟨j,hj⟩ := annular_word_is_same_support_boundary B hc h W D P c s hR w (hfix w) hAnn
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm.trans hw⟩

/-- The entire actual geometric full cut is exactly the projected native
formal boundary classes of ONE genuine support. Formal slots remain indexed
separately, so two sides may still project to the same class. -/
theorem full_cut_eq_same_support_boundary
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (s : SupportCluster B hc h W D)
    (hR : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ⊆ liftedInterior B hc h W D P s)
    (hfix : ∀ w : axialWords W, axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c) :
    fullCutClasses B hc h W D P = boundaryClasses (clusterSupport B hc h W D P s.val s.property).piece := by
  apply Finset.Subset.antisymm
  · intro q hq
    rcases Finset.mem_union.mp hq with hb | ha
    · obtain ⟨⟨d,j⟩,_,he⟩ := Finset.mem_image.mp hb
      have hds : d = s := Subtype.ext (all_nonannular_clusters_equal B hc h W D P c s hR hfix d.val d.property)
      cases hds
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩
    · exact annular_class_is_same_support_boundary B hc h W D P c s hR hfix q ha
  · intro q hq
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hq
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨s,j⟩,Finset.mem_univ _,he⟩)

end WP.V5.Local.CarrierWords
