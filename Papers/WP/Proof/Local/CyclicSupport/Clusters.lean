import Papers.WP.Proof.Local.CyclicSupport.Catalog

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CyclicSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CarrierWords WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
  (c : PSL2) (hPrim : IsPrimitiveIn (sourceGroup B.surface h).val.group c)
  (hW : ∀ w ∈ W, w ∈ Subgroup.zpowers c) (w0 : axialWords W)
include c hPrim hW

theorem cyclic_cluster_singleton (d : Cluster B hc h W D) :
    clusterCurves B hc h W D d = {closedWordClass B.surface hc h B.curves W D w0} := by
  have hsub : clusterCurves B hc h W D d ⊆ {closedWordClass B.surface hc h B.curves W D w0} := by
    intro q hq
    have hm := cluster_class_mem_catalog B hc h W D d q hq
    rwa [cyclic_catalog_singleton B hc h W D c hPrim hW w0] at hm
  obtain ⟨q,hq⟩ := clusterCurves_nonempty B hc h W D d
  have hqeq := Finset.mem_singleton.mp (hsub hq)
  apply Finset.Subset.antisymm hsub
  intro r hr
  rw [Finset.mem_singleton] at hr
  rw [hr,← hqeq]
  exact hq

theorem cyclic_all_clusters_nonannular
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves W D w0))
    (d : Cluster B hc h W D) : Nonannular B hc h W D d := by
  exact Or.inr ⟨_,by rw [cyclic_cluster_singleton B hc h W D c hPrim hW w0 d]; simp,hNS⟩

theorem cyclic_cluster_unique (d : Cluster B hc h W D) : d = wordCluster B hc h W D w0 := by
  apply (wordCluster_eq_of_class_mem B hc h W D w0 d ?_).symm
  rw [cyclic_cluster_singleton B hc h W D c hPrim hW w0 d]
  simp

theorem cyclic_nonsimple_full_cut_eq_boundary (P : SupportingPieceClassics B hc)
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves W D w0))
    (s : SupportCluster B hc h W D) :
    fullCutClasses B hc h W D P = boundaryClasses (clusterSupport B hc h W D P s.val s.property).piece := by
  have hUnique (d : SupportCluster B hc h W D) : d = s := Subtype.ext
    ((cyclic_cluster_unique B hc h W D c hPrim hW w0 d.val).trans
      (cyclic_cluster_unique B hc h W D c hPrim hW w0 s.val).symm)
  have hAnn : annularClasses B hc h W D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqCat := (Finset.mem_filter.mp hq).1
    rw [cyclic_catalog_singleton B hc h W D c hPrim hW w0,Finset.mem_singleton] at hqCat
    exact hNS (hqCat ▸ annularClass_simple B hc h W D q hq)
  apply Finset.Subset.antisymm
  · intro q hq
    rcases Finset.mem_union.mp hq with hb | ha
    · obtain ⟨⟨d,j⟩,_,he⟩ := Finset.mem_image.mp hb
      have hds := hUnique d
      cases hds
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩
    · rw [hAnn] at ha
      simp at ha
  · intro q hq
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hq
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨s,j⟩,Finset.mem_univ _,he⟩)

end WP.V5.Local.CyclicSupport
