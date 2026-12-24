import Papers.WP.Proof.Local.FullWordCut.AxisSets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W)

def annularClasses : Finset B.curves.Primitive :=
  (catalog B hc h W D).filter (fun γ => ∃ c : Cluster B hc h W D,
    clusterCurves B hc h W D c = {γ} ∧ SimpleTrace B γ)

theorem annularClass_simple (γ : B.curves.Primitive) (hγ : γ ∈ annularClasses B hc h W D) :
    SimpleTrace B γ := (Finset.mem_filter.mp hγ).2.choose_spec.2

theorem annular_word_mem (w : axialWords W)
    (hw : Annular B hc h W D (wordCluster B hc h W D w)) :
    closedWordClass B.surface hc h B.curves W D w ∈ annularClasses B hc h W D := by
  obtain ⟨γ, hγ, hs⟩ := hw
  have hm := wordClass_mem_cluster B hc h W D w
  rw [hγ, Finset.mem_singleton] at hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩, ?_⟩
  exact ⟨wordCluster B hc h W D w, by rwa [hm], hm.symm ▸ hs⟩

/-- The annular singleton trace avoids every nonannular word trace. This
uses the proved filled-interior avoidance, not a new filling hypothesis. -/
theorem nonannular_word_avoids_annular (P : SupportingPieceClassics B hc)
    (w : axialWords W) (hw : Nonannular B hc h W D (wordCluster B hc h W D w))
    (γ : B.curves.Primitive) (hγ : γ ∈ annularClasses B hc h W D) :
    Disjoint (closedWordTrace B.surface w.val) (B.curves.trace γ) := by
  obtain ⟨c, hsingle, hs⟩ := (Finset.mem_filter.mp hγ).2
  have hcd : c ≠ wordCluster B hc h W D w := by
    intro he
    apply cluster_dichotomy_disjoint B hc h W D (wordCluster B hc h W D w)
    exact ⟨hw, he ▸ (show Annular B hc h W D c from ⟨γ, hsingle, hs⟩)⟩
  have hmem : γ ∈ clusterCurves B hc h W D c := by rw [hsingle]; simp
  have havoid := foreign_cluster_trace_avoids_support B hc h W D P
    (wordCluster B hc h W D w) c hw hcd γ hmem
  have hcontains : closedWordTrace B.surface w.val ⊆
      (clusterSupport B hc h W D P (wordCluster B hc h W D w) hw).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P (wordCluster B hc h W D w) hw).piece.model := by
    rw [← closedWordClass_trace B.surface hc h B.curves W D w]
    exact (clusterSupport B hc h W D P (wordCluster B hc h W D w) hw).contains _
      (wordClass_mem_cluster B hc h W D w)
  exact havoid.symm.mono_left hcontains

end WP.V5.Local.FullWordCut
