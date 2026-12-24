import Papers.WP.Proof.Local.WordClusters.CatalogClusters

/-! Every actual axial word is covered by a real filled graph component or
an isolated simple geodesic. No whole-graph connectedness is assumed. This is
not yet a statement that the based generated group has one common carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordClusters
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W)

def wordIndex (w : axialWords W) : Fin (catalog B hc h W D).card :=
  (catalog B hc h W D).equivFin ⟨closedWordClass B.surface hc h B.curves W D w,
    Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩

@[simp] theorem catalogCurve_wordIndex (w : axialWords W) :
    catalogCurve B hc h W D (wordIndex B hc h W D w) =
      closedWordClass B.surface hc h B.curves W D w := by
  unfold catalogCurve wordIndex
  rw [Equiv.symm_apply_apply]

def wordCluster (w : axialWords W) : Cluster B hc h W D :=
  WP.FiniteIntersectionClusters.cluster
    (WP.Critical.ShortConfiguration.traceFamily B (catalogCurve B hc h W D))
    (wordIndex B hc h W D w)

theorem wordClass_mem_cluster (w : axialWords W) :
    closedWordClass B.surface hc h B.curves W D w ∈
      clusterCurves B hc h W D (wordCluster B hc h W D w) := by
  apply Finset.mem_image.mpr
  refine ⟨wordIndex B hc h W D w, ?_, catalogCurve_wordIndex B hc h W D w⟩
  exact (WP.FiniteIntersectionClusters.mem_members _ _ _).2 rfl

/-- The initial geometric coverage of ALL actual axial words. The filled
pieces are actual connected trace-cluster supports; simple singleton clusters
retain their genuine source primitive geodesic. -/
theorem every_axial_word_supported_or_simple (P : SupportingPieceClassics B hc)
    (w : axialWords W) :
    (∃ c : Cluster B hc h W D, ∃ hn : Nonannular B hc h W D c,
      closedWordTrace B.surface w.val ⊆
        (clusterSupport B hc h W D P c hn).piece.point ''
          intrinsicInterior (clusterSupport B hc h W D P c hn).piece.model) ∨
    (∃ g : B.curves.Primitive, SimpleTrace B g ∧ closedWordTrace B.surface w.val = B.curves.trace g) := by
  let c := wordCluster B hc h W D w
  have hm := wordClass_mem_cluster B hc h W D w
  rcases cluster_dichotomy B hc h W D c with hn | ⟨g, hg, hs⟩
  · refine Or.inl ⟨c, hn, ?_⟩
    rw [← closedWordClass_trace B.surface hc h B.curves W D w]
    exact (clusterSupport B hc h W D P c hn).contains _ hm
  · have he : closedWordClass B.surface hc h B.curves W D w = g := by
      rw [show clusterCurves B hc h W D c = {g} from hg, Finset.mem_singleton] at hm
      exact hm
    refine Or.inr ⟨g, hs, ?_⟩
    exact (closedWordClass_trace B.surface hc h B.curves W D w).symm.trans
      (congrArg B.curves.trace he)

end WP.V5.Local.WordClusters
