import Papers.WP.Proof.Local.CarrierMinimality.Competitor
import Papers.WP.Proof.Local.CarrierWords.Catalog

/-! A nonannular connected actual trace cluster cannot use an isolated
simple boundary class. No support-minimality/carrying conclusion is a field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierMinimality
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.SupportCut WP.V5.Local.CutSimplicity WP.V5.Local.CarrierWords
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
  (Z : IntrinsicPiece B) (RG : IntrinsicRegionData B Z) (BD : IntrinsicBoundaryData B Z)
  (hCover : ∀ q ∈ catalog B hc h W D, (B.curves.trace q ⊆ Z.point '' intrinsicInterior Z.model) ∨
    ∃ j : Fin Z.model.boundaries, q = Z.primitiveProjection (Z.boundary.curve j))
include RG BD hCover

theorem boundary_catalog_class_isolated (q : B.curves.Primitive) (j : Fin Z.model.boundaries)
    (hq : q = Z.primitiveProjection (Z.boundary.curve j)) (d : B.curves.Primitive)
    (hd : d ∈ catalog B hc h W D) (hdq : d ≠ q) : Disjoint (B.curves.trace q) (B.curves.trace d) := by
  rcases hCover d hd with hInt | ⟨k,hk⟩
  · have hqFr : B.curves.trace q ⊆ frontier (Z.point '' intrinsicInterior Z.model) := by
      rw [hq]
      exact boundary_trace_subset_frontier B Z RG j
    exact (disjoint_frontier_iff_isOpen.mpr Z.image_open).mono hqFr hInt
  · rw [hq,hk]
    exact BD.disjoint j k (fun he => hdq (hk.trans (he.symm.trans hq.symm)))

theorem nonannular_cluster_all_interior (c : Cluster B hc h W D) (hn : Nonannular B hc h W D c) :
    ∀ q ∈ clusterCurves B hc h W D c, B.curves.trace q ⊆ Z.point '' intrinsicInterior Z.model := by
  intro q hq
  have hqCat := cluster_class_mem_catalog B hc h W D c q hq
  rcases hCover q hqCat with hInt | ⟨j,hj⟩
  · exact hInt
  · exfalso
    obtain ⟨i,hi,hiEq⟩ := Finset.mem_image.mp hq
    have hci := (WP.FiniteIntersectionClusters.mem_members _ _ _).mp hi
    have hSingle : WP.FiniteIntersectionClusters.members
        (WP.Critical.ShortConfiguration.traceFamily B (catalogCurve B hc h W D)) c = {i} := by
      rw [← hci]
      apply (WP.FiniteIntersectionClusters.members_cluster_eq_singleton_iff _ i).2
      intro k hki
      change Disjoint (B.curves.trace (catalogCurve B hc h W D i)) (B.curves.trace (catalogCurve B hc h W D k))
      rw [hiEq]
      apply boundary_catalog_class_isolated B hc h W D Z RG BD hCover q j hj
      · exact ((catalog B hc h W D).equivFin.symm k).property
      · intro he
        exact hki (catalogCurve_injective B hc h W D (he.trans hiEq.symm))
    have hCluster : clusterCurves B hc h W D c = {q} := by
      change (WP.FiniteIntersectionClusters.members _ c).image (catalogCurve B hc h W D) = {q}
      rw [hSingle,Finset.image_singleton,hiEq]
    have hAnn : Annular B hc h W D c := ⟨q,hCluster,hj.symm ▸ Z.boundary_simple j⟩
    exact cluster_dichotomy_disjoint B hc h W D c ⟨hn,hAnn⟩

end WP.V5.Local.CarrierMinimality
