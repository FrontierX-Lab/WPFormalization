import Papers.WP.Proof.Local.ClusterHulls.ClusterInteriors
import Papers.WP.Proof.Local.SupportCut.SupportEllipticity

/-! Actual nonannular word clusters avoid every nonannular supporting
boundary, including their own. Disjoint filled interiors are used as a
proved theorem, rather than a new interface premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterBoundaries
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterHulls WP.V5.Local.SupportCut WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

/-- Entire source word traces in a nonannular cluster avoid all supporting
frontiers, by openness and the already proved disjointness of filled interiors. -/
theorem wordTrace_avoids_all_support_frontiers (c : Cluster B hc h W D)
    (hn : Nonannular B hc h W D c) (w : axialWords W)
    (hw : Nonannular B hc h W D (wordCluster B hc h W D w)) :
    Disjoint (closedWordTrace B.surface w.val)
      (frontier ((clusterSupport B hc h W D P c hn).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P c hn).piece.model)) := by
  let d := wordCluster B hc h W D w
  have hcontains : closedWordTrace B.surface w.val ⊆
      (clusterSupport B hc h W D P d hw).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P d hw).piece.model := by
    rw [← closedWordClass_trace B.surface hc h B.curves W D w]
    exact (clusterSupport B hc h W D P d hw).contains _ (wordClass_mem_cluster B hc h W D w)
  by_cases hdc : d = c
  · have he : (⟨d, hw⟩ : {k : Cluster B hc h W D // Nonannular B hc h W D k}) = ⟨c, hn⟩ :=
      Subtype.ext hdc
    have hi := congrArg (fun e : {k : Cluster B hc h W D // Nonannular B hc h W D k} =>
      (clusterSupport B hc h W D P e.val e.property).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P e.val e.property).piece.model) he
    rw [hi] at hcontains
    exact (disjoint_frontier_iff_isOpen.mpr
      (clusterSupport B hc h W D P c hn).piece.image_open).symm.mono_left hcontains
  · have hdisj := cluster_support_interiors_disjoint B hc h W D P d c hw hn hdc
    exact (Disjoint.frontier_right
      (clusterSupport B hc h W D P d hw).piece.image_open hdisj).mono_left hcontains

/-- The same conclusion on the literal actual PSL quotient and cut, without
any extra choice of metric, source object, group or based tuple. -/
theorem wordTrace_avoids_each_support_cut (c : Cluster B hc h W D)
    (hn : Nonannular B hc h W D c) (w : axialWords W)
    (hw : Nonannular B hc h W D (wordCluster B hc h W D w)) :
    Disjoint (projection (sourceGroup B.surface h) '' axisSet w.val)
      (downstairsCut (sourceGroup B.surface h)
        (boundaryAxes (clusterSupport B hc h W D P c hn).piece h)) := by
  rw [← sourceRead_wordTrace B.surface hc h w.val,
    boundaryCut_eq_read_frontier (clusterSupport B hc h W D P c hn).piece hc h
      (clusterSupport B hc h W D P c hn).region]
  exact (Set.disjoint_image_iff (sourceRead B.surface hc h).injective).2
    (wordTrace_avoids_all_support_frontiers B hc h W D P c hn w hw)

end WP.V5.Local.ClusterBoundaries
