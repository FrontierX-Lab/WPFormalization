import Papers.WP.Proof.Local.WordClusters.WordCoverage
import Papers.WP.Proof.Local.ClusterHulls.ForeignTraces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterHulls
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

/-- Distinct actual nonannular word clusters have disjoint filled interiors.
The ordinary deferred inputs do not mention words or supporting pieces. -/
theorem cluster_support_interiors_disjoint (c d : Cluster B hc h W D)
    (hn : Nonannular B hc h W D c) (hm : Nonannular B hc h W D d) (hcd : c ≠ d) :
    Disjoint ((clusterSupport B hc h W D P c hn).piece.point ''
      intrinsicInterior (clusterSupport B hc h W D P c hn).piece.model)
      ((clusterSupport B hc h W D P d hm).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P d hm).piece.model) := by
  exact supporting_interiors_disjoint B hc _ _
    (clusterSupport B hc h W D P c hn) (clusterSupport B hc h W D P d hm)
    (cluster_graphs_disjoint B hc h W D c d hcd)

/-- Every primitive trace in another actual cluster avoids this filled
interior, including simple singleton clusters. -/
theorem foreign_cluster_trace_avoids_support (c d : Cluster B hc h W D)
    (hn : Nonannular B hc h W D c) (hcd : d ≠ c)
    (γ : B.curves.Primitive) (hγ : γ ∈ clusterCurves B hc h W D d) :
    Disjoint (B.curves.trace γ) ((clusterSupport B hc h W D P c hn).piece.point ''
      intrinsicInterior (clusterSupport B hc h W D P c hn).piece.model) := by
  apply foreign_trace_avoids_support B hc _ (clusterSupport B hc h W D P c hn) γ
  exact (cluster_graphs_disjoint B hc h W D d c hcd).mono_left
    (Set.subset_biUnion_of_mem hγ)

/-- This statement retains the actual based word and its actual catalog
cluster. It makes no individual-conjugacy-to-common-coset inference. -/
theorem foreign_word_avoids_support (c : Cluster B hc h W D)
    (hn : Nonannular B hc h W D c) (w : axialWords W)
    (hcd : wordCluster B hc h W D w ≠ c) :
    Disjoint (closedWordTrace B.surface w.val)
      ((clusterSupport B hc h W D P c hn).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P c hn).piece.model) := by
  rw [← closedWordClass_trace B.surface hc h B.curves W D w]
  exact foreign_cluster_trace_avoids_support B hc h W D P c _ hn hcd _
    (wordClass_mem_cluster B hc h W D w)

end WP.V5.Local.ClusterHulls
