import Papers.WP.Proof.Local.OverlapRoots.ReferenceRoot

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.OverlapRoots
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- An ACTUAL physical containment gives confinement to the closed larger
lift containing the same reference point. No group containment, new full
support premise, or distance/diameter bound is supplied. -/
theorem actual_cluster_tuple_root_confined_to_enclosing_lift
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) {j : ℕ} (a : Fin j → PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h (shortBasedWords a) D)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D SP s))
    (V : Set B.surface.Point) (hSub : filledInterior B hc h (shortBasedWords a) D SP s ⊆ V)
    (x : ℍ) (R : ℝ) (hR : 0 ≤ R) (hWindow : ∀ i, dist x (a i • x) ≤ R) :
    infDist x (closure (connectedComponentIn (B.surface.project ⁻¹' V)
      (referencePoint B hc h (shortBasedWords a) D SP s))) ≤ R/2 := by
  have hMono : closure (referenceLift B hc h (shortBasedWords a) D SP s) ⊆
      closure (connectedComponentIn (B.surface.project ⁻¹' V)
        (referencePoint B hc h (shortBasedWords a) D SP s)) :=
    closure_mono (connectedComponentIn_mono _ (preimage_mono hSub))
  exact (infDist_le_infDist_of_subset hMono
    ⟨_,subset_closure (mem_connectedComponentIn
      (referencePoint_mem B hc h (shortBasedWords a) D SP s))⟩).trans
    (actual_cluster_tuple_root_confined_to_own_lift B hc h l a D SP s ha x R hR hWindow)

end WP.V5.Stage1.OverlapRoots
