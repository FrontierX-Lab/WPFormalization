import Papers.WP.Proof.Local.CutSimplicity.BoundaryPairs

/-! The remaining pair types in the actual full candidate cut. Annular-
annular disjointness is an actual graph-cluster theorem. Boundary-annular
disjointness uses ordinary local crossing and proved filled-side avoidance. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CutSimplicity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem annular_avoids_support (γ : B.curves.Primitive) (hγ : γ ∈ annularClasses B hc h W D)
    (c : SupportCluster B hc h W D) :
    Disjoint (B.curves.trace γ)
      ((clusterSupport B hc h W D P c.val c.property).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P c.val c.property).piece.model) := by
  obtain ⟨d, hd, hs⟩ := (Finset.mem_filter.mp hγ).2
  have hdc : d ≠ c.val := by
    intro he
    apply cluster_dichotomy_disjoint B hc h W D c.val
    exact ⟨c.property, he ▸ (show Annular B hc h W D d from ⟨γ, hd, hs⟩)⟩
  apply foreign_cluster_trace_avoids_support B hc h W D P c.val d c.property hdc γ
  rw [hd]
  simp

theorem annular_boundaryClasses_disjoint (γ δ : B.curves.Primitive)
    (hγ : γ ∈ annularClasses B hc h W D) (hδ : δ ∈ allBoundaryClasses B hc h W D P)
    (hne : γ ≠ δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨⟨c, j⟩, _, ht⟩ := Finset.mem_image.mp hδ
  have hlocal := boundary_disjoint_foreign B hc
    (clusterSupport B hc h W D P c.val c.property).piece
    (clusterSupport B hc h W D P c.val c.property).region γ
    (annular_avoids_support B hc h W D P γ hγ c) j
    (fun he => hne (he.trans ht))
  change Disjoint (B.curves.trace γ) (B.curves.trace (supportSlotCurve B hc h W D P ⟨c, j⟩)) at hlocal
  rwa [ht] at hlocal

/-- This part uses no boundary-crossing or filling-classical input. -/
theorem annularClasses_disjoint (γ δ : B.curves.Primitive)
    (hγ : γ ∈ annularClasses B hc h W D) (hδ : δ ∈ annularClasses B hc h W D)
    (hne : γ ≠ δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨c, hcγ, hsγ⟩ := (Finset.mem_filter.mp hγ).2
  obtain ⟨d, hdδ, hsδ⟩ := (Finset.mem_filter.mp hδ).2
  have hcd : c ≠ d := by
    intro he
    apply hne
    apply Finset.singleton_injective
    exact hcγ.symm.trans ((congrArg (clusterCurves B hc h W D) he).trans hdδ)
  simpa [hcγ, hdδ, carrier] using cluster_graphs_disjoint B hc h W D c d hcd

end WP.V5.Local.CutSimplicity
