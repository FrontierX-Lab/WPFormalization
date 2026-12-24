import Papers.WP.Proof.Local.CutSimplicity.Classical

/-! The cross-support boundary disjointness is proved from the ordinary
local crossing lemma and the already proved disjoint filled interiors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CutSimplicity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterHulls WP.V5.Local.ClusterBoundaries
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry

variable (B : BorderedGeometry.{u,v})

theorem boundary_trace_subset_frontier (Q : IntrinsicPiece B) (RG : IntrinsicRegionData B Q)
    (j : Fin Q.model.boundaries) :
    B.curves.trace (Q.primitiveProjection (Q.boundary.curve j)) ⊆
      frontier (Q.point '' intrinsicInterior Q.model) := by
  rw [RG.frontier_image]
  intro x hx
  exact mem_iUnion.mpr ⟨j, hx⟩

/-- Distinct geometric boundary classes of two genuinely disjoint open
pieces are disjoint. No disjoint-boundary conclusion is an input field. -/
theorem disjoint_piece_boundaries (hc : B.surface.domain = univ)
    (Q T : IntrinsicPiece B) (RQ : IntrinsicRegionData B Q) (RT : IntrinsicRegionData B T)
    (hQT : Disjoint (Q.point '' intrinsicInterior Q.model) (T.point '' intrinsicInterior T.model))
    (i : Fin Q.model.boundaries) (j : Fin T.model.boundaries)
    (hne : Q.primitiveProjection (Q.boundary.curve i) ≠ T.primitiveProjection (T.boundary.curve j)) :
    Disjoint (B.curves.trace (Q.primitiveProjection (Q.boundary.curve i)))
      (B.curves.trace (T.primitiveProjection (T.boundary.curve j))) := by
  rw [Set.disjoint_left]
  intro p hpQ hpT
  obtain ⟨x, hxT, hxQ⟩ := Classical.ambient_boundary_crossing B hc Q RQ
    (T.primitiveProjection (T.boundary.curve j)) i hne.symm ⟨p, hpT, hpQ⟩
  exact Set.disjoint_left.mp (Disjoint.frontier_right Q.image_open hQT) hxQ
    (boundary_trace_subset_frontier B T RT j hxT)

/-- A foreign geodesic avoiding the open side cannot cross a distinct
boundary class. This is the proved contrapositive of ordinary local crossing. -/
theorem boundary_disjoint_foreign (hc : B.surface.domain = univ)
    (Q : IntrinsicPiece B) (RQ : IntrinsicRegionData B Q) (γ : B.curves.Primitive)
    (havoid : Disjoint (B.curves.trace γ) (Q.point '' intrinsicInterior Q.model))
    (j : Fin Q.model.boundaries) (hne : γ ≠ Q.primitiveProjection (Q.boundary.curve j)) :
    Disjoint (B.curves.trace γ) (B.curves.trace (Q.primitiveProjection (Q.boundary.curve j))) := by
  rw [Set.disjoint_left]
  intro p hp hpb
  obtain ⟨x, hx, hxQ⟩ := Classical.ambient_boundary_crossing B hc Q RQ γ j hne ⟨p, hp, hpb⟩
  exact Set.disjoint_left.mp havoid hx hxQ

variable (hc : B.surface.domain = univ) (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem supportSlot_traces_disjoint (t u : SupportSlot B hc h W D P)
    (hne : supportSlotCurve B hc h W D P t ≠ supportSlotCurve B hc h W D P u) :
    Disjoint (B.curves.trace (supportSlotCurve B hc h W D P t))
      (B.curves.trace (supportSlotCurve B hc h W D P u)) := by
  obtain ⟨c, i⟩ := t
  obtain ⟨d, j⟩ := u
  by_cases hcd : c = d
  · cases hcd
    exact (clusterSupport B hc h W D P c.val c.property).boundary.disjoint i j hne
  · have hv : c.val ≠ d.val := fun he => hcd (Subtype.ext he)
    exact disjoint_piece_boundaries B hc
      (clusterSupport B hc h W D P c.val c.property).piece
      (clusterSupport B hc h W D P d.val d.property).piece
      (clusterSupport B hc h W D P c.val c.property).region
      (clusterSupport B hc h W D P d.val d.property).region
      (cluster_support_interiors_disjoint B hc h W D P c.val d.val c.property d.property hv)
      i j hne

theorem allBoundaryClasses_disjoint (γ δ : B.curves.Primitive)
    (hγ : γ ∈ allBoundaryClasses B hc h W D P) (hδ : δ ∈ allBoundaryClasses B hc h W D P)
    (hne : γ ≠ δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hγ
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hδ
  have htu : supportSlotCurve B hc h W D P t ≠ supportSlotCurve B hc h W D P u := by
    intro he
    exact hne (ht.symm.trans (he.trans hu))
  rw [← ht, ← hu]
  exact supportSlot_traces_disjoint B hc h W D P t u htu

end WP.V5.Local.CutSimplicity
