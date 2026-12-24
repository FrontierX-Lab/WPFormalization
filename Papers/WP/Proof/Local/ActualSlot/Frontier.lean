import Papers.WP.Proof.External.ShortIntrinsicRegionGeometry

/-! A genuine same-image boundary incidence argument. It uses actual trace
intersection and pairwise disjoint original cut classes, not a numerical
boundary count, a completion field, or an arbitrary slot classification. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Local.ActualSlot
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry

/-- If all cut classes are actual boundary classes of one physical open
subsurface and the latter is this cut component, every cut edge is incident
there. The class labels must be the SAME disjoint actual catalogue. -/
theorem boundary_edge_surjective
    {B : BorderedGeometry.{u,v}} (Q C : IntrinsicPiece B)
    (RQ : IntrinsicRegionData B Q) (RC : IntrinsicRegionData B C)
    (hImage : Q.point '' intrinsicInterior Q.model=C.point '' intrinsicInterior C.model)
    {r : ℕ} (curves : Fin r → B.curves.Primitive)
    (hd : ∀ e f, e ≠ f → Disjoint (B.curves.trace (curves e)) (B.curves.trace (curves f)))
    (hCover : ∀ e, ∃ j : Fin Q.model.boundaries,
      Q.primitiveProjection (Q.boundary.curve j)=curves e)
    (edge : Fin C.model.boundaries → Fin r)
    (hEdge : ∀ j, C.primitiveProjection (C.boundary.curve j)=curves (edge j)) :
    Function.Surjective edge := by
  intro e
  obtain ⟨j,hj⟩ := hCover e
  let p := B.surface.project ((B.curves.representative (curves e)).axis 0)
  have hp : p ∈ B.curves.trace (curves e) := ⟨_,⟨0,rfl⟩,rfl⟩
  have hpQ : p ∈ frontier (Q.point '' intrinsicInterior Q.model) := by
    rw [RQ.frontier_image]
    exact mem_iUnion.mpr ⟨j,hj.symm ▸ hp⟩
  rw [hImage,RC.frontier_image] at hpQ
  obtain ⟨i,hi⟩ := mem_iUnion.mp hpQ
  rw [hEdge] at hi
  refine ⟨i,?_⟩
  by_contra he
  exact Set.disjoint_left.mp (hd (edge i) e he) hi hp

end WP.V5.Local.ActualSlot
