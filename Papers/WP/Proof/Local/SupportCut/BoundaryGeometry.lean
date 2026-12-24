import Papers.WP.Proof.Local.SupportCut.BoundaryIndex

/-! The deduplicated boundary images are a TRUE simple/disjoint cut of the
same PSL quotient. Its physical cut set is exactly the source support frontier.
No such identity is assumed as an extra interface field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
variable {B : BorderedGeometry.{u,v}} (Q : IntrinsicPiece B)
  (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)

theorem boundaryClass_simple (i : Fin (boundaryClasses Q).card) :
    SimpleTrace B (boundaryClass Q i) := by
  obtain ⟨j, hj⟩ := boundaryClass_exists_slot Q i
  exact hj ▸ Q.boundary_simple j

include hc in
theorem boundaryAxes_simple (i : Fin (boundaryClasses Q).card) :
    Set.InjOn (fun t : ℝ => projection (sourceGroup B.surface h) ((boundaryAxes Q h i).axis t))
      (Ico 0 (boundaryAxes Q h i).period) := by
  intro s hs t ht he
  apply boundaryClass_simple Q i hs ht
  apply (sourceRead B.surface hc h).injective
  change sourceRead B.surface hc h
      (B.surface.project ((B.curves.representative (boundaryClass Q i)).axis s)) =
    sourceRead B.surface hc h
      (B.surface.project ((B.curves.representative (boundaryClass Q i)).axis t))
  change projection (sourceGroup B.surface h) ((B.curves.representative (boundaryClass Q i)).axis s) =
    projection (sourceGroup B.surface h) ((B.curves.representative (boundaryClass Q i)).axis t) at he
  simpa only [sourceRead_project] using he

include hc in
theorem boundaryAxes_disjoint (BD : IntrinsicBoundaryData B Q)
    (i j : Fin (boundaryClasses Q).card) (hij : i ≠ j) :
    Disjoint (pslAxisTrace (sourceGroup B.surface h) (boundaryAxes Q h i))
      (pslAxisTrace (sourceGroup B.surface h) (boundaryAxes Q h j)) := by
  obtain ⟨a, ha⟩ := boundaryClass_exists_slot Q i
  obtain ⟨b, hb⟩ := boundaryClass_exists_slot Q j
  have hne : Q.primitiveProjection (Q.boundary.curve a) ≠
      Q.primitiveProjection (Q.boundary.curve b) := by
    rw [ha, hb]
    exact (boundaryClass_injective Q).ne hij
  have hd := BD.disjoint a b hne
  rw [ha, hb] at hd
  change Disjoint (pslAxisTrace (sourceGroup B.surface h)
    (sourceCurveAxis B.surface B.curves h (boundaryClass Q i)))
    (pslAxisTrace (sourceGroup B.surface h)
    (sourceCurveAxis B.surface B.curves h (boundaryClass Q j)))
  rw [← sourceRead_trace B.surface hc h B.curves (boundaryClass Q i),
    ← sourceRead_trace B.surface hc h B.curves (boundaryClass Q j)]
  exact (Set.disjoint_image_iff (sourceRead B.surface hc h).injective).2 hd

include hc in
theorem boundaryAxes_isSimpleCut (BD : IntrinsicBoundaryData B Q) :
    IsSimpleCut (sourceGroup B.surface h) (boundaryAxes Q h) :=
  ⟨boundaryAxes_simple Q hc h, boundaryAxes_disjoint Q hc h BD⟩

theorem source_boundary_union :
    (⋃ i : Fin (boundaryClasses Q).card, B.curves.trace (boundaryClass Q i)) =
      ⋃ j : Fin Q.model.boundaries, B.curves.trace (Q.primitiveProjection (Q.boundary.curve j)) := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := boundaryClass_exists_slot Q i
    exact ⟨j, hj.symm ▸ hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := boundarySlot_exists_class Q j
    exact ⟨i, hi.symm ▸ hj⟩

theorem boundaryCut_eq_read_frontier (RG : IntrinsicRegionData B Q) :
    downstairsCut (sourceGroup B.surface h) (boundaryAxes Q h) =
      sourceRead B.surface hc h '' frontier (Q.point '' intrinsicInterior Q.model) := by
  change (⋃ i, pslAxisTrace (sourceGroup B.surface h)
    (sourceCurveAxis B.surface B.curves h (boundaryClass Q i))) = _
  simp_rw [← sourceRead_trace B.surface hc h B.curves]
  rw [← Set.image_iUnion, source_boundary_union Q, ← RG.frontier_image]

end WP.V5.Local.SupportCut
