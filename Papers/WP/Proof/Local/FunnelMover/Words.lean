import Papers.WP.Proof.Local.FunnelMover.Axis
import Papers.WP.Proof.Local.CarrierWords.Tuple
import Papers.WP.Proof.Local.SupportConjugation.CoreGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CarrierWords WP.V5.Local.SupportConjugation
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking

/-- If all actual tuple elements preserve one exterior, EVERY actual axial
word in inverse-closed B∪B² has its axis on that same physical frontier wall.
No primitive/noncommuting or independent per-word conjugator is assumed. -/
theorem word_axes_frontier_of_preserved_exterior (C : Set UpperHalfPlane)
    (o : UpperHalfPlane) (ho : o ∈ interior C) (b : BoundaryWall C) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i • wallOutside C o ho b=wallOutside C o ho b)
    (w : PSL2) (hw : w ∈ shortBasedWords a) (hAx : IsAxial w) :
    axisSet w ⊆ frontier C := by
  have hG : tupleGeneratedGroup a≤MulAction.stabilizer PSL2 (wallOutside C o ho b) :=
    tupleGeneratedGroup_le a _ ha
  have hFix : w • wallOutside C o ho b=wallOutside C o ho b := hG (shortBasedWords_mem_generated a w hw)
  have hLine := wall_preserved_of_exterior_preserved C o ho b w hFix
  have he : axisSet w=b.val := by
    rw [←(wallFrame_spec C o ho b).1] at hLine ⊢
    exact axisSet_eq_preserved_line w hAx (wallFrame C o ho b) hLine
  rw [he]
  exact b.property.choose_spec.2

theorem wordGraph_boundary_of_preserved_exterior (S : QuotientSurface.{u})
    (o : UpperHalfPlane) (ho : o ∈ interior S.domain) (b : BoundaryWall S.domain) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i • wallOutside S.domain o ho b=wallOutside S.domain o ho b) :
    wordGraph S a ⊆ S.project '' frontier S.domain := by
  intro p hp
  obtain ⟨w,hp⟩ := mem_iUnion.mp hp
  obtain ⟨z,hz,rfl⟩ := hp
  exact ⟨z,word_axes_frontier_of_preserved_exterior S.domain o ho b a ha w.val
    (Finset.mem_filter.mp w.property).1 (Finset.mem_filter.mp w.property).2 hz,rfl⟩

end WP.V5.Local.FunnelMover
