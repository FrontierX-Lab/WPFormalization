import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.NodeAngles
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Exact original-versus-pruned edge decisions at every retained branch.
The removed descendant is never replaced by an extra red physical triangle. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible

theorem incomingNonobtuse_skeleton_crop (t : AngleTree) :
    incomingNonobtuse (skeleton (crop t)) ↔ incomingNonobtuse t := by
  cases t <;> rfl

theorem positiveHead_skeleton_crop (t : AngleTree) (ht : positiveHead t) :
    positiveHead (skeleton (crop t)) := by cases t <;> exact ht

theorem branch_positiveHead (a : ℝ) (t : AngleTree) (ht : positiveHead t) :
    positiveHead (skeleton (if cutAt a t then .blackLeaf t else crop t)) := by
  by_cases hc : cutAt a t
  · rw [ite_eq_left hc]; trivial
  · rw [ite_eq_right hc]; exact positiveHead_skeleton_crop t ht

theorem branch_cutAt_exact (a : ℝ) (t : AngleTree) :
    cutAt a (skeleton (if cutAt a t then .blackLeaf t else crop t)) ↔ cutAt a t := by
  by_cases hc : cutAt a t
  · rw [ite_eq_left hc]
    change (a≤Real.pi/2 ∧ True) ↔ _
    exact iff_of_true ⟨hc.1,trivial⟩ hc
  · rw [ite_eq_right hc]
    exact and_congr Iff.rfl (incomingNonobtuse_skeleton_crop t)

theorem crop_left_edge_cut_exact (ab : ℝ×ℝ) (l r : AngleTree)
    (hab : ab∈positiveAngleTriangle) (hl : positiveHead l) :
    cutAt ab.1 l ↔ CutPair (.inl (skeletonCell (crop (.node ab l r))))
      (headVertex (skeleton (crop (.node ab l r)))) 1
      (leftVertex ab (skeleton (if cutAt ab.1 l then .blackLeaf l else crop l))
        (skeleton (if cutAt ab.2 r then .blackLeaf r else crop r))) 0 := by
  exact (branch_cutAt_exact ab.1 l).symm.trans
    (crop_left_cut_actual ab _ _ hab (branch_positiveHead ab.1 l hl))

theorem crop_right_edge_cut_exact (ab : ℝ×ℝ) (l r : AngleTree)
    (hab : ab∈positiveAngleTriangle) (hr : positiveHead r) :
    cutAt ab.2 r ↔ CutPair (.inl (skeletonCell (crop (.node ab l r))))
      (headVertex (skeleton (crop (.node ab l r)))) 2
      (rightVertex ab (skeleton (if cutAt ab.1 l then .blackLeaf l else crop l))
        (skeleton (if cutAt ab.2 r then .blackLeaf r else crop r))) 0 := by
  exact (branch_cutAt_exact ab.2 r).symm.trans
    (crop_right_cut_actual ab _ _ hab (branch_positiveHead ab.2 r hr))

end WP.V5.Brownian.BC.ComponentCuts
