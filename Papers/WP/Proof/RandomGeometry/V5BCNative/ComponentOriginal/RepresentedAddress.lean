import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.NoEscape
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! A retained original address is represented by exactly the physical
skeleton nodes. This compares the SAME original paths; it introduces neither
a free extraction map nor an assumed original-component equality. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentOriginal
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts

def representedAddress (c : CroppedTree) (p : List Bool) : Prop :=
  ∃ i : NodeIndex (skeletonCell c).1, physicalNode c i ∧ nodeAddress (skeletonCell c).1 i=p

theorem not_representedAddress_black (t : AngleTree) (p : List Bool) :
    ¬representedAddress (.blackLeaf t) p := by
  rintro ⟨i,hi,he⟩
  exact hi

theorem representedAddress_cubic_left (ab : ℝ×ℝ) (l r : CroppedTree) (p : List Bool) :
    representedAddress (.cubic ab l r) (false::p) ↔ representedAddress l p := by
  constructor
  · rintro ⟨i,hi,he⟩
    rcases i with i | (i | i)
    · cases he
    · exact ⟨i,hi,(List.cons.inj he).2⟩
    · cases he
  · rintro ⟨i,hi,he⟩
    exact ⟨Sum.inr (Sum.inl i),hi,congrArg (List.cons false) he⟩

theorem representedAddress_cubic_right (ab : ℝ×ℝ) (l r : CroppedTree) (p : List Bool) :
    representedAddress (.cubic ab l r) (true::p) ↔ representedAddress r p := by
  constructor
  · rintro ⟨i,hi,he⟩
    rcases i with i | (i | i)
    · cases he
    · cases he
    · exact ⟨i,hi,(List.cons.inj he).2⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨Sum.inr (Sum.inr i),hi,congrArg (List.cons true) he⟩

theorem representedAddress_crop_iff (t : AngleTree) : ∀ i : NodeIndex (packAngleTree t).1,
    representedAddress (crop t) (nodeAddress (packAngleTree t).1 i) ↔ retainedOriginalNode t i := by
  induction t with
  | nil => intro i; exact iff_of_true ⟨(),trivial,rfl⟩ trivial
  | node ab l r hl hr =>
    intro i
    rcases i with i | (i | i)
    · exact iff_of_true ⟨Sum.inl (),trivial,rfl⟩ trivial
    · apply (representedAddress_cubic_left ab _ _ _).trans
      by_cases hc : cutAt ab.1 l
      · rw [ite_eq_left hc]
        exact iff_of_false (not_representedAddress_black l _) (by intro h; exact h.1 hc)
      · rw [ite_eq_right hc]
        exact (hl i).trans (and_iff_right hc).symm
    · apply (representedAddress_cubic_right ab _ _ _).trans
      by_cases hc : cutAt ab.2 r
      · rw [ite_eq_left hc]
        exact iff_of_false (not_representedAddress_black r _) (by intro h; exact h.1 hc)
      · rw [ite_eq_right hc]
        exact (hr i).trans (and_iff_right hc).symm

end WP.V5.Brownian.BC.ComponentOriginal
