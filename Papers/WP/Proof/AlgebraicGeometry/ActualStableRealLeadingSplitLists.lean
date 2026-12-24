import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingConnectedLists

/-! In a separating cut the two children use complementary lists of boundary slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n r}

namespace Star

variable (B : BoundaryList S i L) (P : Star S.g i D)
variable {v : Fin D.components}

open BoundaryList
variable {D : MulticurveCutData S.n 2} (P : Star S.g i D)
variable (h : Outer (S := S) D i) (he : P.far 0 ≠ P.far 1)

def mask (j : ℕ) : Bool := decide (j ∈ P.leftSlots B)

def leftList : Listing B P (P.far 0) := by
  apply P.arrange B (v := P.far 0) (P.outer 0) [0]
    ((entries L).filter fun j => P.mask B j.val) (by simp) ((nodup L).filter _)
  · intro e
    fin_cases e
    · exact iff_of_true (by simp) rfl
    exact iff_of_false (by decide) he.symm
  intro t
  simp [mem_entries,mask,P.left_mem]

def rightList : Listing B P (P.far 1) := by
  apply P.arrange B (v := P.far 1) (P.outer 1) [1]
    ((entries L).filter fun j => !P.mask B j.val) (by simp) ((nodup L).filter _)
  · intro e
    fin_cases e
    · exact iff_of_false (by decide) he
    exact iff_of_true (by simp) rfl
  intro t
  rw [P.at_second he]
  simp [mem_entries,mask,P.left_mem,h (B.get t).val,(B.get t).property]

theorem left_weights (x : PositiveLengths 2) :
    (P.leftList B he).slots.map (weight B x) = x.val 0 :: choose (P.mask B) L := by
  rw [leftList,arrange_weights,B.selected (P.mask B)]
  rfl

theorem right_weights (x : PositiveLengths 2) :
    (P.rightList B h he).slots.map (weight B x) =
      x.val 1 :: choose (fun j => !P.mask B j) L := by
  rw [rightList,arrange_weights,B.selected (fun j => !P.mask B j)]
  rfl

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
