import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingListing

/-! Exterior and connected interior children carry the stated boundary length lists. -/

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

section Exit

variable {D : MulticurveCutData S.n 1} (P : Star S.g i D)
variable (j : Other L) (h : Paired (S := S) D i B j)

include j h in
def edgeList : Listing B P (P.far 0) := by
  apply P.arrange B (v := P.far 0) (P.outer 0) [0] ((entries L).erase j)
    (by simp) ((nodup L).erase _)
  · intro e
    rw [Subsingleton.elim e 0]
    simp
  intro t
  have he : (B.get t).val = (B.get j).val ↔ t = j :=
    Subtype.val_injective.eq_iff.trans B.get.injective.eq_iff
  rw [P.single_vertex (e := 0) (fun e => congrArg _ (Subsingleton.elim e 0))]
  simp [(nodup L).mem_erase_iff,mem_entries,h (B.get t).val,(B.get t).property,he]

theorem edge_weights (x : PositiveLengths 1) :
    (P.edgeList B j h).slots.map (weight B x) = x.val 0 :: L.eraseIdx j.val := by
  rw [edgeList,arrange_weights,BoundaryList.erase,← List.eraseIdx_map,B.data]
  rfl

end Exit

section Loop

variable {D : MulticurveCutData S.n 2} (P : Star S.g i D)
variable (h : Outer (S := S) D i) (he : P.far 0 = P.far 1)

include h he in
def joinedList : Listing B P (P.far 0) := by
  apply P.arrange B (v := P.far 0) (P.outer 0) [0,1] (entries L) (by decide) (nodup L)
  · intro e
    rw [P.at_one he]
    fin_cases e <;> simp
  intro t
  rw [P.single_vertex (P.at_one he)]
  simp [mem_entries,h (B.get t).val,(B.get t).property]

theorem joined_weights (x : PositiveLengths 2) :
    (P.joinedList B h he).slots.map (weight B x) = x.val 0 :: x.val 1 :: L := by
  rw [joinedList,arrange_weights,B.data]
  rfl

end Loop
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
