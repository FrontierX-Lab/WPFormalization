import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindRoot

/-! Ordered separating returns with individual boundary labels on their prescribed side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n 2}

namespace Trinion

variable (B : BoundaryList S i L) (k : ↥(Finset.range (S.g + 1)))
    (A : ↥(Finset.range L.length).powerset)

def split_data : MulticurveCutData S.n 2 where
  components := 3
  genus := ![0,k.val,S.g-k.val]
  cuspVertex j := if h : j = i then 0 else
    if (B.get.symm ⟨j,h⟩).val ∈ A.val then 1 else 2
  edgeVertex a := if a.2 = 0 then 0 else a.1.succ

theorem split_kind :
    ∃ (P : Star S.g i (split_data B k A)),
      Star.Outer (S := S) (split_data B k A) i ∧ P.profile B = some (k,A) := by
  let D := split_data B k A
  have hr : D.cuspVertex i = (0 : Fin 3) := by simp [D,split_data]
  have hh : D.ConnectedWithin Finset.univ := by
    apply star_connected (S := S) (D := D) (0 : Fin 3) (fun _ => rfl)
    intro a
    change Fin 3 at a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr ⟨0,rfl⟩
    exact Or.inr ⟨1,rfl⟩
  let P : Star S.g i D :=
    { side := fun _ => 0
      near := fun _ => hr.symm
      outer := fun e => by rw [hr]; exact Fin.succ_ne_zero e
      zero := by rw [hr]; rfl
      connected := hh
      euler := by
        change (∑ a : Fin 3, (![0,k.val,S.g-k.val] : Fin 3 → ℕ) a) + 2 + 1 = S.g + 3
        rw [Fin.sum_univ_three]
        change 0 + k.val + (S.g-k.val) + 2 + 1 = S.g + 3
        have := Finset.mem_range.mp k.property
        omega }
  have hp : P.far 0 ≠ P.far 1 := (show (1 : Fin 3) ≠ 2 by decide)
  have hl : P.leftSlots B = A.val := by
    ext j
    by_cases hj : j ∈ Finset.range L.length
    · let a : Other L := ⟨j,hj⟩
      change a.val ∈ P.leftSlots B ↔ a.val ∈ A.val
      rw [P.left_mem B a]
      change (split_data B k A).cuspVertex (B.get a).val = (1 : Fin 3) ↔ _
      simp only [split_data,dite_eq_right (B.get a).property,Subtype.coe_eta,
        Equiv.symm_apply_apply]
      split
      · exact iff_of_true rfl (by assumption)
      exact iff_of_false (by decide) (by assumption)
    exact iff_of_false (fun h => hj (P.left_bound B h))
      (fun h => hj (Finset.mem_powerset.mp A.property h))
  refine ⟨P,?_,?_⟩
  · intro t
    by_cases ht : t = i
    · simp [ht]
    simp only [split_data,dite_eq_right ht]
    split <;> simp [ht]
  rw [Star.profile,dite_eq_right hp]
  exact congrArg some (Prod.ext (Subtype.ext rfl) (Subtype.ext hl))

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
