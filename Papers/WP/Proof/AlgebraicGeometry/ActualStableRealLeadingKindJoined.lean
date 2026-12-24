import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindRoot

/-! Nonseparating return with a single outer component. -/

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

def joined_data (S : Fixed) (i : Fin S.n) : MulticurveCutData S.n 2 where
  components := 2
  genus := ![0,S.g-1]
  cuspVertex j := if j = i then 0 else 1
  edgeVertex a := a.2

theorem joined_kind (B : BoundaryList S i L) (hg : 2 ≤ S.g) :
    ∃ (P : Star S.g i (joined_data S i)),
      Star.Outer (S := S) (joined_data S i) i ∧ P.profile B = none := by
  let D := joined_data S i
  have hr : D.cuspVertex i = (0 : Fin 2) := by simp [D,joined_data]
  have hh : D.ConnectedWithin Finset.univ := by
    apply star_connected (S := S) (D := D) (0 : Fin 2) (fun _ => rfl)
    intro a
    change Fin 2 at a
    fin_cases a
    · exact Or.inl rfl
    exact Or.inr ⟨0,rfl⟩
  let P : Star S.g i D :=
    { side := fun _ => 0
      near := fun _ => hr.symm
      outer := fun _ => by rw [hr]; exact (show (1 : Fin 2) ≠ 0 by decide)
      zero := by rw [hr]; rfl
      connected := hh
      euler := by
        change (∑ a : Fin 2, (![0,S.g-1] : Fin 2 → ℕ) a) + 2 + 1 = S.g + 2
        simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
        omega }
  refine ⟨P,?_,?_⟩
  · intro t
    by_cases ht : t = i <;> simp [joined_data,ht]
  rw [Star.profile,dite_eq_left (show P.far 0 = P.far 1 from rfl)]

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
