import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideSolve

/-! Passing from the four additional measured pairings to the original genus-four tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant WP.Analysis.DifferentialPolynomials

theorem test_of_error (h : Quartic.FromFive) (m : ℤ) (d : List ℤ)
    (hd : ∀ i ∈ (m+1) :: d, 2 ≤ i)
    (he : defect topologicalPsiTheory 4 (0 :: (m+1) :: d) = 0) :
    Quartic.test m d := by
  let P := topologicalPsiTheory
  have hl : Lower P 4 := fun j hj => congrFun
    (Cubic.psi_through_three P ((Cubic.agreement_iff_pivot P).mpr (four_four h))
      (g := j) (by omega))
  unfold Quartic.test
  dsimp only
  rw [sub_eq_zero.mp he,lower_boundary P 4 (by decide) hl]
  exact numerical_boundary P 4 (by decide) _ hd

private theorem lower_three (P : PsiTheory) (a b c : ℤ) :
    defect P 4 [0,a,b,c] =
      defect P 4 [a-1,b,c] + defect P 4 [a,b-1,c] + defect P 4 [a,b,c-1] := by
  rw [defect,geometricPsi_string 4 _ (by simp [Stable]),P.string 4 _ (by simp [Stable])]
  norm_num [defect,Finset.sum_range_succ]
  ring

private theorem one (P : PsiTheory) (a b : ℤ) (h : defect P 4 [a, b] = 0) :
    defect P 4 [a,b,1] = 0 := by
  rw [defect_perm P 4 [a,b,1] [1,a,b]
    (List.perm_append_comm (l₁ := [a, b]) (l₂ := [1])),
    defect,
    geometricPsi_dilaton 4 _ (by simp [Stable]),P.dilaton 4 _ (by simp [Stable]),
    sub_eq_zero.mp h,sub_self]

theorem recover_wide (h : Quartic.FromFive) :
    Quartic.test 7 [3,2] ∧ Quartic.test 6 [4,2] ∧ Quartic.test 6 [3,3] ∧
    Quartic.test 5 [4,3] := by
  let P := topologicalPsiTheory
  have a : defect P 4 [8,3] = 0 := (Tower.from_five_iff.mp h).2
  have b : defect P 4 [8,2,2] = 0 := (Tower.primitive P 4 le_rfl).symm.trans a
  have c := one P 8 3 a
  have d := one P 7 4 (seven_four h)
  have e : defect P 4 [7,3,2] = 0 := seven_three_two h
  have f : defect P 4 [7,2,3] = 0 := (defect_perm P 4 _ [7,3,2] (by decide)).trans e
  have i : defect P 4 [6,4,2] = 0 := six_four_two h
  have j : defect P 4 [6,3,3] = 0 := six_three_three h
  have k : defect P 4 [5,4,3] = 0 := five_four_three h
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply test_of_error h _ _ (by norm_num)
    rw [lower_three]
    norm_num [show topologicalPsiTheory = P from rfl,b,c,d,e,f,i,j,k]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
