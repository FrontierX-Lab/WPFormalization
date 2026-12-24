import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! String and dilaton reduction of the two exceptional gluing tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Descendant Universal

private theorem string (P : PsiTheory) (g : ℕ) (_hg : 4 ≤ g) (L : List ℤ) :
    defect P g (0 :: L) =
      ∑ j ∈ Finset.range L.length, defect P g (L.set j (L[j]! - 1)) := by
  have hs : WP.Stable g L.length := by unfold WP.Stable; omega
  simp only [defect,geometricPsi_string g L hs,P.string g L hs,Finset.sum_sub_distrib]

theorem upper_pair (P : PsiTheory) (g : ℕ) (hg : 4 ≤ g)
    (h : defect P g [3 * (g : ℤ) - 4, 3] = defect P g [3 * (g : ℤ) - 4, 2, 2]) :
    defect P g [0, 3 * (g : ℤ) - 3, 3] = defect P g [3 * (g : ℤ) - 4, 3] ∧
    defect P g [0, 3 * (g : ℤ) - 3, 2, 2] = defect P g [3 * (g : ℤ) - 4, 3] := by
  let x := 3 * (g : ℤ) - 3
  have hx : x - 1 = 3 * (g : ℤ) - 4 := by unfold x; omega
  have ha := narrow_agree P g [x, 2] (narrow_twos x 1 (.inr le_rfl))
  have h₂ : defect P g [x, 2] = 0 := sub_eq_zero.mpr ha
  have h₃ : defect P g [x, 1, 2] = 0 := by
    rw [defect_perm P g _ [1, x, 2] (List.Perm.swap _ _ [2])]
    have hs : WP.Stable g [x, 2].length := by unfold WP.Stable; omega
    rw [defect,geometricPsi_dilaton g _ hs,P.dilaton g _ hs,ha,sub_self]
  have h₄ : defect P g [x, 2, 1] = 0 :=
    (defect_perm P g _ _ (List.Perm.cons x (List.Perm.swap _ _ []))).trans h₃
  rw [string P g hg [x, 3],string P g hg [x, 2, 2]]
  norm_num [Finset.sum_range_succ,h₂,h₃,h₄,hx,h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
