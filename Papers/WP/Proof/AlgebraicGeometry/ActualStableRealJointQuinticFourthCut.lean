import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineActual

/-! The separating terms of the genus-five test with three twos. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

private theorem component (j : ℕ) (_hj : j < 5) (I : Finset ℕ) :
    geometricPsi j (List.replicate 2 0 ++ selected [11, 2, 2, 2] I) =
      P.psi j (List.replicate 2 0 ++ selected [11, 2, 2, 2] I) := by
  by_cases hj' : j ≤ 2
  · rw [Cutting.psi_through_two P hj']
  by_cases h : selected [11, 2, 2, 2] I = [11, 2]
  · rw [h]
    exact narrow_agree P j _ ((narrow_twos 11 1 (.inr (by decide))).zeros 2)
  apply sub_eq_zero.mp
  apply defect_vanish P
  refine Or.inr (.inr ?_)
  by_cases a : 0 ∈ I <;> by_cases b : 1 ∈ I <;> by_cases c : 2 ∈ I <;>
    by_cases d : 3 ∈ I <;>
    simp [selected,show List.range 4 = [0,1,2,3] by decide,a,b,c,d] at h ⊢ <;> omega

private theorem extra_boundary :
    boundary geometricPsi 5 [11, 2, 2, 2] - boundary P.psi 5 [11, 2, 2, 2] =
      defect P 4 [0, 0, 0, 0, 11, 2, 2, 2] / 12 := by
  have he : ∀ j ∈ Finset.Ioo 0 5,
      cut geometricPsi 5 [11, 2, 2, 2] j = cut P.psi 5 [11, 2, 2, 2] j := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [component P _ hj.2 I,component P (5-j) (by omega)]
  rw [boundary,boundary,Finset.sum_congr rfl he,add_sub_add_right_eq_sub,← sub_div]
  rfl

theorem extra_test (h : Quartic.FromFive) :
    13 * defect P 5 [0, 11, 2, 2, 2] - defect P 4 [0, 0, 0, 0, 11, 2, 2, 2] / 12 = 0 := by
  have a := h 5 10 [2,2,2] (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
  have b := numerical_boundary P 5 (by decide) [11,2,2,2] (by norm_num)
  norm_num at a b
  rw [defect,mul_sub,a,b,extra_boundary,sub_self]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
