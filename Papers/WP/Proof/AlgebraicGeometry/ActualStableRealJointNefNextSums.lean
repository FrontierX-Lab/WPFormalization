import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopReduction

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem zero_three (i : ℕ) : P.psi i [0, 3] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem zero_two_two (i : ℕ) : P.psi i [0, 2, 2] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem bare_two (i : ℕ) : P.psi i [2] = 0 := by
  apply P.vanish
  right
  right
  norm_num
  omega

theorem only_one (g : ℕ) (hg : 1 ≤ g) (U : ℕ → ℝ) :
    ∑ i ∈ Finset.range (g + 1), ((if i = 1 then (1 : ℝ) / 24 else 0) * U (g - i)) =
      U (g - 1) / 24 := by
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp only [ite_true]
    ring
  · intro i _ hi
    simp [hi]

theorem last_one (g : ℕ) (hg : 1 ≤ g) (U : ℕ → ℝ) :
    ∑ i ∈ Finset.range (g + 1), (U i * (if g - i = 1 then (1 : ℝ) / 24 else 0)) =
      U (g - 1) / 24 := by
  rw [Finset.sum_eq_single_of_mem (g - 1) (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (show g - (g - 1) = 1 by omega)]
    ring
  · intro i _ hi
    rw [ite_eq_right (show g - i ≠ 1 by omega), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
