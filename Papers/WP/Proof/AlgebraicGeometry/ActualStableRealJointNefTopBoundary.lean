import Papers.WP.Proof.Coefficients.TopAnchorProof
import Papers.WP.Proof.External.IntersectionTheory

/-! Only the genus-one component survives in the top separating terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem one (i : ℕ) : P.psi i [1] = if i = 1 then 1 / 24 else 0 := by
  split
  · subst i
    exact P.base₁
  · apply P.vanish
    right
    right
    norm_num
    omega

theorem zero_two (i : ℕ) : P.psi i [0, 2] = if i = 1 then 1 / 24 else 0 := by
  split
  · subst i
    have h := P.string 1 [2] (by decide)
    norm_num [Finset.sum_range_succ, P.base₁] at h
    exact h
  · apply P.vanish
    right
    right
    norm_num
    omega

theorem one_sum (g n : ℕ) (hg : 1 ≤ g) :
    ∑ i ∈ Finset.range (g + 1), ((if i = 1 then (1 : ℝ) / 24 else 0) *
      P.psi (g - i) [0, (n : ℤ)]) = P.psi (g - 1) [0, (n : ℤ)] / 24 := by
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp only [ite_true]
    ring
  · intro i _ hi
    simp [hi]

theorem one_sum_rev (g n : ℕ) (hg : 1 ≤ g) :
    ∑ i ∈ Finset.range (g + 1), (P.psi i [0, (n : ℤ)] *
      (if g - i = 1 then (1 : ℝ) / 24 else 0)) = P.psi (g - 1) [0, (n : ℤ)] / 24 := by
  rw [Finset.sum_eq_single_of_mem (g - 1) (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (show g - (g - 1) = 1 by omega)]
    ring
  · intro i _ hi
    rw [ite_eq_right (show g - i ≠ 1 by omega), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
