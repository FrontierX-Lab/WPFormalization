import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDirectional
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointRemaining

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem strict_prefix (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (hd : DirectionalBounds (3 * g - 2) (childDifference P g))
    (j : ℕ) (hj : j + 1 < 3 * g - 2) :
    ratioWeight (2 * ((3 * g - 2 : ℕ) : ℝ) + 1) (j + 1) *
      normalized P g [3 * g - 2 - j] 0 *
      normalized P g [3 * g - 2 - (j + 2)] 0 <
    ratioWeight (2 * ((3 * g - 2 : ℕ) : ℝ) + 1) j *
      normalized P g [3 * g - 2 - (j + 1)] 0 ^ 2 := by
  refine directional_prefix (U := fun m => normalized P g [3 * g - 2 - m] 0)
    hd (childDifference_pos P hg) ?_ ?_ j hj
  · rw [childDifference_eq P hg 0 (by omega), normalized_excess P g [3 * g - 2 - 0 + 1] 0
      (by simp only [dimension, List.length_singleton, List.sum_singleton]; omega), sub_zero]
  intro m hm
  rw [childDifference_eq P hg (m + 1) hm,
    show 3 * g - 2 - (m + 1) + 1 = 3 * g - 2 - m by omega]
  ring

open WP.External WP.Analysis.DifferentialPolynomials

/-- All interior minors follow from local bounds on lower-complexity child sums. -/
theorem mixedJ_of_directional (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (hd : DirectionalBounds (3 * g - 2) (childDifference P g))
    (k : ℕ) (hk : 1 ≤ k) (ht : k < 3 * g - 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) < mixedJ P g k ^ 2 := by
  let j := 3 * g - 2 - (k + 1)
  have he : 3 * g - 2 = k + (j + 1) := by unfold j; omega
  have h := strict_prefix P hg hd j (by omega)
  rw [show 3 * g - 2 - j = k + 1 by omega,
    show 3 * g - 2 - (j + 2) = k - 1 by omega,
    show 3 * g - 2 - (j + 1) = k by omega] at h
  apply OnePoint.windowWeight P hg hk ht
  rw [bracketB_eq_normalized_zero P g (k - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (k + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g k (by omega) (by omega),
    show 3 * g - 2 - k = j + 1 by omega]
  have h' := mul_lt_mul_of_pos_left h (by positivity : 0 < ((4 : ℝ) ^ (3 * g - 2)) ^ 2)
  rw [he] at h' ⊢
  simp only [ratioWeight, Nat.cast_add, Nat.cast_one] at h' ⊢
  convert h' using 1 <;> ring

/-- Return to the unmodified one-point nef interface. -/
theorem original_of_directional
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (hd : ∀ g : ℕ, 3 ≤ g → DirectionalBounds (3 * g - 2) (childDifference topologicalPsiTheory g)) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  apply OnePoint.original_iff.mpr
  refine ⟨R, ?_⟩
  intro g k hg hk ht
  exact (mixedJ_of_directional topologicalPsiTheory (by omega) (hd g hg) k hk (by omega)).le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
