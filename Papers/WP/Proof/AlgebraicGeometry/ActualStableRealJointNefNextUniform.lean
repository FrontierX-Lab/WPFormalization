import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextConvolution
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWeak
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCriterion

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

/-- All interior minors follow from local bounds on lower-complexity child sums. -/
theorem mixedJ_of_child_bounds (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (hd : DifferenceBounds (2 * ((3 * g - 2 : ℕ) : ℝ) + 1)
      (3 * g - 2) (childDifference P g))
    (k : ℕ) (hk : 1 ≤ k) (ht : k < 3 * g - 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  let j := 3 * g - 2 - (k + 1)
  have he : 3 * g - 2 = k + (j + 1) := by unfold j; omega
  have h := normalized_prefix_minors P hg hd j (by omega)
  rw [show 3 * g - 2 - j = k + 1 by omega,
    show 3 * g - 2 - (j + 2) = k - 1 by omega,
    show 3 * g - 2 - (j + 1) = k by omega] at h
  apply weakWindowWeight P hg hk ht
  rw [bracketB_eq_normalized_zero P g (k - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (k + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g k (by omega) (by omega),
    show 3 * g - 2 - k = j + 1 by omega]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ((4 : ℝ) ^ (3 * g - 2)))
  rw [he] at h' ⊢
  simp only [ratioWeight, Nat.cast_add, Nat.cast_one] at h' ⊢
  convert h' using 1 <;> ring

/-- Return to the unmodified one-point nef interface. -/
theorem original_of_child_bounds
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (hd : ∀ g : ℕ, 3 ≤ g → DifferenceBounds (2 * ((3 * g - 2 : ℕ) : ℝ) + 1)
      (3 * g - 2) (childDifference topologicalPsiTheory g)) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  apply OnePoint.original_iff.mpr
  refine ⟨R, ?_⟩
  intro g k hg hk ht
  exact mixedJ_of_child_bounds topologicalPsiTheory (by omega) (hd g hg) k hk (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
