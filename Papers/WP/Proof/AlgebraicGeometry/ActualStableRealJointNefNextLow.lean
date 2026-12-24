import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKernelRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPositive

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem low_child (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (m : ℕ) (hm : m + 1 ≤ 3 * g - 2) (hl : 3 * g - 2 ≤ m + 2) :
    childDifference P g (m + 1) ≤ childDifference P g m := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hz : normalizedChildren P g (3 * g - 2 - (m + 1)) [] 0 = 0 := by
    have ht : 3 * g - 2 - (m + 1) - 1 = 0 := by omega
    simp [normalizedChildren, ht]
  unfold childDifference
  rw [Finset.sum_range_succ', Nat.add_zero (3 * g - 2 - (m + 1)), hz, mul_zero, add_zero]
  apply Finset.sum_le_sum
  intro l _
  rw [show 3 * g - 2 - (m + 1) + (l + 1) = 3 * g - 2 - m + l by omega]
  exact mul_le_mul_of_nonneg_right (weight_step_zero l)
    (normalizedChildren_nonneg_step P g _ []
      (by simp only [complexity, List.length_nil]; omega) (by simp) 0 hc)

theorem low_normalized (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 2) :
    normalized P g [k - 1] 0 * normalized P g [k + 1] 0 ≤ normalized P g [k] 0 ^ 2 := by
  have h := low_child P hg (3 * g - 2 - k) (by omega) (by omega)
  rw [childDifference_eq P hg _ (by omega), childDifference_eq P hg _ (by omega),
    show 3 * g - 2 - (3 * g - 2 - k + 1) = k - 1 by omega,
    show 3 * g - 2 - (3 * g - 2 - k) = k by omega,
    Nat.sub_add_cancel hk] at h
  have hp := normalized_nonneg_nonempty P g [k + 1] (by simp) 0 ⟨le_rfl, y₀_pos.le⟩
  nlinarith only [sq_nonneg (normalized P g [k] 0 - normalized P g [k + 1] 0),
    mul_le_mul_of_nonneg_right h hp]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
