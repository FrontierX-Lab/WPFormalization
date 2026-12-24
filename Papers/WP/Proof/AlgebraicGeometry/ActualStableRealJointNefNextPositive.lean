import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextConvolution
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKernel

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem childDifference_pos (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (m : ℕ)
    (hm : m ≤ 3 * g - 2) : 0 < childDifference P g m := by
  have h₀ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos⟩
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have htop : 0 < childDifference P g 0 := by
    rw [childDifference_eq P hg 0 (by omega),
      normalized_excess P g [3 * g - 2 - 0 + 1] 0
        (by simp only [dimension, List.length_singleton, List.sum_singleton]; omega),
      sub_zero]
    exact normalized_pos_valid_nonempty P g _ (by simp)
      (by simp only [Stable, List.length_singleton]; omega)
      (by simp only [dimension, List.length_singleton, List.sum_singleton]; omega) 0 hc
  have hprod : 0 < weight 0 0 * normalizedChildren P g (3 * g - 2) [] 0 := by
    simpa only [childDifference, zero_add, Finset.sum_range_one,
      Nat.sub_zero, Nat.add_zero] using htop
  have hp := pos_of_mul_pos_right hprod (weight_nonneg 0 hc 0)
  apply Finset.sum_pos'
  · intro l _
    exact mul_nonneg (weight_nonneg 0 hc l)
      (normalizedChildren_nonneg_step P g _ []
        (by simp only [complexity, List.length_nil]; omega) (by simp) 0 hc)
  refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
  rw [Nat.sub_add_cancel hm]
  exact mul_pos (weight_pos_interior 0 h₀ m) hp

/-- Strict decrease of the actual one-point normalized row, including the two low degrees. -/
theorem normalized_onepoint_strict (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (k : ℕ)
    (hk : k ≤ 3 * g - 2) : normalized P g [k + 1] 0 < normalized P g [k] 0 := by
  have hl : 3 * g - 2 - k ≤ 3 * g - 2 := by omega
  have h := childDifference_pos P hg _ hl
  rw [childDifference_eq P hg _ hl, Nat.sub_sub_self hk] at h
  exact sub_pos.mp h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
