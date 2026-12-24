import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDoubleLow

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem low_split (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) (j : ℕ) :
    4 * (normalized P j [0] 0 * normalized P (g - j) [0] 0) ≤
      3 * (normalized P j [1] 0 * normalized P (g - j) [0] 0 +
        normalized P j [0] 0 * normalized P (g - j) [1] 0) := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hx := normalized_nonneg_nonempty P j [0] (by simp) 0 hc
  have hy := normalized_nonneg_nonempty P (g - j) [0] (by simp) 0 hc
  have h₀ := mul_nonneg hx hy
  rcases le_or_gt 2 j with hj|hj
  · linarith [mul_le_mul_of_nonneg_right (first_mark_ratio P hj) hy,
      mul_le_mul_of_nonneg_left (first_mark_ratio_all P (g - j)) hx]
  linarith [mul_le_mul_of_nonneg_right (first_mark_ratio_all P j) hy,
    mul_le_mul_of_nonneg_left (first_mark_ratio P (by omega : 2 ≤ g - j)) hx]

theorem low_shell (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    4 * normalizedChildren P g 2 [] 0 ≤ 3 * normalizedChildren P g 3 [] 0 := by
  have h := Finset.sum_le_sum (s := Finset.range (g + 1))
    (fun j _ => low_split P hg j)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  norm_num [Finset.sum_range_succ] at h
  have hs : normalized P (g - 1) [0, 1] 0 = normalized P (g - 1) [1, 0] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  have ht := two_mark_ratio P (by omega : 2 ≤ g - 1)
  norm_num [normalizedChildren, show g ≠ 0 by omega, selected, Finset.sum_range_succ, hs]
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
