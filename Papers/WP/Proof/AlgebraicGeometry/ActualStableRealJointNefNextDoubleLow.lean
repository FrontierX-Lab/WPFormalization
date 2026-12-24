import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSingleLow

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem two_mark_lower (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    2 * normalized P g [0] 0 ≤ normalized P g [1, 0] 0 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hh : 2 ≤ complexity g (([0] : List ℕ).length + 1) := by simp [complexity]; omega
  obtain ⟨_, hw₁, hw₂⟩ := two_children_low P hg
  have h := normalized_positive_convolution P g 1 [0] 0 hh
    (by simp [dimension]; omega) hc
  let F := fun l => theta 0 l * normalizedChildren P g (1 + l) [0] 0
  have hsum : ∑ l ∈ Finset.range 2, F l ≤ normalized P g [1, 0] 0 := by
    rw [h]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by simp [deficit, dimension]; omega)
    intro l _ _
    exact mul_nonneg (by linarith [piTheta_ge_one 0 hc l])
      (normalizedChildren_nonneg_step P g _ _ (by simpa using hh) (by simp) 0 hc)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, F,
    WP.Analysis.theta_zero_closed 0 hc, one_mul, Nat.add_zero] at hsum
  rw [hw₁] at hsum
  have hpos := normalized_nonneg_nonempty P g [1] (by simp) 0 hc
  have hr := mul_le_mul kernel_one.1 hw₂ hpos (by linarith [kernel_one.1])
  linarith [first_mark_ratio P hg]

theorem two_mark_ratio (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    2 * normalized P g [0, 0] 0 ≤ 3 * normalized P g [1, 0] 0 := by
  have ha := difference_step P (g := g) [0] 0 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hb := difference_step P (g := g) [0] 1 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  obtain ⟨hw₀, hw₁, _⟩ := two_children_low P hg
  norm_num [hw₀, hw₁] at ha hb
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  linarith [normalized_nonneg_nonempty P g [3, 0] (by simp) 0 hc,
    normalized_nonneg_nonempty P g [1, 0] (by simp) 0 hc, two_mark_lower P hg]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
