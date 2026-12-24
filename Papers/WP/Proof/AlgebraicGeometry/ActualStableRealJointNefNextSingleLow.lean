import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextRatioZero

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem first_mark_ratio (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    3 * normalized P g [0] 0 ≤ 4 * normalized P g [1] 0 := by
  have ha := difference_step P (g := g) [] 0 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hb := difference_step P (g := g) [] 1 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  norm_num [normalizedChildren] at ha hb
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  linarith [normalized_nonneg_nonempty P g [3] (by simp) 0 hc,
    normalized_nonneg_nonempty P g [1] (by simp) 0 hc]

theorem first_mark_ratio_all (P : PsiTheory) (g : ℕ) :
    3 * normalized P g [0] 0 ≤ 5 * normalized P g [1] 0 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  by_cases hg : 2 ≤ g
  · linarith [first_mark_ratio P hg, normalized_nonneg_nonempty P g [1] (by simp) 0 hc]
  interval_cases g
  · rw [normalized_unstable P 0 [0] 0 (by simp [Stable]),
      normalized_unstable P 0 [1] 0 (by simp [Stable])]
    norm_num
  rw [(initial_amplitudes P 0 hc).2.1, (initial_amplitudes P 0 hc).2.2]
  have h := kernel_one.2
  simp [weight, WP.Analysis.theta_zero_closed 0 hc] at h
  linarith

theorem two_children_low (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    normalizedChildren P g 0 [0] 0 = 0 ∧
    normalizedChildren P g 1 [0] 0 = normalized P g [0] 0 ∧
    normalized P g [1] 0 ≤ normalizedChildren P g 2 [0] 0 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  refine ⟨by norm_num [normalizedChildren], by norm_num [normalizedChildren], ?_⟩
  rw [normalizedChildren_as_normInt]
  apply le_add_of_le_of_nonneg
  · apply le_add_of_le_of_nonneg
    · norm_num [normInt]
    simp only [show g ≠ 0 by omega, ite_false]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      normInt_nonneg_profile P _ _ (by simp) 0 hc)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (normInt_nonneg_profile P _ _ (by simp) 0 hc)
        (normInt_nonneg_profile P _ _ (by simp) 0 hc))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
