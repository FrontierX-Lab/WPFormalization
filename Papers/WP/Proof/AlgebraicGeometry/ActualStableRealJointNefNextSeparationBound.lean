import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextHandleBound

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem single_two_lower (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    3 * normalized P g [1] 0 ≤ 5 * normalized P g [2] 0 := by
  have h := sharp_difference P (g := g) [] 1 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  norm_num [normalizedChildren] at h
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  linarith [normalized_nonneg_nonempty P g [3] (by simp) 0 hc,
    normalized_nonneg_nonempty P g [2] (by simp) 0 hc]

theorem split_big (P : PsiTheory) {g h : ℕ} (hg : 2 ≤ g) (hh : 2 ≤ h) :
    normalized P g [1] 0 * normalized P h [0] 0 ≤
      112 / 125 * (normalized P g [2] 0 * normalized P h [0] 0 +
        normalized P g [1] 0 * normalized P h [1] 0 / 2) +
      72 / 125 * (normalized P g [2] 0 * normalized P h [1] 0) := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hu := normalized_nonneg_nonempty P h [0] (by simp) 0 hc
  have hv := normalized_nonneg_nonempty P g [1] (by simp) 0 hc
  have ht := normalized_nonneg_nonempty P g [2] (by simp) 0 hc
  linarith [mul_le_mul_of_nonneg_right (single_two_lower P hg) hu,
    mul_le_mul_of_nonneg_left (first_mark_ratio P hh) hv,
    mul_nonneg ht (normalized_nonneg_nonempty P h [1] (by simp) 0 hc),
    mul_le_mul_of_nonneg_left (first_mark_ratio P hh) ht, mul_nonneg hv hu]

theorem split_small (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    normalized P 1 [1] 0 * normalized P g [0] 0 +
      normalized P 1 [0] 0 * normalized P g [1] 0 ≤
      112 / 125 * (normalized P 1 [1] 0 * normalized P g [1] 0 +
        normalized P 1 [0] 0 * normalized P g [2] 0) +
      72 / 125 * (normalized P 1 [1] 0 * normalized P g [2] 0 +
        normalized P 1 [0] 0 * normalized P g [3] 0) + normalized P g [0] 0 / 20 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have h₁ : 1 / 5 ≤ normalized P 1 [0] 0 ∧ normalized P 1 [0] 0 ≤ 21 / 100 := by
    rw [(initial_amplitudes P 0 hc).2.2]
    have h := sharp_kernel_one
    simp [weight, WP.Analysis.theta_zero_closed 0 hc] at h
    constructor <;> linarith
  have hn (k : ℕ) := normalized_nonneg_nonempty P g [k] (by simp) 0 hc
  have ha := sharp_difference P (g := g) [] 1 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hb := sharp_difference P (g := g) [] 2 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hd := difference_ge_child P (by omega : 2 ≤ g) 3 (by omega)
  norm_num [normalizedChildren] at ha
  norm_num at hb hd
  rw [(initial_amplitudes P 0 hc).2.1]
  linarith [hn 0, hn 4, first_mark_ratio P (by omega : 2 ≤ g), low_shell P hg,
    mul_le_mul_of_nonneg_right h₁.2 (hn 1), mul_le_mul_of_nonneg_right h₁.1 (hn 2),
    mul_le_mul_of_nonneg_right h₁.1 (hn 3)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
