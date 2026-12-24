import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourShell

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem low_four_bound (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g) :
    21 * (normalized P g [3] 0 * normalized P g [5] 0) < 22 * normalized P g [4] 0 ^ 2 := by
  have hs := four_shell P hg
  have hp := two_child_terms P (by omega : 2 ≤ g) 4 (by omega)
  have hd := sharp_difference P (g := g) [] 3 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  norm_num at hd hp
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hw := normalizedChildren_nonneg_step P g 5 [] (by simp [complexity]; omega)
    (by simp) 0 hc
  have h : 1000 * normalized P g [3] 0 ≤
      2541 * normalized P g [4] 0 - 1541 * normalized P g [5] 0 := by linarith
  have h₀ := normalized_nonneg_nonempty P g [5] (by simp) 0 hc
  have ht := normalized_pos_valid_nonempty P g [4] (by simp)
    (by simp [Stable]; omega) (by simp [dimension]; omega) 0 hc
  linarith only [mul_le_mul_of_nonneg_right h h₀, sq_pos_of_pos ht,
    sq_nonneg (2541 * normalized P g [4] 0 - 3082 * normalized P g [5] 0)]

theorem low_four (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    mixedJ P g 3 * mixedJ P g 5 < mixedJ P g 4 ^ 2 := by
  rcases eq_or_lt_of_le hg with he|he
  · subst g
    exact genus_three_last P
  let m := 3 * g - 2 - 4
  have hm : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by unfold m; omega : 6 ≤ m)
  have hn := low_four_bound P he
  have hh : 9 * ((m : ℝ) + 1) * (normalized P g [3] 0 * normalized P g [5] 0) <
      11 * (m : ℝ) * normalized P g [4] 0 ^ 2 := by
    linarith only [mul_lt_mul_of_pos_left hn (show 0 < (m : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_right hm (sq_nonneg (normalized P g [4] 0))]
  apply OnePoint.windowWeight P (by omega) (by omega : 1 ≤ 4) (by omega)
  rw [bracketB_eq_normalized_zero P g (4 - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (4 + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g 4 (by omega) (by omega)]
  have h := mul_lt_mul_of_pos_left hh (by positivity : 0 < ((4 : ℝ) ^ (3 * g - 2)) ^ 2)
  unfold m at h
  norm_num
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
