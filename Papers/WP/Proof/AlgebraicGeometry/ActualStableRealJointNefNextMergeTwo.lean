import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem mass_merge_three (P : PsiTheory) (g : ℕ) (d : List ℤ) :
    (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
      normInt P g (((3 : ℤ) + d[j]! - 1) :: d.eraseIdx j) 0) ≤
    normalizedChildren P g 3 d 0 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  rw [normalizedChildren_as_normInt]
  apply le_add_of_le_of_nonneg (le_add_of_nonneg_right _) _
  · split_ifs
    · exact le_rfl
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      normInt_nonneg_profile P _ _ (by simp) 0 hc)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (normInt_nonneg_profile P _ _ (by simp) 0 hc)
        (normInt_nonneg_profile P _ _ (by simp) 0 hc))


theorem mass_single_two (P : PsiTheory) (g u : ℕ) :
    13 / 40 * ((2 * (u : ℝ) + 1) * normalized P g [u + 1] 0) +
    3 / 10 * ((2 * (u : ℝ) + 1) * normalized P g [u + 2] 0) ≤
      (3 * (g : ℝ) - 2 - u) * normalized P g [u] 0 := by
  by_cases hd : u + 4 ≤ 3 * g
  · have hx : (deficit g [u] : ℝ) = 3 * (g : ℝ) - 2 - u := by
      have h : deficit g [u] + u + 2 = 3 * g := by simp [deficit, dimension]; omega
      have h' : (deficit g [u] : ℝ) + u + 2 = 3 * (g : ℝ) := by exact_mod_cast h
      linarith
    rw [← hx]
    apply le_trans _ (two_mass_bound P g [u] (by simp [Stable]; omega)
      (by simp [dimension]; omega))
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans _ (mass_merge P g _)
      norm_num [normInt, show 1 ≤ (2 : ℤ) + u by omega,
        show ((2 : ℤ) + u).toNat - 1 = u + 1 by omega]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (mass_merge_three P g _)
    norm_num [normInt, show 1 ≤ (3 : ℤ) + u by omega,
      show ((3 : ℤ) + u).toNat - 1 = u + 2 by omega]
  rw [normalized_excess P g [u + 2] 0 (by simp [dimension]; omega), mul_zero, mul_zero,
    add_zero]
  apply le_trans _ (mass_single P g u)
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_d4])
    (mul_nonneg (by positivity) (normalized_nonneg_nonempty P _ _ (by simp) _
      ⟨le_rfl, y₀_pos.le⟩))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
