import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassBound

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem mass_merge (P : PsiTheory) (g : ℕ) (d : List ℤ) :
    (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
      normInt P g (((2 : ℤ) + d[j]! - 1) :: d.eraseIdx j) 0) ≤
    normalizedChildren P g 2 d 0 := by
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

theorem mass_single (P : PsiTheory) (g u : ℕ) :
    Real.pi ^ 2 / 30 * ((2 * (u : ℝ) + 1) * normalized P g [u + 1] 0) ≤
      (3 * (g : ℝ) - 2 - u) * normalized P g [u] 0 := by
  by_cases hg : g = 0
  · subst g
    rw [normalized_unstable P 0 [u] 0 (by simp [Stable]),
      normalized_unstable P 0 [u + 1] 0 (by simp [Stable])]
    simp
  by_cases he : 3 * g < u + 2
  · rw [normalized_excess P g [u] 0 (by simp [dimension]; omega),
      normalized_excess P g [u + 1] 0 (by simp [dimension]; omega)]
    simp
  have hx : (deficit g [u] : ℝ) = 3 * (g : ℝ) - 2 - u := by
    have h : deficit g [u] + u + 2 = 3 * g := by simp [deficit, dimension]; omega
    have h' : (deficit g [u] : ℝ) + u + 2 = 3 * (g : ℝ) := by exact_mod_cast h
    linarith
  rw [← hx]
  by_cases ht : 3 * g = u + 2
  · rw [normalized_excess P g [u + 1] 0 (by simp [dimension]; omega),
      show deficit g [u] = 0 by simp [deficit, dimension]; omega]
    simp
  apply le_trans _ (first_mass_bound P g [u] (by simp [Stable]; omega)
    (by simp [dimension]; omega))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mass_merge P g _)
  norm_num [normInt, show 1 ≤ (2 : ℤ) + u by omega,
    show ((2 : ℤ) + u).toNat - 1 = u + 1 by omega]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
