import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSeparationSum

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem four_shell (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g) :
    normalizedChildren P g 3 [] 0 ≤
      112 / 125 * normalizedChildren P g 4 [] 0 +
        72 / 125 * normalizedChildren P g 5 [] 0 := by
  have hs := splitDefect_sum P hg
  simp only [splitDefect, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hs
  have hh := handle_bound P (show 3 ≤ g - 1 by omega)
  have hp (a b : ℕ) : normalized P (g - 1) [a, b] 0 = normalized P (g - 1) [b, a] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  unfold normalizedChildren
  generalize g + 1 = G at hs ⊢
  norm_num [selected, Finset.sum_range_succ, show g ≠ 0 by omega,
    hp 0 1, hp 0 2, hp 0 3, hp 1 2]
  linarith

theorem two_child_terms (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (k : ℕ)
    (hk : k < 3 * g - 2) :
    normalizedChildren P g k [] 0 + 161 / 250 * normalizedChildren P g (k + 1) [] 0 ≤
      normalized P g [k] 0 - normalized P g [k + 1] 0 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  rw [normalized_adjacent_degree_difference P g k [] 0 hc
    (by simp [complexity]; omega) (by simp [dimension]; omega)]
  let F := fun l => weight 0 l * normalizedChildren P g (k + l) [] 0
  have hh (l) : 0 ≤ normalizedChildren P g (k + l) [] 0 :=
    normalizedChildren_nonneg_step P g _ [] (by simp [complexity]; omega) (by simp) 0 hc
  have hs : ∑ i ∈ Finset.range 2, F i ≤ ∑ i ∈ Finset.range (deficit g [k] + 1), F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (by simp [deficit, dimension]; omega)
    exact fun i _ _ => mul_nonneg (weight_nonneg 0 hc i) (hh i)
  apply le_trans _ hs
  have hw : weight 0 0 = 1 := by simp [weight, WP.Analysis.theta_zero_closed 0 hc]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    F, Nat.add_zero, hw, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right sharp_kernel_one.1 (hh 1))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
