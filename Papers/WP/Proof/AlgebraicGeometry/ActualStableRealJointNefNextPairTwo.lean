import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMergeTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem mass_double_two (P : PsiTheory) (g u v : ℕ) (hg : 1 ≤ g)
    (hd : u + v + 2 ≤ 3 * g - 1) :
    13 / 40 * ((2 * (u : ℝ) + 1) * normalized P g [u + 1, v] 0 +
      (2 * (v : ℝ) + 1) * normalized P g [u, v + 1] 0) +
    3 / 10 * ((2 * (u : ℝ) + 1) * normalized P g [u + 2, v] 0 +
      (2 * (v : ℝ) + 1) * normalized P g [u, v + 2] 0) ≤
      (3 * (g : ℝ) - 1 - (u + v)) * normalized P g [u, v] 0 := by
  have hx : (deficit g [u, v] : ℝ) = 3 * (g : ℝ) - 1 - (u + v) := by
    have h : deficit g [u, v] + (u + v) + 1 = 3 * g := by simp [deficit, dimension]; omega
    have h' : (deficit g [u, v] : ℝ) + (u + v) + 1 = 3 * (g : ℝ) := by exact_mod_cast h
    linarith
  rw [← hx]
  apply le_trans _ (two_mass_bound P g [u, v] (by simp [Stable]; omega)
    (by simp [dimension]; omega))
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (mass_merge P g _)
    have hv : normalized P g [v + 1, u] 0 = normalized P g [u, v + 1] 0 :=
      normalized_perm P _ (List.Perm.swap _ _ []) _
    norm_num [normInt, Finset.sum_range_succ, hv,
      show 1 ≤ (2 : ℤ) + u by omega, show 1 ≤ (2 : ℤ) + v by omega,
      show ((2 : ℤ) + u).toNat - 1 = u + 1 by omega,
      show ((2 : ℤ) + v).toNat - 1 = v + 1 by omega]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mass_merge_three P g _)
  have hv : normalized P g [v + 2, u] 0 = normalized P g [u, v + 2] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  norm_num [normInt, Finset.sum_range_succ, hv,
    show 1 ≤ (3 : ℤ) + u by omega, show 1 ≤ (3 : ℤ) + v by omega,
    show ((3 : ℤ) + u).toNat - 1 = u + 2 by omega,
    show ((3 : ℤ) + v).toNat - 1 = v + 2 by omega]

theorem mass_pair_two (P : PsiTheory) (g u v : ℕ) (hg : 2 ≤ g) (hd : u + v + 2 ≤ 3 * g - 4) :
    13 / 40 * ((2 * (u : ℝ) + 1) * markedPair P g (u + 1) v +
      (2 * (v : ℝ) + 1) * markedPair P g u (v + 1)) +
    3 / 10 * ((2 * (u : ℝ) + 1) * markedPair P g (u + 2) v +
      (2 * (v : ℝ) + 1) * markedPair P g u (v + 2)) ≤
      (3 * (g : ℝ) - 4 - (u + v)) * markedPair P g u v := by
  have hh := mass_double_two P (g - 1) u v (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one] at hh
  have he : 3 * ((g : ℝ) - 1) - 1 = 3 * (g : ℝ) - 4 := by ring
  rw [he] at hh
  let X := fun j u v => normalized P j [u] 0 * normalized P (g - j) [v] 0
  have h (j : ℕ) (hj : j ∈ Finset.range (g + 1)) :
      13 / 40 * ((2 * (u : ℝ) + 1) * X j (u + 1) v + (2 * (v : ℝ) + 1) * X j u (v + 1)) +
      3 / 10 * ((2 * (u : ℝ) + 1) * X j (u + 2) v + (2 * (v : ℝ) + 1) * X j u (v + 2)) ≤
        (3 * (g : ℝ) - 4 - (u + v)) * X j u v := by
    unfold X
    have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h₁ := mul_le_mul_of_nonneg_right (mass_single_two P j u)
      (normalized_nonneg_nonempty P (g - j) [v] (by simp) 0 hc)
    have h₂ := mul_le_mul_of_nonneg_left (mass_single_two P (g - j) v)
      (normalized_nonneg_nonempty P j [u] (by simp) 0 hc)
    rw [Nat.cast_sub h] at h₂
    linear_combination h₁ + h₂
  have hr := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hr
  unfold markedPair
  unfold X at hr
  linear_combination hh + hr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
