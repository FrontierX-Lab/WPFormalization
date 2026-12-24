import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowOriginal

/-! The two-point rows decrease along either marking. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem one_mark_raise (P : PsiTheory) (g u : ℕ) :
    normalized P g [u + 1] 0 ≤ normalized P g [u] 0 := by
  by_cases hg : g = 0
  · subst g
    rw [normalized_unstable P 0 [u] 0 (by simp [Stable]),
      normalized_unstable P 0 [u + 1] 0 (by simp [Stable])]
  exact normalized_cons_raise_le P g u [] (by simp [Stable]; omega) 0 ⟨le_rfl, y₀_pos.le⟩

theorem pair_raise (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (u v : ℕ) :
    markedPair P g (u + 1) v ≤ markedPair P g u v ∧
    markedPair P g u (v + 1) ≤ markedPair P g u v := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hs : Stable (g - 1) 2 := by unfold Stable; omega
  unfold markedPair
  constructor
  · exact add_le_add (normalized_cons_raise_le P _ u [v] hs 0 hc)
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (one_mark_raise P j u)
        (normalized_nonneg_nonempty P (g - j) [v] (by simp) 0 hc))
  have he (r s : ℕ) : normalized P (g - 1) [r,s] 0 = normalized P (g - 1) [s,r] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  rw [he u (v + 1), he u v]
  exact add_le_add (normalized_cons_raise_le P _ v [u] hs 0 hc)
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (one_mark_raise P (g - j) v)
      (normalized_nonneg_nonempty P j [u] (by simp) 0 hc))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
