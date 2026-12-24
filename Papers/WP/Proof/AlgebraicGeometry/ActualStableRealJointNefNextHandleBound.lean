import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDilatonSum

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- The excess in the handle estimate also pays for the two genus-one summands. -/
theorem handle_bound (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    normalized P g [1, 0] 0 + normalized P g [0] 0 / 20 ≤
      112 / 125 * (normalized P g [2, 0] 0 + normalized P g [1, 1] 0 / 2) +
      72 / 125 * (normalized P g [3, 0] 0 + normalized P g [2, 1] 0) := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hd := dilaton_sum_bound P (by omega : 2 ≤ g)
  have hu := normalized_nonneg_nonempty P g [0] (by simp) 0 hc
  have hm := mul_le_mul_of_nonneg_right
    (show (5 : ℝ) ≤ complexity g 1 by exact_mod_cast (by unfold complexity; omega :
      5 ≤ complexity g 1)) hu
  have hv : normalized P g [1] 0 ≤ normalized P g [0] 0 :=
    normalized_cons_raise_le P g 0 [] (by simp [Stable]; omega) 0 hc
  have hr := normalized_nonneg_nonempty P g [3, 0] (by simp) 0 hc
  have ht := normalized_nonneg_nonempty P g [3, 1] (by simp) 0 hc
  have ha := sharp_difference P (g := g) [0] 1 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hb := sharp_difference P (g := g) [1] 0 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hh := sharp_difference P (g := g) [1] 1 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  have hs : normalized P g [0, 1] 0 = normalized P g [1, 0] 0 :=
    normalized_perm P _ (List.Perm.swap _ _ []) _
  norm_num [normalizedChildren, hs] at ha hb hh
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
