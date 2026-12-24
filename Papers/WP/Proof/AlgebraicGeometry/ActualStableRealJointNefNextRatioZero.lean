import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKernelRatio

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis

theorem kernel_one : 3 / 2 ≤ theta 0 1 ∧ weight 0 1 ≤ 13 / 20 := by
  have h₀ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos⟩
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hX : (iteratedDeriv 2 X 0).re = -1 := by
    rw [iteratedDeriv_X_zero_re 2 (by norm_num)]
    norm_num
  simp only [weight, theta_one 0 h₀, Complex.ofReal_zero, hX, a_zero, r_zero_parameter,
    one_ne_zero, ite_false, Nat.sub_self, theta_zero_closed 0 hc]
  constructor <;> nlinarith [Real.pi_lt_d4, Real.pi_gt_three]

theorem difference_step (P : PsiTheory) {g : ℕ} (d : List ℕ) (p : ℕ)
    (hh : 2 ≤ complexity g (d.length + 1))
    (hd : p + 1 + d.sum ≤ dimension g (d.length + 1)) :
    normalized P g (p :: d) 0 - normalized P g ((p + 1) :: d) 0 ≤
      normalizedChildren P g p (d.map Int.ofNat) 0 +
        13 / 20 * (normalized P g ((p + 1) :: d) 0 - normalized P g ((p + 2) :: d) 0) := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have he : deficit g (p :: d) = deficit g ((p + 1) :: d) + 1 := by
    simp only [deficit, List.length_cons, List.sum_cons]
    omega
  rw [normalized_adjacent_degree_difference P g p d 0 hc hh (by simp only [List.sum_cons]; omega),
    normalized_adjacent_degree_difference P g (p + 1) d 0 hc hh (by simpa using hd), he,
    Finset.sum_range_succ']
  have hw : weight 0 0 = 1 := by simp [weight, theta_zero_closed 0 hc]
  simp only [hw, Nat.add_zero, one_mul, Finset.mul_sum]
  rw [add_comm _ (normalizedChildren _ _ _ _ _)]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro l _
  rw [← mul_assoc, show p + (l + 1) = p + 1 + l by omega]
  exact mul_le_mul_of_nonneg_right
    ((weight_ratio 0 ⟨le_rfl, y₀_pos⟩ l).trans
      (mul_le_mul_of_nonneg_right kernel_one.2 (weight_nonneg 0 hc _)))
    (normalizedChildren_nonneg_step P g _ _ (by simpa using hh)
      (by intro a ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact Int.natCast_nonneg i)
      0 hc)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
