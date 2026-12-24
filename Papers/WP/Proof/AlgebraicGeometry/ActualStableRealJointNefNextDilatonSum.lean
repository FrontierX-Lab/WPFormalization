import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDilatonTerms

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis

theorem sharp_difference (P : PsiTheory) {g : ℕ} (d : List ℕ) (p : ℕ)
    (hh : 2 ≤ complexity g (d.length + 1))
    (hd : p + 1 + d.sum ≤ dimension g (d.length + 1)) :
    normalized P g (p :: d) 0 - normalized P g ((p + 1) :: d) 0 ≤
      normalizedChildren P g p (d.map Int.ofNat) 0 +
        129 / 200 * (normalized P g ((p + 1) :: d) 0 - normalized P g ((p + 2) :: d) 0) := by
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
      (mul_le_mul_of_nonneg_right sharp_kernel_one.2 (weight_nonneg 0 hc _)))
    (normalizedChildren_nonneg_step P g _ _ (by simpa using hh)
      (by intro a ha; obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact Int.natCast_nonneg i)
      0 hc)


theorem dilaton_sum_bound (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    3 * (complexity g 1 : ℝ) * normalized P g [0] 0 ≤
      normalized P g [1, 0] 0 - 127 / 200 * normalized P g [2, 0] 0 := by
  let f := fun j => absoluteDilaton j * normalized P g [j + 1, 0] 0
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hf (j) : 0 ≤ f j := mul_nonneg (absoluteDilaton_antitone j).1
    (normalized_nonneg_nonempty P g _ (by simp) 0 hc)
  have hdep (j) : normalized P g [j + 1, 0] 0 ≤ normalized P g [j, 0] 0 :=
    normalized_cons_raise_le P g j [0] (by simp [Stable]; omega) 0 hc
  have hm (j) : f (j + 1) ≤ f j :=
    mul_le_mul (absoluteDilaton_antitone j).2 (hdep (j + 1))
      (normalized_nonneg_nonempty P g _ (by simp) 0 hc) (absoluteDilaton_antitone j).1
  have h := shifted_dilaton P g 1 (by unfold Stable; omega) 0 ⟨le_rfl, y₀_pos⟩
  rw [Finset.sum_range_succ'] at h
  simp only [show ∀ i : ℕ, 1 ≤ i + 1 from by omega, ite_true,
    show ¬1 ≤ (0 : ℕ) by omega, ite_false, add_zero, List.replicate_succ, List.replicate_zero,
    dilaton_zero_eq, mul_assoc] at h
  let m := dimension g 2 - 3
  have he : dimension g 2 = m + 1 + 1 + 1 := by unfold m dimension; omega
  change (complexity g 1 : ℝ) * normalized P g [0] 0 =
    ∑ j ∈ Finset.range (dimension g 2), (-1 : ℝ) ^ j * f j at h
  rw [he, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at h
  have hneg : (∑ j ∈ Finset.range m, (-1 : ℝ) ^ (j + 1 + 1 + 1) * f (j + 1 + 1 + 1)) ≤ 0 := by
    have hh := (alternating_range f hf hm m 3).1
    have heq (j) : (-1 : ℝ) ^ (j + 1 + 1 + 1) * f (j + 1 + 1 + 1) =
        -((-1 : ℝ) ^ j * f (3 + j)) := by
      rw [show j + 1 + 1 + 1 = 3 + j by omega, pow_add]
      ring
    simp only [heq, Finset.sum_neg_distrib]
    exact neg_nonpos.mpr hh
  have hle : (complexity g 1 : ℝ) * normalized P g [0] 0 ≤ f 0 - f 1 + f 2 := by
    rw [h]
    norm_num
    linarith
  norm_num [f, absoluteDilaton, Nat.factorial,
    show oddFactorial 1 = 3 by decide, show oddFactorial 2 = 15 by decide,
    show oddFactorial 3 = 105 by decide] at hle
  have hl : 127 / 200 ≤ Real.pi ^ 2 / 10 - (Real.pi ^ 2 / 2) ^ 2 / 70 := by
    have hp : 493 / 100 ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_d4]
    have hq : Real.pi ^ 2 / 2 ≤ 5 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  linarith only [hle, mul_le_mul_of_nonneg_left (hdep 2) (sq_nonneg (Real.pi ^ 2 / 2)),
    mul_le_mul_of_nonneg_right hl (normalized_nonneg_nonempty P g [2, 0] (by simp) 0 hc)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
