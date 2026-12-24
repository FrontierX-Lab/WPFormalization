import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextLowShell
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWeak

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem difference_ge_child (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) (k : ℕ)
    (hk : k ≤ 3 * g - 2) :
    normalizedChildren P g k [] 0 ≤ normalized P g [k] 0 - normalized P g [k + 1] 0 := by
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  rw [normalized_adjacent_degree_difference P g k [] 0 hc
    (by simp [complexity]; omega) (by simp [dimension]; omega)]
  have h := Finset.single_le_sum
    (s := Finset.range (deficit g [k] + 1))
    (f := fun i => weight 0 i * normalizedChildren P g (k + i) [] 0)
    (fun i _ => mul_nonneg (weight_nonneg 0 hc i)
      (normalizedChildren_nonneg_step P g _ [] (by simp [complexity]; omega) (by simp) 0 hc))
    (Finset.mem_range.mpr (by omega : 0 < deficit g [k] + 1))
  have hw : weight 0 0 = 1 := by simp [weight, WP.Analysis.theta_zero_closed 0 hc]
  simpa only [hw, one_mul, List.map_nil, Nat.add_zero] using h

theorem low_three_bound (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    35 * (normalized P g [2] 0 * normalized P g [4] 0) ≤ 36 * normalized P g [3] 0 ^ 2 := by
  have hs := low_shell P hg
  have hp := difference_ge_child P (by omega : 2 ≤ g) 3 (by omega)
  have hd := difference_step P (g := g) [] 2 (by simp [complexity]; omega)
    (by simp [dimension]; omega)
  norm_num at hd hp
  have h : 5 * normalized P g [2] 0 ≤
      12 * normalized P g [3] 0 - 7 * normalized P g [4] 0 := by linarith
  have h₀ := normalized_nonneg_nonempty P g [4] (by simp) 0 ⟨le_rfl, y₀_pos.le⟩
  nlinarith only [mul_le_mul_of_nonneg_right h h₀,
    sq_nonneg (6 * normalized P g [3] 0 - 7 * normalized P g [4] 0)]

theorem low_three (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    mixedJ P g 2 * mixedJ P g 4 ≤ mixedJ P g 3 ^ 2 := by
  let m := 3 * g - 2 - 3
  have hm : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by unfold m; omega : 4 ≤ m)
  have hn := low_three_bound P hg
  have hh : 7 * ((m : ℝ) + 1) * (normalized P g [2] 0 * normalized P g [4] 0) ≤
      9 * (m : ℝ) * normalized P g [3] 0 ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ (m : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_right hm (sq_nonneg (normalized P g [3] 0))]
  apply weakWindowWeight P (by omega) (by omega : 1 ≤ 3) (by omega)
  rw [bracketB_eq_normalized_zero P g (3 - 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g (3 + 1) (by omega) (by omega),
    bracketB_eq_normalized_zero P g 3 (by omega) (by omega)]
  have h := mul_le_mul_of_nonneg_left hh (sq_nonneg ((4 : ℝ) ^ (3 * g - 2)))
  unfold m at h
  norm_num
  convert h using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
