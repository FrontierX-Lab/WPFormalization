import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSeparationBound

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

def splitDefect (P : PsiTheory) (g h : ℕ) : ℝ :=
  normalized P g [1] 0 * normalized P h [0] 0 + normalized P g [0] 0 * normalized P h [1] 0 -
    112 / 125 * (normalized P g [2] 0 * normalized P h [0] 0 +
      normalized P g [1] 0 * normalized P h [1] 0 + normalized P g [0] 0 * normalized P h [2] 0) -
    72 / 125 * (normalized P g [3] 0 * normalized P h [0] 0 +
      normalized P g [2] 0 * normalized P h [1] 0 +
      normalized P g [1] 0 * normalized P h [2] 0 + normalized P g [0] 0 * normalized P h [3] 0)

theorem splitDefect_symm (P : PsiTheory) (g h : ℕ) : splitDefect P g h = splitDefect P h g := by
  unfold splitDefect
  ring

theorem splitDefect_small (P : PsiTheory) {g : ℕ} (hg : 3 ≤ g) :
    splitDefect P 1 g ≤ normalized P g [0] 0 / 20 := by
  have hv (k : ℕ) (hk : 2 ≤ k) : normalized P 1 [k] 0 = 0 :=
    normalized_excess P 1 _ 0 (by simp [dimension]; omega)
  unfold splitDefect
  rw [hv 2 (by omega), hv 3 (by omega)]
  linarith [split_small P hg]

theorem splitDefect_big (P : PsiTheory) {g h : ℕ} (hg : 2 ≤ g) (hh : 2 ≤ h) :
    splitDefect P g h ≤ 0 := by
  have hp (j k : ℕ) :=
    normalized_nonneg_nonempty P j [k] (by simp) 0 ⟨le_rfl, y₀_pos.le⟩
  unfold splitDefect
  linarith [split_big P hg hh, split_big P hh hg,
    mul_nonneg (hp g 3) (hp h 0), mul_nonneg (hp g 0) (hp h 3)]

theorem splitDefect_sum (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g) :
    ∑ j ∈ Finset.range (g + 1), splitDefect P j (g - j) ≤
      2 * (normalized P (g - 1) [0] 0 / 20) := by
  have hzero (h) : splitDefect P 0 h = 0 := by
    have hz (k : ℕ) := normalized_unstable P 0 [k] 0 (by simp [Stable])
    simp [splitDefect, hz]
  let t := normalized P (g - 1) [0] 0 / 20
  have he (j) (hj : j ∈ Finset.range (g + 1)) : splitDefect P j (g - j) ≤
      (if j = 1 then t else 0) + (if j = g - 1 then t else 0) := by
    have h := Finset.mem_range.mp hj
    split_ifs with h₁ h₂ h₂
    · omega
    · subst j
      rw [add_zero]
      exact splitDefect_small P (by omega)
    · subst j
      rw [zero_add, show g - (g - 1) = 1 by omega, splitDefect_symm]
      exact splitDefect_small P (by omega)
    rw [add_zero]
    by_cases ha : j = 0
    · rw [ha, hzero]
    by_cases hb : g - j = 0
    · rw [hb, splitDefect_symm, hzero]
    exact splitDefect_big P (by omega) (by omega)
  have hs := Finset.sum_le_sum he
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega : 1 < g + 1)),
    ite_eq_left (Finset.mem_range.mpr (by omega : g - 1 < g + 1))] at hs
  rw [two_mul]
  exact hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
