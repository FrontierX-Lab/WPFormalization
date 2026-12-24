import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextShellAverage

/-! Lower bounds for the two factors of the weighted slope. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem raw_slope_floor (P : PsiTheory) {g i t : ℕ} (hg : 4 ≤ g)
    (hd : t + 3 + i = 3 * g - 2) (ht : 3 ≤ t) :
    2 / 5 * rawChild P g i ≤ rawChild P g (i + 1) ∧
    2 / 5 * (2 * (t : ℝ) + 5) * rawChild P g i ≤
        2 * ((i : ℝ) + 1) * rawChild P g (i + 1) := by
  have ha := raw_average P (g := g) (i := i) (by omega) hd
  have hx := (rawChild_pos P (g := g) (m := i) (by omega) (by omega)).le
  have hy := (rawChild_pos P (g := g) (m := i + 1) (by omega) (by omega)).le
  have hle : 2 / 5 * rawChild P g i ≤ rawChild P g (i + 1) := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (t : ℝ) + 2)).mp
    linarith only [ha, hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hx]
  refine ⟨hle,?_⟩
  by_cases he : 4 ≤ t
  · have hp : 2 / 5 * (2 * (t : ℝ) + 5) ≤ 2 * (Real.pi ^ 2 / 15 * t) := by
      have hp : 13 / 20 ≤ Real.pi ^ 2 / 15 := by nlinarith [Real.pi_gt_d4]
      linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg t),
        show (4 : ℝ) ≤ t by exact_mod_cast he]
    have h := raw_mass_lower P (g := g) (m := i) (by omega) hd
    linear_combination mul_le_mul_of_nonneg_right hp hx + 2 * h
  have his : 4 ≤ i := by omega
  have hi : (4 : ℝ) ≤ i := by exact_mod_cast his
  rw [show t = 3 by omega] at ha ⊢
  norm_num at ha ⊢
  linarith only [ha,hy,mul_le_mul_of_nonneg_right hi hy]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
