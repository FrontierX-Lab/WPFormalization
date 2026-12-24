import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossBase

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem crossU_prev {g n : ℕ} (hg : 30 ≤ g) (hn : g - 3 ≤ n) :
    5 * (g : ℝ) ^ 2 * crossU n ≤ crossU (n + 1) := by
  rw [crossU_succ (by omega)]
  refine mul_le_mul_of_nonneg_right ?_ (crossU_pos n).le
  have hp : 30 ≤ (g : ℝ) := by exact_mod_cast hg
  have hq : (g : ℝ) ≤ n + 3 := by exact_mod_cast (show g ≤ n + 3 by omega)
  have h₁ : 5 * (g : ℝ) ≤ 6 * n + (-1 : ℝ) := by linarith
  have h₂ : 5 * (g : ℝ) ≤ 6 * n + 1 := by linarith
  have h₃ : (5 : ℝ) ≤ 6 - 3 / (n + 1) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  have h := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by linarith)) h₃
    (by norm_num) (mul_nonneg (by linarith) (by linarith))
  unfold crossStep
  linarith [sq_nonneg (g : ℝ)]

theorem crossU_last {g : ℕ} (hg : 30 ≤ g) :
    8 * (g : ℝ) ^ 2 * crossU (g - 1) ≤ crossU g := by
  have he := crossU_succ (by omega : 1 ≤ g - 1)
  rw [Nat.sub_add_cancel (by omega)] at he
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (crossU_pos _).le
  have hp : 30 ≤ (g : ℝ) := by exact_mod_cast hg
  unfold crossStep
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  have h₁ : 23 / 4 * (g : ℝ) ≤ 6 * (g - 1 : ℝ) + (-1 : ℝ) := by linarith
  have h₂ : 29 / 5 * (g : ℝ) ≤ 6 * (g - 1 : ℝ) + 1 := by linarith
  have h₃ : (59 / 10 : ℝ) ≤ 6 - 3 / g := by
    rw [le_sub_comm, div_le_iff₀ (by linarith)]
    linarith
  have h := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by linarith)) h₃
    (by norm_num) (mul_nonneg (by linarith) (by linarith))
  linarith [sq_nonneg (g : ℝ)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
