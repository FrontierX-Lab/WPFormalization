import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossRatio

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem crossU_chain {g : ℕ} (hg : 30 ≤ g) :
    40 * (g : ℝ) ^ 4 * crossU (g - 2) ≤ crossU g ∧
    200 * (g : ℝ) ^ 6 * crossU (g - 3) ≤ crossU g := by
  have h₁ := crossU_last hg
  have h₂ := crossU_prev hg (by omega : g - 3 ≤ g - 2)
  have h₃ := crossU_prev hg (le_refl (g - 3))
  rw [show g - 2 + 1 = g - 1 by omega] at h₂
  rw [show g - 3 + 1 = g - 2 by omega] at h₃
  have h : 40 * (g : ℝ) ^ 4 * crossU (g - 2) ≤ crossU g := by
    refine le_trans ?_ h₁
    convert mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8 * (g : ℝ) ^ 2) using 1
    ring
  refine ⟨h, le_trans ?_ h⟩
  convert mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 40 * (g : ℝ) ^ 4) using 1
  ring

theorem crossR_le {g h : ℕ} (hh : h ≤ g) :
    crossR h ≤ 6 * g * crossU h := by
  unfold crossR
  apply mul_le_mul_of_nonneg_right _ (crossU_pos _).le
  linarith [show (h : ℝ) ≤ g by exact_mod_cast hh]

theorem crossU_values : crossU 1 = 1 / 8 ∧ crossU 2 ≤ 1 ∧ crossU 3 ≤ 25 ∧ crossU 4 ≤ 1800 := by
  norm_num [crossU, Nat.factorial, oddFactorial]

theorem crossR_values : crossR 1 = 5 / 8 ∧ crossR 2 ≤ 10 ∧ crossR 3 ≤ 420 := by
  norm_num [crossR, crossU, Nat.factorial, oddFactorial]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
