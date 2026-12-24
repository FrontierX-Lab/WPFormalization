import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossBExponent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossRowsBound

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_B_diag {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g h j m d e N : ℕ} {w f u : ℕ → ℝ}
    (hg : 30 ≤ g) (hh : 1 ≤ h) (hj : h ≤ j) (hs : h + j = g)
    (hd : 3 * h - 1 ≤ d) (hd' : d ≤ 3 * h)
    (he : d + e = N + m) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w)
    (hf : CrossRow T (crossBP h) (crossBA h) (crossR h) d f)
    (hu : CrossRow T (crossBP j) (crossBA j) (crossR j) e u) :
    crossDiag N w f u ≤
      ((d : ℝ) - 1) * crossR h * crossR j * (61 / 20 * crossShape T g m) := by
  have hp : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hq : (d : ℝ) ≤ 3 * h := by exact_mod_cast hd'
  have hr : 3 * (h : ℝ) ≤ d + 1 := by exact_mod_cast (show 3 * h ≤ d + 1 by omega)
  have ht : (h : ℝ) + j = g := by exact_mod_cast hs
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  have hz : 1 ≤ (d : ℝ) - 1 := by linarith
  obtain ⟨ha, ha', _⟩ := cross_B_axes hh
  obtain ⟨hb, hb', _⟩ := cross_B_axes (hh.trans hj)
  have hx := cross_B_exp hh hj hs (by linarith : 3 * (h : ℝ) - 2 ≤ d - 1) (by linarith)
  have hR := crossR_pos hh
  have hS := crossR_pos (hh.trans hj)
  have he' : crossBA h + crossBA j = 3 * g - 1 := by unfold crossBA; linarith
  have hy := cross_rows L ha hb hz rfl ha' hb' hR.le hS.le he
    (by rw [he']; linarith) hw hf hu hx
  rw [he', mul_assoc _ _ (T _ _)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_left (cross_B_scale L hg hm)
    (mul_nonneg (mul_nonneg (by linarith) hR.le) hS.le))

theorem cross_W_diag {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g h j m N : ℕ} {w f u : ℕ → ℝ}
    (hg : 30 ≤ g) (hh : 2 ≤ h) (hj : 2 ≤ j) (hs : h + j = g + 1)
    (he : N + m = 3 * g - 1) (hm : m ≤ 3 * g - 5)
    (hw : CrossWeight N w)
    (hf : CrossRow T (crossWP h) (crossWA h) (crossU h) (3 * h - 2) f)
    (hu : CrossRow T (crossWP j) (crossWA j) (crossU j) (3 * j - 2) u) :
    crossDiag N w f u ≤
      (3 * h - 3 : ℝ) * crossU h * crossU j * (17 / 4 * crossShape T g m) := by
  have hp : 2 ≤ (h : ℝ) := by exact_mod_cast hh
  have ht : (h : ℝ) + j = g + 1 := by exact_mod_cast hs
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  have hz : 1 ≤ 3 * (h : ℝ) - 3 := by linarith
  obtain ⟨ha, ha', _⟩ := cross_W_axes hh
  obtain ⟨hb, hb', _⟩ := cross_W_axes hj
  have hx := cross_W_exp hh hj hs rfl
  have he' : crossWA h + crossWA j = 3 * g - 27 / 20 := by unfold crossWA; linarith
  have hd : 3 * (h : ℝ) - 3 = ((3 * h - 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hy := cross_rows L ha hb hz hd ha' hb' (crossU_pos h).le (crossU_pos j).le
    (by omega : 3 * h - 2 + (3 * j - 2) = N + m) (by rw [he']; linarith) hw hf hu hx
  rw [he', mul_assoc _ _ (T _ _)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_left (cross_W_scale L hg hm)
    (mul_nonneg (mul_nonneg (by linarith) (crossU_pos h).le) (crossU_pos j).le))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
