import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossExponent

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_W_axes {h : ℕ} (hh : 2 ≤ h) :
    1 ≤ crossWA h ∧ 0 ≤ crossWP h ∧ crossWP h / crossWA h = 2 / 3 := by
  have hp : (2 : ℝ) ≤ h := by exact_mod_cast hh
  unfold crossWA crossWP
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_eq_iff (by linarith : 3 * (h : ℝ) - 87 / 40 ≠ 0)]
  ring

theorem cross_W_exp {g h j : ℕ} (hh : 2 ≤ h) (hj : 2 ≤ j) (he : h + j = g + 1)
    {C : ℝ} (hc : C = 3 * (h : ℝ) - 3) :
    crossLeft (crossWP h) (crossWA h) (crossWA j) C +
      crossRight (crossWP j) (crossWA h) (crossWA j) ≤ crossTarget g + 13 / 50 := by
  obtain ⟨ha, _, hp⟩ := cross_W_axes hh
  obtain ⟨hb, _, hq⟩ := cross_W_axes hj
  have hC : 3 ≤ C := by linarith [show (2 : ℝ) ≤ h by exact_mod_cast hh]
  have hC' : 0 < C := by linarith
  have h₁ : (h : ℝ) + j = g + 1 := by exact_mod_cast he
  have h₂ : crossWP h + crossWP j = 2 * g - 9 / 10 := by
    unfold crossWP
    linarith
  obtain ⟨hr, _, _⟩ := cross_split ha hb
  have h₃ : 187 / 300 ≤ (crossWP h - 2 / 3) / C := by
    rw [le_div_iff₀ hC', crossWP]
    linarith
  rw [sub_div, div_eq_mul_one_div (2 / 3)] at h₃
  have h₄ := mul_nonneg (by positivity : 0 ≤ 1 / C) hr
  rw [cross_loss, hp, hq, crossTarget]
  linarith

theorem cross_growth {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m : ℕ}
    (hg : 30 ≤ g) (hm : m ≤ 3 * g - 2) :
    T (crossTarget g + 13 / 50) m ≤ 3 / 2 * T (crossTarget g) m := by
  have h₀ : (30 : ℝ) ≤ g := by exact_mod_cast hg
  have h₁ : (m : ℝ) + 2 ≤ 3 * g := by
    exact_mod_cast (show m + 2 ≤ 3 * g by omega)
  have hp : 0 < crossTarget g := by unfold crossTarget; linarith
  have hh : 13 / 50 * (m : ℝ) ≤ 2 / 5 * crossTarget g := by
    unfold crossTarget
    linarith
  have he : crossTarget g + 13 / 50 =
      crossTarget g * (1 + 13 / 50 / crossTarget g) := by field_simp
  rw [he]
  exact (L.expand hp.le (le_add_of_nonneg_right (by positivity)) m).trans
    (mul_le_mul_of_nonneg_right (cross_exp_growth hp hh) (L.nonneg hp.le _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
