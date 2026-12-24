import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossExponent

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_B_axes {h : ℕ} (hh : 1 ≤ h) :
    1 ≤ crossBA h ∧ 0 ≤ crossBP h ∧ crossBP h ≤ 2 * h - 77 / 100 := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  unfold crossBA crossBP
  split <;> constructor <;> try constructor
  all_goals linarith

theorem cross_B_slope {h : ℕ} (hh : 2 ≤ h) : 29 / 50 ≤ crossBP h / crossBA h := by
  have hp := (cross_B_axes (by omega : 1 ≤ h)).1
  rw [le_div_iff₀ (by linarith : 0 < crossBA h), crossBP, ite_eq_right (by omega), crossBA]
  linarith [show (2 : ℝ) ≤ h by exact_mod_cast hh]

theorem cross_B_exp {g h j : ℕ} (hh : 1 ≤ h) (hj : h ≤ j) (he : h + j = g)
    {C : ℝ} (hl : 3 * (h : ℝ) - 2 ≤ C) (hu : C ≤ 3 * (h : ℝ) - 1) :
    crossLeft (crossBP h) (crossBA h) (crossBA j) C +
      crossRight (crossBP j) (crossBA h) (crossBA j) ≤ crossTarget g := by
  obtain ⟨ha, hp, _⟩ := cross_B_axes hh
  obtain ⟨hb, hq, hq'⟩ := cross_B_axes (hh.trans hj)
  have hA : 0 < crossBA h := by linarith
  have hB : 0 < crossBA j := by linarith
  have h₀ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hC : 0 < C := by linarith
  have h₁ : 0 ≤ 1 - 1 / C := sub_nonneg.mpr ((div_le_one hC).mpr (by linarith))
  have h₂ : (h : ℝ) + j = g := by exact_mod_cast he
  obtain ⟨hr, hs, _⟩ := cross_split ha hb
  have ht := sub_nonneg.mpr hs
  rw [cross_loss, crossTarget]
  by_cases hh1 : h = 1
  · have hc : 5 / 18 ≤ crossBP h / C := by
      rw [le_div_iff₀ hC, crossBP, ite_eq_left hh1]
      norm_num [hh1] at hu
      linarith
    have h₃ := mul_nonneg (mul_nonneg (div_nonneg hp hA.le) h₁) ht
    have h₄ := mul_nonneg (div_nonneg hq hB.le) hr
    have hn : crossBP h = 5 / 9 := by rw [crossBP, ite_eq_left hh1]
    norm_num [hh1] at h₂
    linarith
  have h₃ : 16 / 25 ≤ crossBP h / C := by
    rw [le_div_iff₀ hC, crossBP, ite_eq_right hh1]
    linarith [show (2 : ℝ) ≤ h by exact_mod_cast (show 2 ≤ h by omega)]
  have h₄ : 3 / 4 ≤ 1 - 1 / C := by
    rw [le_sub_comm, div_le_iff₀ hC]
    linarith [show (2 : ℝ) ≤ h by exact_mod_cast (show 2 ≤ h by omega)]
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul (cross_B_slope (by omega : 2 ≤ h)) h₄ (by norm_num) (by positivity)) ht
  have h₆ := mul_le_mul_of_nonneg_right (cross_B_slope (by omega : 2 ≤ j)) hr
  linarith [cross_B_axes hh |>.2.2]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
