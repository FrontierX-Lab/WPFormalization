import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatBridge
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatGood
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidScaled

/-! Recover both exact rational inequalities from natural-number comparisons. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem test_of_ok (g N : ℕ) (hg : 11 ≤ g) (ht : g < 24) (hn : 4 ≤ N)
    (hc : ok g N) : MassTest g N := by
  have hb := bm_scaled g N hg ht hn fun h i hh hu hi =>
    b_scaled h i hh hu hi (good_b h hh hu)
  have hw := wm_scaled g N hg ht hn fun h i hh hu hi =>
    w_scaled h i hh hu hi (good_w h hh hu)
  have hl := scaled_cast (lo_scaled g (3 * g - 1 - N) hg ht (by omega) (good_lo g hg ht))
  have h₁ := Nat.cast_le (α := ℚ) |>.mpr hc.1
  have h₂ := Nat.cast_le (α := ℚ) |>.mpr hc.2
  push_cast at h₁ h₂
  rw [hb, hw, hl] at h₁
  rw [hb, hl] at h₂
  have hp : 0 < (H : ℚ) := by norm_num [H]
  have hd : 0 < (D : ℚ) := by norm_num [D]
  have hf : 0 < (H : ℚ) ^ 2 * (D : ℚ) ^ (3 * g - 1 - N) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hf
    linarith only [h₁]
  apply le_of_mul_le_mul_left _ hf
  linarith only [h₂]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
