import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossModel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossExponent

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

variable {T : ℝ → ℕ → ℝ} (L : CrossModel T)
include L

set_option maxHeartbeats 700000 in
-- Normalize the two weighted powers after combining three different scales.
theorem cross_entry_bound {A B C p q r s w f u : ℝ} {m n : ℕ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hm : (m : ℝ) ≤ A) (hn : (n : ℝ) ≤ B)
    (hw : 0 ≤ w) (hW : w ≤ C - m) (hf : 0 ≤ f) (hu : 0 ≤ u)
    (hf' : f ≤ r * (1 - m / A) * T p m)
    (hu' : u ≤ s * (1 - n / B) * T q n) :
    w * f * u ≤ C * r * s * (1 - (m + n : ℕ) / (A + B)) *
      (T (crossLeft p A B C) m * T (crossRight q A B) n) := by
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hC : 0 < C := by linarith
  have hX := (div_le_one hA).mpr hm
  have hY := (div_le_one hB).mpr hn
  obtain ⟨hr', hs', hl, hl', ht, ht'⟩ := cross_split ha hb
  have h₀ : 0 ≤ 1 - 1 / C := sub_nonneg.mpr ((div_le_one hC).mpr hc)
  have h₁ := cross_pair_weight hX hY (by positivity) (by positivity) hr' hs'
  rw [show A / (A + B) * (m / A) + (1 - A / (A + B)) * (n / B) =
      ((m + n : ℕ) : ℝ) / (A + B) by push_cast; field_simp; ring,
    show (1 - A / (A + B)) * (m / A) = (1 - A / (A + B)) / A * m by ring,
    show A / (A + B) * (n / B) = A / (A + B) / B * n by ring] at h₁
  have h₂ := L.shrink hp (by positivity : 0 ≤ 1 / C) (by linarith) m
  have hl₀ : 0 ≤ 1 - (1 - A / (A + B)) / A * m := by
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_one hA]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)).trans hm
  have h₃ := (mul_le_mul_of_nonneg_left h₂ hl₀).trans
    (L.shrink (mul_nonneg hp h₀) hl hl' m)
  have h₄ := L.shrink hq ht ht' n
  have hl₁ : 0 ≤ 1 - A / (A + B) / B * n := by
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_one hB]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs').trans hn
  have he : 0 ≤ 1 - ((m + n : ℕ) : ℝ) / (A + B) := by
    rw [sub_nonneg, div_le_one (by positivity), Nat.cast_add]
    exact add_le_add hm hn
  have h₅ := mul_le_mul h₃ h₄ (mul_nonneg hl₁ (L.nonneg hq n))
    (L.nonneg (cross_nonneg ha hb hc hp hq).1 m)
  have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg (by positivity : 0 ≤ C * r * s) he)
  have h₇ := L.nonneg hp m
  have h₈ := L.nonneg hq n
  have h₉ : 0 ≤ C - m := hw.trans hW
  refine le_trans (mul_le_mul (mul_le_mul hW hf' hf h₉) hu' hu
    (mul_nonneg h₉ (hf.trans hf'))) ?_
  refine le_trans ?_ h₆
  have h := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ (C - m) * r * s * T p m * T q n)
  rw [show (1 - 1 / C * m) * T p m = (C - m) / C * T p m by field_simp]
  convert h using 1
  · ring
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
