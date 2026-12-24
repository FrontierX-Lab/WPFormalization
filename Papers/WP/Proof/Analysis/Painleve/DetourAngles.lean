import Papers.WP.Proof.Analysis.Painleve.DetourPieces

noncomputable section
open Complex Set
namespace WP.Analysis.HuYanDetour

/-- Angle at which an upper circle changes to the next circle or horizontal gap. -/
def cutAngle (r d : ℝ) : ℝ := Real.arccos (min 1 (d / (2 * r)))

theorem cutAngle_nonneg (r d : ℝ) : 0 ≤ cutAngle r d := Real.arccos_nonneg _

theorem cutAngle_le_half_pi {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    cutAngle r d ≤ Real.pi / 2 := by
  apply Real.arccos_le_pi_div_two.mpr
  exact le_min zero_le_one (div_nonneg hd (by positivity))

theorem cos_cutAngle {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    Real.cos (cutAngle r d) = min 1 (d / (2 * r)) := by
  apply Real.cos_arccos
  · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min zero_le_one (div_nonneg hd (by positivity)))
  · exact min_le_left _ _

theorem radius_cos_cutAngle {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    r * Real.cos (cutAngle r d) = min r (d / 2) := by
  rw [cos_cutAngle hr hd, mul_min_of_nonneg _ _ hr.le, mul_one]
  congr 1
  field_simp

theorem cutAngle_eq_zero {r d : ℝ} (hr : 0 < r) (hd : 2 * r ≤ d) :
    cutAngle r d = 0 := by
  rw [cutAngle, min_eq_left ((le_div_iff₀ (by positivity : 0 < 2 * r)).mpr (by simpa using hd)), Real.arccos_one]

def rightPoint (c r d : ℝ) : ℂ := circleMap c r (cutAngle r d)
def leftPoint (c r d : ℝ) : ℂ := circleMap c r (Real.pi - cutAngle r d)

theorem rightPoint_re {c r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    (rightPoint c r d).re = c + min r (d / 2) := by
  have heq : rightPoint c r d = (c : ℂ) + circleMap 0 r (cutAngle r d) := by simp [rightPoint, circleMap]
  rw [heq, Complex.add_re, Complex.ofReal_re, circleMap_zero_re, radius_cos_cutAngle hr hd]

theorem leftPoint_re {c r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    (leftPoint c r d).re = c - min r (d / 2) := by
  have heq : leftPoint c r d = (c : ℂ) + circleMap 0 r (Real.pi - cutAngle r d) := by simp [leftPoint, circleMap]
  rw [heq, Complex.add_re, Complex.ofReal_re, circleMap_zero_re, Real.cos_pi_sub, mul_neg, radius_cos_cutAngle hr hd]
  rfl

theorem rightPoint_im (c r d : ℝ) :
    (rightPoint c r d).im = r * Real.sin (cutAngle r d) := by
  have heq : rightPoint c r d = (c : ℂ) + circleMap 0 r (cutAngle r d) := by simp [rightPoint, circleMap]
  rw [heq, Complex.add_im, Complex.ofReal_im, zero_add, circleMap_zero_im]

theorem leftPoint_im (c r d : ℝ) :
    (leftPoint c r d).im = r * Real.sin (cutAngle r d) := by
  have heq : leftPoint c r d = (c : ℂ) + circleMap 0 r (Real.pi - cutAngle r d) := by simp [leftPoint, circleMap]
  rw [heq, Complex.add_im, Complex.ofReal_im, zero_add, circleMap_zero_im, Real.sin_pi_sub]

theorem gap_difference {c r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    leftPoint (c + d) r d - rightPoint c r d = (max 0 (d - 2 * r) : ℝ) := by
  apply Complex.ext
  · simp only [Complex.sub_re, leftPoint_re hr hd, rightPoint_re hr hd, Complex.ofReal_re]
    by_cases h : r ≤ d / 2
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
      ring
  · simp only [Complex.sub_im, leftPoint_im, rightPoint_im, sub_self, Complex.ofReal_im]

theorem gap_cost {c r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    (Piece.line (rightPoint c r d) (leftPoint (c + d) r d)).cost = max 0 (d - 2 * r) := by
  change ‖leftPoint (c + d) r d - rightPoint c r d‖ = _
  rw [gap_difference hr hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]

end WP.Analysis.HuYanDetour
