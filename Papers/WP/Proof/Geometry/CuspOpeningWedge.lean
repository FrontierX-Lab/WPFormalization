import Mathlib

/-! The literal cusp-opening wedge of v5 Appendix L.  This module proves
geometric coordinate estimates and does not assume an opening-energy interface. -/

noncomputable section

namespace WP.V5.CuspOpening

/-- The near-zero branch of the circle with endpoints `-1/d` and `0`. -/
def wedgeWidth (d y : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * d ^ 2 * y ^ 2)) / (2 * d)

/-- The height on the vertical seam after the actual Möbius identification. -/
def seamHeight (d y : ℝ) : ℝ := y / (1 - d * wedgeWidth d y)

/-- The actual real Möbius transformation in equation (opening-generator). -/
def openingMobius (d : ℝ) (z : ℂ) : ℂ :=
  (((1 + d : ℝ) : ℂ) * z + 1) / ((d : ℂ) * z + 1)

theorem radicand_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    3 / 4 ≤ 1 - 4 * d ^ 2 * y ^ 2 ∧ 1 - 4 * d ^ 2 * y ^ 2 ≤ 1 := by
  have hsq : (d * y) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hsmall
  constructor <;> nlinarith [sq_nonneg (d * y)]

theorem sqrt_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    1 / 2 ≤ Real.sqrt (1 - 4 * d ^ 2 * y ^ 2) ∧
      Real.sqrt (1 - 4 * d ^ 2 * y ^ 2) ≤ 1 := by
  have hr := radicand_bounds hd hy hsmall
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * d ^ 2 * y ^ 2 by linarith)
  have hp := Real.sqrt_nonneg (1 - 4 * d ^ 2 * y ^ 2)
  constructor <;> nlinarith

theorem wedgeWidth_rationalized {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    wedgeWidth d y = 2 * d * y ^ 2 /
      (1 + Real.sqrt (1 - 4 * d ^ 2 * y ^ 2)) := by
  have hr := radicand_bounds hd hy hsmall
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * d ^ 2 * y ^ 2 by linarith)
  have hn : 1 + Real.sqrt (1 - 4 * d ^ 2 * y ^ 2) ≠ 0 := by positivity
  unfold wedgeWidth
  field_simp
  ring_nf at hs ⊢
  nlinarith

theorem wedgeWidth_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    d * y ^ 2 ≤ wedgeWidth d y ∧ wedgeWidth d y ≤ 2 * d * y ^ 2 := by
  rw [wedgeWidth_rationalized hd hy hsmall]
  have hs := sqrt_bounds hd hy hsmall
  have hp : 0 < 1 + Real.sqrt (1 - 4 * d ^ 2 * y ^ 2) := by positivity
  constructor
  · apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg (show 0 ≤ d * y ^ 2 by positivity) (sub_nonneg.mpr hs.2)]
  · apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (show 0 ≤ d * y ^ 2 by positivity)
      (Real.sqrt_nonneg (1 - 4 * d ^ 2 * y ^ 2))]

theorem wedgeWidth_circle {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    d * ((wedgeWidth d y) ^ 2 + y ^ 2) = wedgeWidth d y := by
  have hr := radicand_bounds hd hy hsmall
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * d ^ 2 * y ^ 2 by linarith)
  unfold wedgeWidth
  field_simp
  ring_nf at hs ⊢
  nlinarith

theorem seam_denominator_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    7 / 8 ≤ 1 - d * wedgeWidth d y ∧ 1 - d * wedgeWidth d y ≤ 1 := by
  have hw := wedgeWidth_bounds hd hy hsmall
  have hsq : (d * y) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hsmall
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hw.2 hd.le]
  · have : 0 ≤ wedgeWidth d y := le_trans (by positivity) hw.1
    exact sub_le_self _ (mul_nonneg hd.le this)

theorem seamHeight_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    y ≤ seamHeight d y ∧ seamHeight d y ≤ y * (1 + 4 * d ^ 2 * y ^ 2) := by
  have hden := seam_denominator_bounds hd hy hsmall
  have hw := wedgeWidth_bounds hd hy hsmall
  have hp : 0 < 1 - d * wedgeWidth d y := by linarith
  unfold seamHeight
  constructor
  · apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hden.2)]
  · apply (div_le_iff₀ hp).2
    have hmul := mul_le_mul_of_nonneg_left hw.2 hd.le
    have hsq : d ^ 2 * y ^ 2 ≤ 1 / 16 := by
      have h := (sq_le_sq₀ (by positivity : 0 ≤ d * y)
        (by positivity : (0 : ℝ) ≤ 1 / 4)).2 hsmall
      nlinarith
    have hprod : d * wedgeWidth d y * (1 + 4 * d ^ 2 * y ^ 2) ≤
        4 * d ^ 2 * y ^ 2 := by
      have h1 : d * wedgeWidth d y ≤ 2 * d ^ 2 * y ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ 1 + 4 * d ^ 2 * y ^ 2 by positivity)
      nlinarith [sq_nonneg (d ^ 2 * y ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left hprod hy]

theorem hasDerivAt_wedgeWidth {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    HasDerivAt (wedgeWidth d)
      (2 * d * y / Real.sqrt (1 - 4 * d ^ 2 * y ^ 2)) y := by
  have hr := radicand_bounds hd hy hsmall
  have hr0 : 1 - 4 * d ^ 2 * y ^ 2 ≠ 0 := by linarith
  have hs0 : Real.sqrt (1 - 4 * d ^ 2 * y ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith)).ne'
  have hrad : HasDerivAt (fun t : ℝ => 1 - 4 * d ^ 2 * t ^ 2)
      (-(4 * d ^ 2 * (2 * y))) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub
      (((hasDerivAt_id y).pow 2).const_mul (4 * d ^ 2)) using 1
    · rfl
    · simp only [id_eq]
      ring
  convert ((hasDerivAt_const y (1 : ℝ)).sub (hrad.sqrt hr0)).div_const (2 * d)
    using 1
  · rfl
  · field_simp
    ring

theorem wedgeWidth_deriv_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    0 ≤ deriv (wedgeWidth d) y ∧ deriv (wedgeWidth d) y ≤ 4 * d * y := by
  rw [(hasDerivAt_wedgeWidth hd hy hsmall).deriv]
  have hs := sqrt_bounds hd hy hsmall
  have hp : 0 < Real.sqrt (1 - 4 * d ^ 2 * y ^ 2) := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_left hs.1 (show 0 ≤ 4 * d * y by positivity)]

/-- The full complex seam graph, including height zero, not merely equality
of the images of two boundary sets. -/
theorem openingMobius_seam {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    openingMobius d (-((wedgeWidth d y : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      1 + (seamHeight d y : ℂ) * Complex.I := by
  have hc := wedgeWidth_circle hd hy hsmall
  have hb := seam_denominator_bounds hd hy hsmall
  have hden : 1 - d * wedgeWidth d y ≠ 0 := by linarith
  have hz : (d : ℂ) * (-((wedgeWidth d y : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, zero_mul, add_zero, Complex.one_re, Complex.zero_re] at hh
    exact hden (by linarith)
  unfold openingMobius seamHeight
  apply (div_eq_iff hz).2
  apply Complex.ext <;> simp only [Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, neg_zero, add_zero, Complex.one_re, Complex.one_im,
    Complex.add_im, Complex.neg_im]
  · field_simp [hden]
    nlinarith
  · field_simp [hden]
    ring

theorem hasDerivAt_seamHeight {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    HasDerivAt (seamHeight d)
      ((1 - d * wedgeWidth d y + y * d * deriv (wedgeWidth d) y) /
        (1 - d * wedgeWidth d y) ^ 2) y := by
  have hb := seam_denominator_bounds hd hy hsmall
  have hn : 1 - d * wedgeWidth d y ≠ 0 := by linarith
  have hw := hasDerivAt_wedgeWidth hd hy hsmall
  convert (hasDerivAt_id y).div
    ((hasDerivAt_const y (1 : ℝ)).sub (hw.const_mul d)) hn using 1
  · rfl
  · rw [hw.deriv]
    simp only [id_eq, Pi.sub_apply]
    ring

theorem seamHeight_deriv_bounds {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d * y ≤ 1 / 4) :
    0 ≤ deriv (seamHeight d) y ∧ deriv (seamHeight d) y ≤ 4 := by
  rw [(hasDerivAt_seamHeight hd hy hsmall).deriv]
  have hb := seam_denominator_bounds hd hy hsmall
  have hw := wedgeWidth_deriv_bounds hd hy hsmall
  have hden : 0 < 1 - d * wedgeWidth d y := by linarith
  have hp : 0 < (1 - d * wedgeWidth d y) ^ 2 := sq_pos_of_pos hden
  have hsq : d ^ 2 * y ^ 2 ≤ 1 / 16 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ d * y)
      (by positivity : (0 : ℝ) ≤ 1 / 4)).2 hsmall
    nlinarith
  constructor
  · apply div_nonneg _ hp.le
    nlinarith [mul_nonneg (show 0 ≤ y * d by positivity) hw.1]
  · apply (div_le_iff₀ hp).2
    have hm := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ y * d by positivity)
    nlinarith [sq_nonneg (1 - d * wedgeWidth d y - 3 / 4)]

end WP.V5.CuspOpening
