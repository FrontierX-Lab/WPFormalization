import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalDerivative
import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyNormalApproach

/-! Uniform normal-displacement bounds on the entire original saddle contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set PainleveCauchyActual

private lemma saddleContourDeriv_norm_radius_lower {a : ℝ} (ha : 0 < a) (x : ℝ) :
    3 * a * (1 + |x|) ≤ ‖saddleContourDeriv a x‖ := by
  have hIm : (saddleContourDeriv a x).im = -6 * a * (saddleP x + x * saddlePDeriv x) := by
    simp [saddleContourDeriv, saddleV, Complex.mul_im, Complex.mul_re]
    ring
  have hP : 1 + |x| ≤ 2 * (saddleP x + x * saddlePDeriv x) := by
    linarith [saddleP_ge_one x, abs_le_saddleP x, saddlePDeriv_mul_nonneg x]
  have h := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 3 * a)
  exact (show 3 * a * (1 + |x|) ≤ -(saddleContourDeriv a x).im by rw [hIm]; linarith only [h]).trans
    ((neg_le_abs _).trans (abs_im_le_norm _))

private lemma saddleContourDeriv_norm_radius_upper {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖saddleContourDeriv a x‖ ≤ 800 * a * (1 + |x|) := by
  have h₀ : ‖saddleContourDeriv a 0‖ = 6 * a := by
    rw [saddleContourDeriv_zero, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_I, mul_one]
  have h := norm_saddleContourDeriv_sub_le ha.le x 0
  rw [sub_zero] at h
  calc
    _ ≤ ‖saddleContourDeriv a x - saddleContourDeriv a 0‖ + ‖saddleContourDeriv a 0‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (saddleContourDeriv a x - saddleContourDeriv a 0) (saddleContourDeriv a 0)
    _ ≤ _ := by rw [h₀]; linarith only [h, ha]

private lemma norm_saddle_normal_remainder_near {a x s ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (hNear : |s - x| ≤ 1 / 1000) :
    ‖curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s‖ ≤
      (4000 : ℝ) / (1 + |x| + |s|) := by
  let m := 3 * a * (1 + |x|)
  have hm : 0 < m := by dsimp [m]; positivity
  have hShort : 2 * (800 * a) * |s - x| ≤ m := by
    dsimp [m]
    have h := mul_le_mul_of_nonneg_left hNear ha.le
    have hAX : 0 ≤ a * |x| := by positivity
    nlinarith only [h, hAX, ha]
  have h := norm_curved_cauchy_normal_sub_straight_le (saddleContour a) (saddleContourDeriv a)
    x s ε m (800 * a) hε hm (by positivity) (saddleContourDeriv_norm_radius_lower ha x) hShort
    (fun t _ => saddleContour_hasDerivAt a t)
    (fun t _ => norm_saddleContourDeriv_sub_le ha.le t x)
  refine h.trans ?_
  have hS : |s| ≤ |s - x| + |x| := by simpa using abs_add_le (s - x) x
  have hWeight : 1 + |x| + |s| ≤ 3 * (1 + |x|) := by
    linarith [abs_nonneg x]
  have hPos : 0 < 1 + |x| + |s| := by positivity
  apply (div_le_div_iff₀ hm hPos).mpr
  have h' := mul_le_mul_of_nonneg_left hWeight (by positivity : 0 ≤ 4 * (800 * a))
  dsimp [m]
  nlinarith only [h', ha, show 0 ≤ a * |x| by positivity]

private lemma norm_saddle_normal_remainder_far {a x s ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (hεSmall : |ε| ≤ 1 / 2000000) (hFar : 1 / 1000 ≤ |s - x|) :
    ‖curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s‖ ≤
      (4000 : ℝ) / (1 + |x| + |s|) := by
  let γ := saddleContour a
  let δ := saddleContourDeriv a
  let w : ℝ := 1 + |x| + |s|
  let z : ℂ := ((s - x : ℝ) : ℂ) - (ε : ℂ) * I
  let d : ℂ := γ s - γ x - (ε : ℂ) * I * δ x
  let r : ℂ := γ s - γ x - (((s - x : ℝ) : ℂ) * δ x)
  have hw : 0 < w := by dsimp [w]; positivity
  have hzIm : z.im = -ε := by simp [z, mul_im]
  have hzRe : z.re = s - x := by simp [z, mul_re]
  have hz : 0 < ‖z‖ := by
    have h := abs_im_le_norm z
    rw [hzIm, abs_neg] at h
    exact (abs_pos.mpr hε).trans_le h
  have hReal : |s - x| ≤ ‖z‖ := by rw [← hzRe]; exact abs_re_le_norm _
  have hOff : ‖(ε : ℂ) * I * δ x‖ ≤ (3 * a / 4) * w * |s - x| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hW : 1 + |x| ≤ w := by dsimp [w]; linarith [abs_nonneg s]
    have hDer : ‖δ x‖ ≤ 800 * a * w := (saddleContourDeriv_norm_radius_upper ha x).trans
      (mul_le_mul_of_nonneg_left hW (by positivity))
    have hScalar : |ε| * 800 ≤ (3 / 4 : ℝ) * |s - x| := by linarith only [hεSmall, hFar]
    calc
      _ ≤ |ε| * (800 * a * w) := mul_le_mul_of_nonneg_left hDer (abs_nonneg _)
      _ = (|ε| * 800) * (a * w) := by ring
      _ ≤ ((3 / 4 : ℝ) * |s - x|) * (a * w) :=
        mul_le_mul_of_nonneg_right hScalar (by positivity)
      _ = _ := by ring
  have hd : (3 * a / 4) * w * |s - x| ≤ ‖d‖ := by
    have hChord : (3 * a / 2) * w * |s - x| ≤ ‖γ s - γ x‖ :=
      saddleContour_global_chord_with_radius ha x s
    have hTriangle : ‖γ s - γ x‖ ≤ ‖d‖ + ‖(ε : ℂ) * I * δ x‖ := by
      simpa only [d, sub_add_cancel] using norm_add_le d ((ε : ℂ) * I * δ x)
    linarith only [hChord, hTriangle, hOff]
  have hSep : 0 < |s - x| := by linarith only [hFar]
  have hdPos : 0 < ‖d‖ := (mul_pos (by positivity : 0 < (3 * a / 4) * w) hSep).trans_le hd
  have hdEq : d = z * δ x + r := by dsimp [d, z, r]; ring
  have hTaylor : ‖r‖ ≤ 800 * a * |s - x| ^ 2 :=
    norm_curve_sub_tangent_at_le γ δ x s (800 * a) (by positivity)
      (fun t _ => saddleContour_hasDerivAt a t)
      (fun t _ => norm_saddleContourDeriv_sub_le ha.le t x)
  have hNum : ‖δ s * z - d‖ ≤ 1600 * a * |s - x| * ‖z‖ := by
    have he : δ s * z - d = (δ s - δ x) * z - r := by rw [hdEq]; ring
    have hFirst : ‖(δ s - δ x) * z‖ ≤ 800 * a * |s - x| * ‖z‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_saddleContourDeriv_sub_le ha.le s x) hz.le
    have hSecond : ‖r‖ ≤ 800 * a * |s - x| * ‖z‖ := hTaylor.trans (by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hReal (by positivity))
    rw [he]
    linarith only [(norm_sub_le _ _).trans (add_le_add hFirst hSecond)]
  change ‖δ s / d - z⁻¹‖ ≤ 4000 / w
  rw [← one_div, div_sub_div _ _ (norm_pos_iff.mp hdPos) (norm_pos_iff.mp hz), mul_one,
    norm_div, norm_mul]
  apply (div_le_iff₀ (mul_pos hdPos hz)).mpr
  calc
    _ ≤ 1600 * a * |s - x| * ‖z‖ := hNum
    _ ≤ (4000 / w) * (((3 * a / 4) * w * |s - x|) * ‖z‖) := by
      have hp : 0 ≤ a * |s - x| * ‖z‖ := by positivity
      field_simp [hw.ne']
      nlinarith only [mul_nonneg hw.le hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hz.le) (by positivity)

/-- Both actual normal approaches have a common whole-contour Schur bound
independent of the deformation scale and the small nonzero displacement. -/
theorem norm_saddleContour_cauchy_normal_remainder_le {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (hSmall : |ε| ≤ 1 / 2000000) (x s : ℝ) :
    ‖curvedCauchyNormalRemainder (saddleContour a) (saddleContourDeriv a) x ε s‖ ≤
      (4000 : ℝ) / (1 + |x| + |s|) := by
  rcases le_total |s - x| (1 / 1000) with h | h
  · exact norm_saddle_normal_remainder_near ha hε h
  · exact norm_saddle_normal_remainder_far ha hε hSmall h

/-- A sufficiently small nonzero normal displacement of any original saddle
point lies off the full original contour. -/
theorem saddleContour_ne_normalDisplacement {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (hSmall : |ε| ≤ 1 / 2000000) (x s : ℝ) :
    saddleContour a s ≠ saddleContour a x + (ε : ℂ) * I * saddleContourDeriv a x := by
  let γ := saddleContour a
  let δ := saddleContourDeriv a
  intro hEq
  rcases le_total |s - x| (1 / 1000) with hNear | hFar
  · let z : ℂ := ((s - x : ℝ) : ℂ) - (ε : ℂ) * I
    let r : ℂ := γ s - γ x - (((s - x : ℝ) : ℂ) * δ x)
    have hzIm : z.im = -ε := by simp [z, mul_im]
    have hzRe : z.re = s - x := by simp [z, mul_re]
    have hz : 0 < ‖z‖ := by
      have h := abs_im_le_norm z
      rw [hzIm, abs_neg] at h
      exact (abs_pos.mpr hε).trans_le h
    have hReal : |s - x| ≤ ‖z‖ := by rw [← hzRe]; exact abs_re_le_norm _
    have hTaylor : ‖r‖ ≤ 800 * a * |s - x| ^ 2 :=
      norm_curve_sub_tangent_at_le γ δ x s (800 * a) (by positivity)
        (fun t _ => saddleContour_hasDerivAt a t)
        (fun t _ => norm_saddleContourDeriv_sub_le ha.le t x)
    have hErr : ‖r‖ ≤ a * ‖z‖ := calc
      _ ≤ (800 * a * |s - x|) * |s - x| := by simpa [pow_two, mul_assoc] using hTaylor
      _ ≤ a * |s - x| := by
        have h := mul_le_mul_of_nonneg_left hNear ha.le
        exact mul_le_mul_of_nonneg_right (by nlinarith only [h, ha]) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hReal ha.le
    have hr : r = -(z * δ x) := by
      change γ s = γ x + (ε : ℂ) * I * δ x at hEq
      dsimp only [r, z]
      rw [hEq]
      ring
    have hMain : (3 * a) * ‖z‖ ≤ ‖r‖ := by
      rw [hr, norm_neg, norm_mul, mul_comm (3 * a)]
      apply mul_le_mul_of_nonneg_left _ hz.le
      have h := saddleContourDeriv_norm_radius_lower ha x
      have hAX : 0 ≤ a * |x| := by positivity
      change 3 * a ≤ ‖saddleContourDeriv a x‖
      nlinarith only [h, hAX]
    nlinarith only [mul_pos ha hz, hErr, hMain]
  · let w : ℝ := 1 + |x| + |s|
    have hw : 0 < w := by dsimp [w]; positivity
    have hδ : ‖δ x‖ ≤ 800 * a * w := (saddleContourDeriv_norm_radius_upper ha x).trans
      (mul_le_mul_of_nonneg_left (by dsimp [w]; linarith [abs_nonneg s]) (by positivity))
    have hChord : (3 * a / 2) * w * |s - x| ≤ ‖(ε : ℂ) * I * δ x‖ := by
      have h := saddleContour_global_chord_with_radius ha x s
      change (3 * a / 2) * w * |s - x| ≤ ‖γ s - γ x‖ at h
      change γ s = γ x + (ε : ℂ) * I * δ x at hEq
      rwa [hEq, add_sub_cancel_left] at h
    have hOff : ‖(ε : ℂ) * I * δ x‖ ≤ (3 * a / 4) * w * |s - x| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hScalar : |ε| * 800 ≤ (3 / 4 : ℝ) * |s - x| := by linarith only [hSmall, hFar]
      calc
        _ ≤ |ε| * (800 * a * w) := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
        _ = (|ε| * 800) * (a * w) := by ring
        _ ≤ ((3 / 4 : ℝ) * |s - x|) * (a * w) :=
          mul_le_mul_of_nonneg_right hScalar (by positivity)
        _ = _ := by ring
    have hPos : 0 < a * w * |s - x| := mul_pos (mul_pos ha hw) (by linarith only [hFar])
    nlinarith only [hPos, hChord, hOff]

end WP.Analysis.PainleveKapaevSaddleActual
