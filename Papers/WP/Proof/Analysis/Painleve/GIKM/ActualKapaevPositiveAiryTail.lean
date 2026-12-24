import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleJump

/-! The positive Airy segment joining the matching circle to the saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual
open PainlevePhaseInverseActual

/-- The positive segment, parameterized in units of the deformation scale. -/
def kapaevPositiveAiryTailPoint (a ρ s : ℝ) : ℂ := ((a * (ρ + s) - 2 * a : ℝ) : ℂ)

theorem kapaevPositiveAiryTailPoint_eq (a ρ s : ℝ) :
    kapaevPositiveAiryTailPoint a ρ s = ((a * (ρ + s) : ℝ) : ℂ) - 2 * (a : ℂ) := by
  unfold kapaevPositiveAiryTailPoint
  push_cast
  rfl

/-- The original positive segment reaches the original saddle center at its far endpoint. -/
theorem kapaevPositiveAiryTailPoint_end (a ρ : ℝ) :
    kapaevPositiveAiryTailPoint a ρ (3 - ρ) = saddleContour a 0 := by
  rw [kapaevPositiveAiryTailPoint_eq]
  have hV : saddleV 0 = 1 := by norm_num [saddleV, saddleP, saddleD]
  rw [saddleContour, hV]
  push_cast
  ring

theorem kapaevPositiveAiryTailPoint_hasDerivAt (a ρ s : ℝ) :
    HasDerivAt (kapaevPositiveAiryTailPoint a ρ) ((a : ℝ) : ℂ) s := by
  have hR := (((hasDerivAt_id s).const_add ρ).const_mul a).sub_const (2 * a)
  unfold kapaevPositiveAiryTailPoint
  convert! hR.ofReal_comp using 1 <;> simp

/-- The exact upper Stokes jump on the positive segment in the shifted physical gauge. -/
theorem kapaevPositiveAiryTailJump_conjugation {a ρ s : ℝ} (hr : 0 < a * (ρ + s)) :
    let z := kapaevPositiveAiryTailPoint a ρ s
    let u := ((a * (ρ + s) : ℝ) : ℂ)
    let G := kapaevG a z
    (branchGauge u * phaseDiagonal G) * upperStokes I *
        (phaseDiagonal (-G) * branchGaugeInv u) =
      1 + (I / 2 * exp (2 * G)) • kapaevShiftedUpperMatrix u :=
  kapaevShiftedUpperStokes_conjugation (ofReal_ne_zero.mpr hr.ne') _ _

/-- The endpoint phase is computed on the original positive real branch. -/
theorem kapaevG_re_on_positive_displacement (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (kapaevG a ((r : ℂ) - 2 * (a : ℂ))).re =
      (4 / 5 * r - 4 * a) * Real.sqrt r ^ 3 := by
  have hSq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hRoot : branchRoot (r : ℂ) = (Real.sqrt r : ℂ) := by
    rw [← hSq, branchRoot_square_of_re_pos (by simpa only [ofReal_re] using Real.sqrt_pos.mpr hr)]
  rw [kapaevG_root_form, sub_add_cancel, hRoot]
  have hC : (4 / 5 : ℂ) * (Real.sqrt r : ℂ) ^ 5 -
      4 * (a : ℂ) * (Real.sqrt r : ℂ) ^ 3 =
      ((4 / 5 * Real.sqrt r ^ 5 - 4 * a * Real.sqrt r ^ 3 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hC, ofReal_re]
  have hF : Real.sqrt r ^ 5 = r * Real.sqrt r ^ 3 := by
    rw [show (5 : ℕ) = 2 + 3 by norm_num, pow_add, Real.sq_sqrt hr.le]
  rw [hF]
  ring

theorem kapaevG_re_on_positiveAiryTail_le {a ρ s : ℝ} (hr : 0 < a * (ρ + s))
    (hEnd : a * (ρ + s) ≤ 3 * a) :
    (kapaevG a (kapaevPositiveAiryTailPoint a ρ s)).re ≤
      -(8 / 5 : ℝ) * a * Real.sqrt (a * (ρ + s)) ^ 3 := by
  rw [kapaevPositiveAiryTailPoint_eq, kapaevG_re_on_positive_displacement a hr]
  exact mul_le_mul_of_nonneg_right (by linarith only [hEnd]) (by positivity)

/-- The distance at the transverse positive segment and saddle junction has the Carleman bound. -/
theorem kapaevPositiveAiryTailPoint_saddle_distance {a ρ : ℝ} (ha : 0 < a)
    (s q : ℝ) :
    a / 2 * ((3 - ρ - s) + |q|) ≤
      ‖saddleContour a q - kapaevPositiveAiryTailPoint a ρ s‖ := by
  let z := saddleContour a q - kapaevPositiveAiryTailPoint a ρ s
  have hRe : a * (3 - ρ - s) ≤ z.re := by
    change _ ≤ (saddleContour a q - ((a * (ρ + s) - 2 * a : ℝ) : ℂ)).re
    rw [sub_re, ofReal_re]
    linarith only [saddleContour_re_lower ha q]
  have hIm : a * |q| ≤ |z.im| := by
    change _ ≤ |(saddleContour a q - ((a * (ρ + s) - 2 * a : ℝ) : ℂ)).im|
    rw [sub_im, ofReal_im, sub_zero, saddleContour_im, abs_mul, abs_mul,
      abs_of_pos (zero_lt_one.trans_le (saddleP_ge_one q)),
      abs_of_nonpos (show -6 * a ≤ 0 by linarith only [ha])]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [ha, saddleP_ge_one q]) (abs_nonneg _)
  have hBoundRe := hRe.trans (re_le_norm z)
  have hBoundIm := hIm.trans (abs_im_le_norm z)
  change _ ≤ ‖z‖
  linarith only [hBoundRe, hBoundIm]

/-- The upper factors at the junction compose into the original single outward multiplier. -/
theorem kapaevPositiveAiryTail_upper_junction (σ : ℂ) :
    upperStokes (σ - I) * upperStokes I = upperStokes σ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two]

end WP.Analysis.PainleveKapaevSaddleActual
