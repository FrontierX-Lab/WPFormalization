import Papers.WP.Proof.Analysis.Painleve.CCH.ActualInfinityImaginaryBarrier

/-! The fixed radius-five bound concerns the same actual global period
quotient, without an auxiliary hypergeometric tail assumption. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveRadiusFive
open Complex Set Filter Metric MeasureTheory
open PainleveCardano PainleveNativeElliptic PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveNativeLowerContour PainleveNativeExpandedLower
open PainleveNote9FullDomain PainleveActualHat
open scoped _root_.Topology

lemma actualRotatedSmallParameter_exp (s : ℂ) :
    infinityPhase * infinitySmallParameter s =
      exp (-2 * log (cardanoQ s) / 3 - (Real.pi : ℂ) * I / 3) := by
  rw [infinitySmallParameter, infinityScale_exp, ← exp_neg, ← exp_nat_mul,
    infinityPhase, ← exp_add]
  congr 1
  ring

/-- This cone is supplied by the original Cardano phase, not a wanted input. -/
theorem actualRotatedSmallParameter_cone {s : ℂ} (hs : 0 < s.im) :
    ‖infinityPhase * infinitySmallParameter s‖ ≤
      2 * (infinityPhase * infinitySmallParameter s).re := by
  have hb := cardanoTheta_bounds hs
  let E := -2 * log (cardanoQ s) / 3 - (Real.pi : ℂ) * I / 3
  have he : E.im = -2 * cardanoTheta s - Real.pi / 3 := by
    dsimp [E, cardanoTheta]
    simp [Complex.log_im]
    ring
  have ha : |E.im| ≤ Real.pi / 3 := by
    rw [he, abs_le]
    constructor <;> linarith [Real.pi_pos]
  have hc : (1 / 2 : ℝ) ≤ Real.cos E.im := by
    rw [← Real.cos_abs E.im, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha
  rw [actualRotatedSmallParameter_exp]
  change ‖exp E‖ ≤ 2 * (exp E).re
  rw [norm_exp, exp_re]
  nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos E.re).le]

lemma infinityValue_inv : infinitySchwarzValue⁻¹ = infinityPhase := by
  simp [infinitySchwarzValue]

lemma smallParameterRoots_zero (q : ℂ) : smallParameterRoots q 0 =
    infinitySchwarzValue + infinityPhase * q := by
  simp [smallParameterRoots, infinityRootConstant_zero, infinitySchwarzValue]

lemma smallParameterRoots_one (q : ℂ) : smallParameterRoots q 1 =
    infinityPhase + infinitySchwarzValue * q := by
  simp [smallParameterRoots, infinityRootConstant_one, infinitySchwarzValue]

lemma smallParameterRoots_two (q : ℂ) : smallParameterRoots q 2 = -1 - q := by
  simp [smallParameterRoots, infinityRootConstant_two]
  ring

lemma smallParameter_gap_A (q : ℂ) : smallParameterRoots q 0 - smallParameterRoots q 2 =
    (1 + infinitySchwarzValue) * (1 + infinityPhase * q) := by
  rw [smallParameterRoots_zero, smallParameterRoots_two, infinityPhase_eq_one_sub_value]
  linear_combination q * infinityValue_square

lemma smallParameter_gap_C (q : ℂ) : smallParameterRoots q 0 - smallParameterRoots q 1 =
    -I * (Real.sqrt 3 : ℂ) * (1 - q) := by
  rw [smallParameterRoots_zero, smallParameterRoots_one]
  have h := radius_phase_coefficient
  rw [infinityPhase_eq_one_sub_value]
  linear_combination (1 - q) * h - (1 - q) * infinityValue_square

lemma smallParameter_hat_radicand (q : ℂ) (t : ℝ) :
    (smallParameterRoots q 1 - smallParameterRoots q 2) +
      (smallParameterRoots q 0 - smallParameterRoots q 1) * (t : ℂ) =
    infinityBase t + q * star (infinityBase t) := by
  rw [smallParameterRoots_zero, smallParameterRoots_one, smallParameterRoots_two]
  apply Complex.ext <;>
    simp [infinityBase, mul_re, mul_im, infinityValue_re, infinityValue_im,
      infinityPhase_re, infinityPhase_im] <;> ring

lemma infinityBase_phase_form (t : ℝ) : infinityBase t =
    1 + infinityPhase + (infinitySchwarzValue - infinityPhase) * (t : ℂ) := by
  apply Complex.ext <;>
    simp [infinityBase, mul_re, mul_im, infinityValue_re, infinityValue_im,
      infinityPhase_re, infinityPhase_im] <;> ring

lemma infinityBase_star_form (t : ℝ) : star (infinityBase t) =
    1 + infinitySchwarzValue + (infinityPhase - infinitySchwarzValue) * (t : ℂ) := by
  apply Complex.ext <;>
    simp [infinityBase, mul_re, mul_im, infinityValue_re, infinityValue_im,
      infinityPhase_re, infinityPhase_im] <;> ring

lemma smallParameter_J_radicand (q : ℂ) (t : ℝ) :
    (smallParameterRoots q 0 - smallParameterRoots q 1) -
      (smallParameterRoots q 0 - smallParameterRoots q 2) * (t : ℂ) =
    infinitySchwarzValue ^ 2 *
      (infinityBase t + (infinitySchwarzValue ^ 2 * q) * star (infinityBase t)) := by
  rw [smallParameterRoots_zero, smallParameterRoots_one, smallParameterRoots_two,
    infinityBase_star_form, infinityBase_phase_form, infinityPhase_eq_one_sub_value]
  have h4 : infinitySchwarzValue ^ 4 = -infinitySchwarzValue := by
    linear_combination infinitySchwarzValue * infinityValue_cube
  have h5 : infinitySchwarzValue ^ 5 = 1 - infinitySchwarzValue := by
    linear_combination infinitySchwarzValue ^ 2 * infinityValue_cube - infinityValue_square
  ring_nf
  simp only [h4, h5, infinityValue_cube, infinityValue_square]
  ring

lemma commonRadicand_narrow {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖infinityBase t + q * star (infinityBase t)‖ <
      2 * (infinityBase t + q * star (infinityBase t)).re := by
  have hb := infinityBase_norm_bounds ht
  have he : ‖q * star (infinityBase t)‖ ≤ 7 / 20 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg q]
  have hr := (abs_le.mp (abs_re_le_norm (q * star (infinityBase t)))).1
  have hn := norm_add_le (infinityBase t) (q * star (infinityBase t))
  simp only [add_re, infinityBase_re]
  linarith

lemma rotatedRoot_im_neg {w : ℂ} (hw : ‖w‖ < 2 * w.re) :
    (infinitySchwarzValue * sqrt w).im < 0 := by
  have hr : 0 < w.re := by linarith [norm_nonneg w]
  have ha := lowerSqrt_re_pos_of_re_pos hr
  have he := sqrt_re_square w
  have hn := sqrt_norm_square w
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq : (sqrt w).re ^ 2 > 3 * (sqrt w).im ^ 2 := by nlinarith
  have hv : (sqrt w).im < Real.sqrt 3 * (sqrt w).re := by
    by_contra! h
    have hp := mul_nonneg (Real.sqrt_nonneg 3) ha.le
    nlinarith [sq_nonneg ((sqrt w).im - Real.sqrt 3 * (sqrt w).re)]
  simp only [mul_im, infinityValue_re, infinityValue_im]
  linarith

lemma actual_smallParameterZeta {s : ℂ} (hs : 0 < s.im) :
    (smallParameterRoots (infinitySmallParameter s) 0 -
      smallParameterRoots (infinitySmallParameter s) 1) /
      (smallParameterRoots (infinitySmallParameter s) 0 -
        smallParameterRoots (infinitySmallParameter s) 2) = segmentZeta s := by
  have he (i j : Fin 3) : smallParameterRoots (infinitySmallParameter s) i -
      smallParameterRoots (infinitySmallParameter s) j =
      (cardanoRoot i s - cardanoRoot j s) / infinityScale s := by
    rw [sub_div, actual_scaled_root_small_parameter, actual_scaled_root_small_parameter]
    ring
  rw [he 0 1, he 0 2, div_div_div_cancel_right₀ (infinityScale_ne_zero s)]
  exact (segmentZeta_formula hs).symm

lemma smallParameter_gap_A_im_neg {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) :
    (smallParameterRoots q 0 - smallParameterRoots q 2).im < 0 := by
  have he := smallParameterRoots_gap_error (q := q) 0 2
  have hi := (abs_le.mp (abs_im_le_norm
    ((smallParameterRoots q 0 - smallParameterRoots q 2) -
      (infinityRootConstant 0 - infinityRootConstant 2)))).2
  have hh := hi.trans he
  rw [sub_im, infinityRootConstant_zero, infinityRootConstant_two] at hh
  change (smallParameterRoots q 0 - smallParameterRoots q 2).im -
    (infinitySchwarzValue - -1).im ≤ 2 * ‖q‖ at hh
  simp only [sub_im, neg_im, one_im, infinityValue_im] at hh
  simp only [sub_im]
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpos := Real.sqrt_nonneg 3
  nlinarith

/-- The actual lower-bank product has the calibrated negative-imaginary root. -/
lemma actual_smallParameter_J_root {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sqrt (smallParameterRoots (infinitySmallParameter s) 0 -
      smallParameterRoots (infinitySmallParameter s) 2) *
      lowerBankSqrt ((smallParameterRoots (infinitySmallParameter s) 0 -
        smallParameterRoots (infinitySmallParameter s) 1) /
        (smallParameterRoots (infinitySmallParameter s) 0 -
          smallParameterRoots (infinitySmallParameter s) 2) - (t : ℂ)) =
    infinitySchwarzValue * sqrt (infinityBase t +
      (infinitySchwarzValue ^ 2 * infinitySmallParameter s) * star (infinityBase t)) := by
  let q := infinitySmallParameter s
  let A := smallParameterRoots q 0 - smallParameterRoots q 2
  let C := smallParameterRoots q 0 - smallParameterRoots q 1
  have hq := (infinitySmallParameter_norm_lt hs hfive).le
  have hAr : 0 < A.re := (smallParameterRoots_right_gaps hq).1
  have hAi : A.im < 0 := smallParameter_gap_A_im_neg hq
  have hA : A ≠ 0 := by intro h; simp [h] at hAr
  have hzi : (C / A - (t : ℂ)).im < 0 := by
    have hz := actual_smallParameterZeta hs
    change C / A = segmentZeta s at hz
    rw [hz]
    simpa using segmentZeta_im_neg hs
  have hrot : ‖infinitySchwarzValue ^ 2 * q‖ ≤ 1 / 5 := by
    simpa only [norm_mul, norm_pow, infinityValue_norm, one_pow, one_mul] using hq
  have hri := rotatedRoot_im_neg (commonRadicand_narrow hrot ht)
  have hli : (sqrt A * sqrt (C / A - (t : ℂ))).im < 0 := by
    rw [mul_im]
    exact add_neg (mul_neg_of_pos_of_neg (lowerSqrt_re_pos_of_re_pos hAr)
      (sqrt_im_neg_of_im_neg hzi))
      (mul_neg_of_neg_of_pos (sqrt_im_neg_of_im_neg hAi) (sqrt_re_pos_of_im_ne hzi.ne))
  have hsquare : (sqrt A * sqrt (C / A - (t : ℂ))) ^ 2 =
      (infinitySchwarzValue * sqrt (infinityBase t +
        (infinitySchwarzValue ^ 2 * q) * star (infinityBase t))) ^ 2 := by
    rw [mul_pow, mul_pow, lowerSqrt_square, lowerSqrt_square, lowerSqrt_square,
      ← smallParameter_J_radicand q t]
    change A * (C / A - (t : ℂ)) = C - A * (t : ℂ)
    field_simp
  rw [← sqrt_eq_lowerBank hzi]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsquare with h | h
  · exact h
  · have hi := congrArg Complex.im h
    simp only [neg_im] at hi
    linarith

lemma smallParameter_hat_integral {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) :
    rightKernelIntegral (smallParameterRoots q 1 - smallParameterRoots q 2,
      smallParameterRoots q 0 - smallParameterRoots q 1) = infinityCommonKernel q := by
  unfold rightKernelIntegral infinityCommonKernel
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  dsimp only
  rw [smallParameter_hat_radicand,
    rightSqrt_eq (infinityCommonRadicand_re_pos hq ht').le]

lemma actual_smallParameter_J_integral {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    rightSqrt (smallParameterRoots (infinitySmallParameter s) 0 -
      smallParameterRoots (infinitySmallParameter s) 2) *
      lowerKernelIntegral ((smallParameterRoots (infinitySmallParameter s) 0 -
        smallParameterRoots (infinitySmallParameter s) 1) /
        (smallParameterRoots (infinitySmallParameter s) 0 -
          smallParameterRoots (infinitySmallParameter s) 2)) =
      infinitySchwarzValue * infinityCommonKernel
        (infinitySchwarzValue ^ 2 * infinitySmallParameter s) := by
  have hq := (infinitySmallParameter_norm_lt hs hfive).le
  rw [rightSqrt_eq (smallParameterRoots_right_gaps hq).1.le]
  unfold lowerKernelIntegral infinityCommonKernel
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  dsimp only
  calc
    _ = (segmentWeight t : ℂ) *
        (sqrt (smallParameterRoots (infinitySmallParameter s) 0 -
          smallParameterRoots (infinitySmallParameter s) 2) *
          lowerBankSqrt ((smallParameterRoots (infinitySmallParameter s) 0 -
            smallParameterRoots (infinitySmallParameter s) 1) /
            (smallParameterRoots (infinitySmallParameter s) 0 -
              smallParameterRoots (infinitySmallParameter s) 2) - (t : ℂ))) := by ring
    _ = _ := by rw [actual_smallParameter_J_root hs hfive ht']; ring

/-- The genuine two period kernels share one normalized analytic moment function. -/
theorem actualSchwarz_commonKernel {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    globalOriginalSchwarz s =
      infinitySchwarzValue * (1 - infinitySmallParameter s) ^ 2 *
        infinityNormalizedKernel (infinitySmallParameter s) /
        ((1 + infinityPhase * infinitySmallParameter s) ^ 2 *
          infinityNormalizedKernel (infinitySchwarzValue ^ 2 * infinitySmallParameter s)) := by
  let q := infinitySmallParameter s
  let k : ℂ := -2 * I / (Real.sqrt 3 : ℂ)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')
  have hq := (infinitySmallParameter_norm_lt hs hfive).le
  have hJI := actual_smallParameter_J_integral hs hfive
  change rightSqrt (smallParameterRoots q 0 - smallParameterRoots q 2) *
    lowerKernelIntegral ((smallParameterRoots q 0 - smallParameterRoots q 1) /
      (smallParameterRoots q 0 - smallParameterRoots q 2)) = _ at hJI
  have hJ : normalizedJShape (smallParameterRoots q) =
      k * (smallParameterRoots q 0 - smallParameterRoots q 2) ^ 2 *
        (infinitySchwarzValue * infinityCommonKernel (infinitySchwarzValue ^ 2 * q)) := by
    unfold normalizedJShape
    rw [mul_assoc, hJI]
  have hH : normalizedHatShape (smallParameterRoots q) =
      k * (smallParameterRoots q 0 - smallParameterRoots q 1) ^ 2 *
        infinityCommonKernel q := by
    unfold normalizedHatShape
    rw [smallParameter_hat_integral hq]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  let d : ℂ := k * 3 * infinitySchwarzValue ^ 2
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero hk (by norm_num))
    (pow_ne_zero _ infinityValue_ne_zero)
  have hnum : k * (smallParameterRoots q 0 - smallParameterRoots q 1) ^ 2 *
      infinityCommonKernel q = d *
        (infinitySchwarzValue * (1 - q) ^ 2 * infinityCommonKernel q) := by
    rw [smallParameter_gap_C, mul_pow, mul_pow, neg_sq, I_sq, h3]
    dsimp [d]
    linear_combination -3 * k * (1 - q) ^ 2 * infinityCommonKernel q * infinityValue_cube
  have hden : k * (smallParameterRoots q 0 - smallParameterRoots q 2) ^ 2 *
      (infinitySchwarzValue * infinityCommonKernel (infinitySchwarzValue ^ 2 * q)) =
      d * ((1 + infinityPhase * q) ^ 2 *
        infinityCommonKernel (infinitySchwarzValue ^ 2 * q)) := by
    rw [smallParameter_gap_A, mul_pow, infinityGap_square]
    dsimp [d]
    ring
  rw [actualSchwarz_smallParameter hs hfive, smallParameterSchwarz, hJ, hH,
    hnum, hden, mul_div_mul_left _ _ hd]
  have hm : ((infinityMoment 0).re : ℂ) ≠ 0 := by
    exact_mod_cast (show (infinityMoment 0).re ≠ 0 by
      linarith [infinityMoment_zero_re_lower])
  change infinitySchwarzValue * (1 - q) ^ 2 * infinityCommonKernel q /
    ((1 + infinityPhase * q) ^ 2 * infinityCommonKernel (infinitySchwarzValue ^ 2 * q)) =
    infinitySchwarzValue * (1 - q) ^ 2 *
      (infinityCommonKernel q / ((infinityMoment 0).re : ℂ)) /
      ((1 + infinityPhase * q) ^ 2 *
        (infinityCommonKernel (infinitySchwarzValue ^ 2 * q) / ((infinityMoment 0).re : ℂ)))
  simp only [← mul_div_assoc, div_div_div_cancel_right₀ hm]

lemma actualSchwarz_perturbedQuotient {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    globalOriginalSchwarz s = radiusPerturbedQuotient
      (infinityPhase * infinitySmallParameter s) infinityLinearSlope
      (infinityNormalizedKernel (infinitySchwarzValue ^ 2 * infinitySmallParameter s) - 1 +
        (infinityLinearSlope : ℂ) * (infinityPhase * infinitySmallParameter s))
      (infinityNormalizedKernel (infinitySmallParameter s) - 1 -
        (infinityLinearSlope : ℂ) * infinitySmallParameter s) := by
  have hb : infinitySchwarzValue * infinityPhase = 1 := by
    exact inv_mul_cancel₀ infinityPhase_ne_zero
  have he : infinitySchwarzValue ^ 2 = -infinityPhase := by
    rw [infinityValue_square, infinityPhase_eq_one_sub_value]
    ring
  rw [actualSchwarz_commonKernel hs hfive, radiusPerturbedQuotient]
  simp only [he]
  have hq : infinitySchwarzValue * (infinityPhase * infinitySmallParameter s) =
      infinitySmallParameter s := by rw [← mul_assoc, hb, one_mul]
  have hn : 1 + (infinityLinearSlope : ℂ) * infinitySchwarzValue *
      (infinityPhase * infinitySmallParameter s) +
      (infinityNormalizedKernel (infinitySmallParameter s) - 1 -
        (infinityLinearSlope : ℂ) * infinitySmallParameter s) =
      infinityNormalizedKernel (infinitySmallParameter s) := by
    rw [mul_assoc, hq]
    ring
  rw [hn, hq]
  congr 1
  ring

/-- The original fixed radius5 bound, uniformly on the entire upper half plane. -/
theorem actual_radius_five_schwarz {s : ℂ} (hs : 0 < s.im) (hfive : 5 ≤ ‖s‖) :
    (globalOriginalSchwarz s).im < -2 / 5 := by
  have hq := (infinitySmallParameter_norm_lt hs hfive).le
  have hz : ‖infinityPhase * infinitySmallParameter s‖ ≤ 1 / 5 := by
    simpa only [norm_mul, infinityPhase_norm, one_mul] using hq
  have hrot : ‖infinitySchwarzValue ^ 2 * infinitySmallParameter s‖ ≤ 1 / 5 := by
    simpa only [norm_mul, norm_pow, infinityValue_norm, one_pow, one_mul] using hq
  have he : infinitySchwarzValue ^ 2 * infinitySmallParameter s =
      -(infinityPhase * infinitySmallParameter s) := by
    rw [infinityValue_square, infinityPhase_eq_one_sub_value]
    ring
  have he0 := infinityNormalizedKernel_error hrot
  have he1 := infinityNormalizedKernel_error hq
  rw [he] at he0
  have he0' : ‖infinityNormalizedKernel (infinitySchwarzValue ^ 2 *
      infinitySmallParameter s) - 1 + (infinityLinearSlope : ℂ) *
      (infinityPhase * infinitySmallParameter s)‖ ≤ 251 / 40000 := by
    simpa only [he, mul_neg, sub_neg_eq_add] using he0
  rw [actualSchwarz_perturbedQuotient hs hfive]
  exact radiusPerturbedQuotient_im_lt hz (actualRotatedSmallParameter_cone hs)
    infinityLinearSlope_bounds he0' he1

/-- The strict printed exterior is a direct corollary, with its constants intact. -/
theorem actual_radius_five_exterior {s : ℂ} (hs : 0 < s.im) (hfive : 5 < ‖s‖) :
    (globalOriginalSchwarz s).im < -2 / 5 :=
  actual_radius_five_schwarz hs hfive.le

/-- Hence the complementary Schwarz strip lies strictly inside radius5. -/
theorem actual_schwarz_strip_radius {s : ℂ} (hs : 0 < s.im)
    (hstrip : -2 / 5 ≤ (globalOriginalSchwarz s).im) : ‖s‖ < 5 := by
  by_contra! hn
  exact (not_lt_of_ge hstrip) (actual_radius_five_schwarz hs hn)

end WP.Analysis.PainleveRadiusFive
