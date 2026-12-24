import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleCoefficient
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Geometry of the SAME explicit downward saddle contour, without RH data assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric Topology
open scoped Topology ComplexConjugate

lemma saddlePDeriv_mul_nonneg (q : ℝ) : 0 ≤ q * saddlePDeriv q := by
  have hd := saddleD_ge_one q
  have hp := saddleP_ge_one q
  unfold saddlePDeriv
  have he : q * (q * (1 + ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q) /
      saddleP q) = q ^ 2 *
        (1 + ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q) / saddleP q := by ring
  rw [he]
  positivity

lemma saddleContour_im_hasDerivAt (a q : ℝ) :
    HasDerivAt (fun t : ℝ => (saddleContour a t).im)
      (-6 * a * (saddleP q + q * saddlePDeriv q)) q := by
  have he : (fun t : ℝ => (saddleContour a t).im) =
      fun t => -6 * a * saddleP t * t := funext (saddleContour_im a)
  rw [he]
  apply (((saddleP_hasDerivAt q).const_mul (-6 * a)).mul (hasDerivAt_id q)).congr_deriv
  simp only [id_eq]
  ring

lemma saddleContour_im_strictAnti {a : ℝ} (ha : 0 < a) :
    StrictAnti (fun q : ℝ => (saddleContour a q).im) := by
  apply strictAnti_of_hasDerivAt_neg (saddleContour_im_hasDerivAt a)
  intro q
  have hp := saddleP_ge_one q
  have hqp := saddlePDeriv_mul_nonneg q
  exact mul_neg_of_neg_of_pos (by nlinarith : -6 * a < 0) (by linarith)

lemma saddleContour_injective {a : ℝ} (ha : 0 < a) : Function.Injective (saddleContour a) := by
  intro q r h
  exact (saddleContour_im_strictAnti ha).injective (congrArg Complex.im h)

lemma saddleContour_continuous (a : ℝ) : Continuous (saddleContour a) := by
  exact continuous_iff_continuousAt.mpr fun q => (saddleContour_hasDerivAt a q).continuousAt

lemma saddleContour_norm_lower {a : ℝ} (ha : 0 < a) (q : ℝ) :
    6 * a * |q| ≤ ‖saddleContour a q‖ := by
  have hp := saddleP_ge_one q
  have he : |(saddleContour a q).im| = 6 * a * saddleP q * |q| := by
    rw [saddleContour_im, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ saddleP q), abs_of_pos ha]
    norm_num
  have hh := abs_im_le_norm (saddleContour a q)
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * a) (abs_nonneg q))
  nlinarith only [hh, hm]

/-- Genuine properness of the original parameterized contour. -/
theorem saddleContour_isProperMap {a : ℝ} (ha : 0 < a) : IsProperMap (saddleContour a) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨saddleContour_continuous a, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  apply (isCompact_closedBall (0 : ℝ) (R / (6 * a))).of_isClosed_subset
    (hK.isClosed.preimage (saddleContour_continuous a))
  intro q hq
  have hbound : ‖saddleContour a q‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hR hq
  rw [mem_closedBall, Real.dist_eq, sub_zero]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * a)).mpr
    (by nlinarith [saddleContour_norm_lower ha q])

lemma saddleContour_isClosed_range {a : ℝ} (ha : 0 < a) :
    IsClosed (range (saddleContour a)) := (saddleContour_isProperMap ha).isClosed_range

lemma saddleContour_isClosedEmbedding {a : ℝ} (ha : 0 < a) :
    IsClosedEmbedding (saddleContour a) := by
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨saddleContour_continuous a, saddleContour_injective ha,
      (saddleContour_isProperMap ha).isClosedMap⟩

lemma saddleContourDeriv_ne_zero {a : ℝ} (ha : 0 < a) (q : ℝ) :
    saddleContourDeriv a q ≠ 0 := by
  have hp := saddleP_ge_one q
  have hqp := saddlePDeriv_mul_nonneg q
  have him : (saddleContourDeriv a q).im = -6 * a *
      (saddleP q + q * saddlePDeriv q) := by
    simp [saddleContourDeriv, saddleV, Complex.mul_im, Complex.mul_re]
    ring
  intro he
  rw [he, Complex.zero_im] at him
  have hh : -6 * a * (saddleP q + q * saddlePDeriv q) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith : -6 * a < 0) (by linarith)
  linarith

lemma saddleD_even (q : ℝ) : saddleD (-q) = saddleD q := by
  simp only [saddleD, show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring]
lemma saddleP_even (q : ℝ) : saddleP (-q) = saddleP q := by simp [saddleP, saddleD_even]

def saddleEndSlope : ℝ := Real.sqrt (1 + Real.sqrt (16 / 5 : ℝ) / 2)

lemma saddleD_ratio_tendsto :
    Tendsto (fun q : ℝ => saddleD q / q ^ 2) atTop (𝓝 (Real.sqrt (16 / 5 : ℝ))) := by
  have hi : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
    (((hi.pow 4).add ((hi.pow 2).const_mul (8 / 3 : ℝ))).add_const (16 / 5 : ℝ))
  norm_num only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have he : q⁻¹ ^ 4 + (8 / 3 : ℝ) * q⁻¹ ^ 2 + 16 / 5 =
      (1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4) / (q ^ 2) ^ 2 := by
    field_simp
  dsimp only [Function.comp_def]
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (sq_nonneg q)]
  rfl

lemma saddleP_ratio_tendsto :
    Tendsto (fun q : ℝ => saddleP q / q) atTop (𝓝 saddleEndSlope) := by
  have hi : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((((hi.pow 2).const_mul (1 / 2 : ℝ)).const_add 1).add (saddleD_ratio_tendsto.div_const 2))
  norm_num only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have he : 1 + (1 / 2 : ℝ) * q⁻¹ ^ 2 + (saddleD q / q ^ 2) / 2 =
      (q ^ 2 + 1 / 2 + saddleD q / 2) / q ^ 2 := by field_simp
  dsimp only [Function.comp_def]
  rw [he, Real.sqrt_div (by have := saddleD_ge_one q; positivity),
    Real.sqrt_sq_eq_abs, abs_of_pos hq]
  rfl

lemma saddleContour_ratio_tendsto (a : ℝ) :
    Tendsto (fun q : ℝ => saddleContour a q / (q : ℂ) ^ 2) atTop
      (𝓝 (3 * (a : ℂ) * ((saddleEndSlope : ℂ) - I) ^ 2)) := by
  have hp := Complex.continuous_ofReal.continuousAt.tendsto.comp saddleP_ratio_tendsto
  have hi : Tendsto (fun q : ℝ => (q : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0))
  have hh := (((hp.sub_const I).pow 2).const_mul (3 * (a : ℂ))).sub
    ((hi.pow 2).const_mul (2 * (a : ℂ)))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  dsimp only [Function.comp_def]
  rw [saddleContour, saddleV, Complex.ofReal_div]
  field_simp

lemma saddleEndSlope_sq : saddleEndSlope ^ 2 = 1 + Real.sqrt (16 / 5 : ℝ) / 2 := by
  exact Real.sq_sqrt (by positivity)

lemma saddleEndSlope_pos : 0 < saddleEndSlope := by
  unfold saddleEndSlope
  positivity

lemma saddleEndSlope_cot :
    saddleEndSlope * Real.sin (Real.pi / 5) = Real.cos (Real.pi / 5) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hd : Real.sqrt (16 / 5 : ℝ) = 4 / Real.sqrt 5 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  have hc : 0 < Real.cos (Real.pi / 5) := by rw [Real.cos_pi_div_five]; positivity
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have he : (saddleEndSlope * Real.sin (Real.pi / 5)) ^ 2 =
      Real.cos (Real.pi / 5) ^ 2 := by
    rw [mul_pow, saddleEndSlope_sq, hd,
      show Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 5)], Real.cos_pi_div_five]
    field_simp
    nlinarith [show Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 by
      rw [pow_succ, h5]]
  have hh := mul_pos saddleEndSlope_pos hs
  nlinarith only [he, hh, hc]

lemma saddleEndSlope_exp :
    (saddleEndSlope : ℂ) - I = Complex.ofReal ((Real.sin (Real.pi / 5))⁻¹) *
      Complex.exp (-((Real.pi / 5 : ℝ) : ℂ) * I) := by
  have hs : Real.sin (Real.pi / 5) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hr : (Complex.exp (-((Real.pi / 5 : ℝ) : ℂ) * I)).re =
      Real.cos (Real.pi / 5) := by
    simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, neg_zero, mul_one, add_zero,
      Real.exp_zero, one_mul, Real.cos_neg]
  have hi : (Complex.exp (-((Real.pi / 5 : ℝ) : ℂ) * I)).im =
      -Real.sin (Real.pi / 5) := by
    simp only [Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, neg_zero, mul_one, add_zero,
      Real.exp_zero, one_mul, Real.sin_neg]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, hr]
    field_simp
    nlinarith only [saddleEndSlope_cot]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hi, zero_mul, add_zero]
    field_simp

lemma saddleContour_end_arg {a : ℝ} (ha : 0 < a) :
    Complex.arg (3 * (a : ℂ) * ((saddleEndSlope : ℂ) - I) ^ 2) = -2 * Real.pi / 5 := by
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have he : 3 * (a : ℂ) * ((saddleEndSlope : ℂ) - I) ^ 2 =
      ((3 * a * (Real.sin (Real.pi / 5))⁻¹ ^ 2 : ℝ) : ℂ) *
        Complex.exp (((-2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
    let r : ℝ := (Real.sin (Real.pi / 5))⁻¹
    have hscalar : ((3 * a * r ^ 2 : ℝ) : ℂ) = 3 * (a : ℂ) * (r : ℂ) ^ 2 := by
      push_cast
      rfl
    rw [saddleEndSlope_exp, mul_pow, ← Complex.exp_nat_mul]
    change 3 * (a : ℂ) * ((r : ℂ) ^ 2 *
      Complex.exp (2 * (-((Real.pi / 5 : ℝ) : ℂ) * I))) = _
    have hexp : Complex.exp (2 * (-((Real.pi / 5 : ℝ) : ℂ) * I)) =
        Complex.exp (((-2 * Real.pi / 5 : ℝ) : ℂ) * I) := by
      congr 1
      push_cast
      ring
    rw [hexp, hscalar]
    ring
  rw [he, Complex.arg_real_mul _ (by positivity)]
  have hl := congrArg Complex.im (Complex.log_exp
    (x := (((-2 * Real.pi / 5 : ℝ) : ℂ) * I))
    (by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]; linarith [Real.pi_pos])
    (by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero]; linarith [Real.pi_pos]))
  simpa only [Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero] using hl

lemma saddleContour_end_slit {a : ℝ} (ha : 0 < a) :
    3 * (a : ℂ) * ((saddleEndSlope : ℂ) - I) ^ 2 ∈ Complex.slitPlane := by
  have he : (3 * (a : ℂ) * ((saddleEndSlope : ℂ) - I) ^ 2).re =
      3 * a * (saddleEndSlope ^ 2 - 1) := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  left
  rw [he, saddleEndSlope_sq]
  have hd : 0 < Real.sqrt (16 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [mul_pos (by positivity : (0 : ℝ) < 3 * a) hd]

/-- The actual SAME downward curve has the printed lower endpoint angle. -/
theorem saddleContour_arg_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q : ℝ => Complex.arg (saddleContour a q)) atTop (𝓝 (-2 * Real.pi / 5)) := by
  have hh := (Complex.continuousAt_arg (saddleContour_end_slit ha)).tendsto.comp
    (saddleContour_ratio_tendsto a)
  rw [saddleContour_end_arg ha] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  dsimp only [Function.comp_def]
  rw [← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.arg_mul_real (inv_pos.mpr (sq_pos_of_pos hq))]

lemma saddleContour_conj (a q : ℝ) :
    saddleContour a (-q) = conj (saddleContour a q) := by
  apply Complex.ext
  · simp [saddleContour_re, saddleD_even]
  · simp [saddleContour_im, saddleP_even]

/-- The actual SAME curve has the printed upper endpoint angle at its initial end. -/
theorem saddleContour_arg_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q : ℝ => Complex.arg (saddleContour a q)) atBot (𝓝 (2 * Real.pi / 5)) := by
  have hh := (saddleContour_arg_atTop ha).comp tendsto_neg_atBot_atTop
  have he (q : ℝ) : Complex.arg (saddleContour a (-q)) = -Complex.arg (saddleContour a q) := by
    rw [saddleContour_conj, Complex.arg_conj]
    have hs : saddleContour a q ∈ Complex.slitPlane :=
      Or.inl (ha.trans_le (saddleContour_re_lower ha q))
    split_ifs with h
    · exact False.elim ((Complex.mem_slitPlane_iff_arg.mp hs).1 h)
    · rfl
  simp only [Function.comp_def, he] at hh
  convert! hh.neg using 1 <;> ring

end WP.Analysis.PainleveKapaevSaddleActual
