import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour

/-! Dominated convergence for the genuine Kapaev saddle contour integral, in the real a tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric MeasureTheory
open scoped Topology

def actualSaddleIntegrand (a q : ℝ) : ℂ :=
  Complex.exp (2 * kapaevG a (saddleContour a q)) * deriv (saddleContour a) q

def actualSaddleIntegral (a : ℝ) : ℂ := ∫ q : ℝ, actualSaddleIntegrand a q

def saddleScaledDensity (t u : ℝ) : ℂ :=
  (Real.exp (-2 * u ^ 2 * saddleDecay (u / t)) : ℂ) * saddleContourDeriv 1 (u / t)

def saddleGaussianBound (u : ℝ) : ℝ :=
  90 * (1 + |u|) * Real.exp (-(288 / 5 : ℝ) * u ^ 2)

lemma saddleCore_continuous : Continuous saddleCore := by
  unfold saddleCore
  fun_prop

lemma actualSaddleIntegrand_eq {a : ℝ} (ha : 0 < a) (q : ℝ) :
    actualSaddleIntegrand a q =
      (Real.exp (2 * saddleScale a * saddleCore q) : ℂ) * saddleContourDeriv a q := by
  rw [actualSaddleIntegrand, (saddleContour_hasDerivAt a q).deriv, kapaevG_contour ha]
  norm_cast
  simp only [mul_assoc]

lemma saddleContourDeriv_scale (a q : ℝ) :
    saddleContourDeriv a q = (a : ℂ) * saddleContourDeriv 1 q := by
  dsimp [saddleContourDeriv]
  ring

lemma polynomialGaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : ℝ => (1 + |u|) * Real.exp (-b * u ^ 2)) := by
  have h0 := integrable_exp_neg_mul_sq hb
  have h1 := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 1) (by norm_num)).norm
  convert! h0.add h1 using 1
  ext u
  simp only [Pi.add_apply, Real.rpow_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  ring

lemma saddleGaussianBound_integrable : Integrable saddleGaussianBound := by
  convert! (polynomialGaussian_integrable (b := (288 / 5 : ℝ)) (by norm_num)).const_mul 90
    using 1
  ext u
  dsimp [saddleGaussianBound]
  ring

lemma saddleScaledDensity_continuous (t : ℝ) : Continuous (saddleScaledDensity t) := by
  unfold saddleScaledDensity
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ((continuous_pow 2 |>.const_mul (-2)).mul
      (saddleDecay_continuous.comp (continuous_id.div_const t))))).mul
    ((saddleContourDeriv_continuous 1).comp (continuous_id.div_const t))

lemma saddleScaledDensity_bound {t : ℝ} (ht : 1 ≤ t) (u : ℝ) :
    ‖saddleScaledDensity t u‖ ≤ saddleGaussianBound u := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hq : |u / t| ≤ |u| := by
    rw [abs_div, abs_of_pos ht0]
    exact (div_le_iff₀ ht0).mpr (by nlinarith [abs_nonneg u])
  have hd := saddleDecay_lower (u / t)
  have he : Real.exp (-2 * u ^ 2 * saddleDecay (u / t)) ≤
      Real.exp (-(288 / 5 : ℝ) * u ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg u)]
  rw [saddleScaledDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(288 / 5 : ℝ) * u ^ 2) * (90 * (1 + |u / t|)) := by
      apply mul_le_mul he (by simpa only [mul_one] using
        saddleContourDeriv_bound (a := 1) (by norm_num) (u / t)) (norm_nonneg _)
        (Real.exp_pos _).le
    _ ≤ Real.exp (-(288 / 5 : ℝ) * u ^ 2) * (90 * (1 + |u|)) := by gcongr
    _ = _ := by dsimp [saddleGaussianBound]; ring

lemma saddleScaledDensity_tendsto (u : ℝ) :
    Tendsto (fun t : ℝ => saddleScaledDensity t u) atTop
      (𝓝 ((Real.exp (-72 * u ^ 2) : ℂ) * (-6 * I))) := by
  have hq : Tendsto (fun t : ℝ => u / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul u
  have hdec := saddleDecay_continuous.continuousAt.tendsto.comp hq
  have hder := (saddleContourDeriv_continuous 1).continuousAt.tendsto.comp hq
  rw [saddleDecay_zero] at hdec
  rw [saddleContourDeriv_zero] at hder
  have he := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_exp.continuousAt.tendsto).comp (hdec.const_mul (-2 * u ^ 2)))
  convert! he.mul hder using 1
  congr 2 <;> norm_num
  ring

/-- A genuine scaled-contour DCT; it does not assert a Riemann-Hilbert or Stokes identification. -/
theorem saddleScaledIntegral_tendsto :
    Tendsto (fun t : ℝ => ∫ u : ℝ, saddleScaledDensity t u) atTop
      (𝓝 ((Real.sqrt (Real.pi / 72) : ℂ) * (-6 * I))) := by
  have hh := tendsto_integral_filter_of_dominated_convergence saddleGaussianBound
    (Eventually.of_forall (fun t => (saddleScaledDensity_continuous t).aestronglyMeasurable))
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact ae_of_all _ (saddleScaledDensity_bound ht))
    saddleGaussianBound_integrable (ae_of_all _ saddleScaledDensity_tendsto)
  have heq : (∫ u : ℝ, (Real.exp (-72 * u ^ 2) : ℂ) * (-6 * I)) =
      (Real.sqrt (Real.pi / 72) : ℂ) * (-6 * I) := by
    rw [integral_mul_const]
    congr 1
    calc
      _ = Complex.ofReal (∫ u : ℝ, Real.exp (-72 * u ^ 2)) := integral_complex_ofReal
      _ = _ := by rw [integral_gaussian]
  simpa only [heq] using hh

def saddleWidth (a : ℝ) : ℝ := Real.sqrt (saddleScale a)

lemma saddleWidth_pos {a : ℝ} (ha : 0 < a) : 0 < saddleWidth a :=
  Real.sqrt_pos.mpr (saddleScale_pos ha)

lemma saddleWidth_sq {a : ℝ} (ha : 0 < a) : saddleWidth a ^ 2 = saddleScale a :=
  Real.sq_sqrt (saddleScale_pos ha).le

lemma saddleWidth_ge {a : ℝ} (ha : 1 ≤ a) : a ≤ saddleWidth a := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hs : 1 ≤ Real.sqrt (3 * a) := Real.one_le_sqrt.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg a)
  have hh := saddleWidth_sq ha0
  have hp := saddleWidth_pos ha0
  dsimp [saddleScale] at hh
  nlinarith only [hmul, hh, hp, ha0]

lemma saddleWidth_tendsto : Tendsto saddleWidth atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  exact saddleWidth_ge ha

lemma saddleScaledDensity_bound_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ‖saddleScaledDensity t u‖ ≤ (1 + t⁻¹) * saddleGaussianBound u := by
  have hd := saddleDecay_lower (u / t)
  have he : Real.exp (-2 * u ^ 2 * saddleDecay (u / t)) ≤
      Real.exp (-(288 / 5 : ℝ) * u ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg u)]
  rw [saddleScaledDensity, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(288 / 5 : ℝ) * u ^ 2) * (90 * (1 + |u / t|)) := by
      apply mul_le_mul he (by simpa only [mul_one] using
        saddleContourDeriv_bound (a := 1) (by norm_num) (u / t)) (norm_nonneg _)
        (Real.exp_pos _).le
    _ ≤ Real.exp (-(288 / 5 : ℝ) * u ^ 2) *
        (90 * ((1 + t⁻¹) * (1 + |u|))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [abs_div, abs_of_pos ht, div_eq_mul_inv]
      nlinarith [abs_nonneg u, inv_pos.mpr ht]
    _ = _ := by dsimp [saddleGaussianBound]; ring

lemma saddleScaledDensity_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (saddleScaledDensity t) := by
  exact (saddleGaussianBound_integrable.const_mul (1 + t⁻¹)).mono'
    (saddleScaledDensity_continuous t).aestronglyMeasurable
    (ae_of_all _ (saddleScaledDensity_bound_pos ht))

lemma actualSaddleIntegrand_scaled {a : ℝ} (ha : 0 < a) (u : ℝ) :
    actualSaddleIntegrand a (u / saddleWidth a) =
      (a : ℂ) * Complex.exp (2 * kapaevG a a) * saddleScaledDensity (saddleWidth a) u := by
  have hw := saddleWidth_pos ha
  have hw2 := saddleWidth_sq ha
  have hphase : 2 * saddleScale a * saddleCore (u / saddleWidth a) =
      2 * saddleScale a * saddleCore 0 - 2 * u ^ 2 * saddleDecay (u / saddleWidth a) := by
    calc
      _ = 2 * saddleScale a * saddleCore 0 +
          2 * saddleScale a * (saddleCore (u / saddleWidth a) - saddleCore 0) := by ring
      _ = 2 * saddleScale a * saddleCore 0 -
          2 * saddleScale a * (u / saddleWidth a) ^ 2 * saddleDecay (u / saddleWidth a) := by
        rw [saddleCore_exact]; ring
      _ = _ := by rw [← hw2]; field_simp
  rw [actualSaddleIntegrand_eq ha, hphase, Real.exp_sub,
    saddleContourDeriv_scale, kapaevG_saddle ha]
  unfold saddleScaledDensity
  rw [saddleCore_zero]
  simp only [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  rw [show (2 : ℂ) * (-(24 / 5 : ℂ) * (saddleScale a : ℂ)) =
    ((2 * saddleScale a * (-(24 / 5 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast
  simp only [neg_mul, Complex.exp_neg]
  ring

/-- This is actual integrability of the original g/contour derivative, not a field. -/
theorem actualSaddleIntegrand_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (actualSaddleIntegrand a) := by
  apply (integrable_comp_div_iff (actualSaddleIntegrand a) (saddleWidth_pos ha).ne').mp
  have h := (saddleScaledDensity_integrable (saddleWidth_pos ha)).const_mul
    ((a : ℂ) * Complex.exp (2 * kapaevG a a))
  exact h.congr (ae_of_all _ (fun u => (actualSaddleIntegrand_scaled ha u).symm))

lemma actualSaddleIntegral_scaled {a : ℝ} (ha : 0 < a) :
    ((saddleWidth a / a : ℝ) : ℂ) * Complex.exp (-2 * kapaevG a a) *
      actualSaddleIntegral a = ∫ u : ℝ, saddleScaledDensity (saddleWidth a) u := by
  have hw := saddleWidth_pos ha
  have hi := Measure.integral_comp_div (actualSaddleIntegrand a) (saddleWidth a)
  have hfun : (fun u : ℝ => actualSaddleIntegrand a (u / saddleWidth a)) =
      fun u => ((a : ℂ) * Complex.exp (2 * kapaevG a a)) *
        saddleScaledDensity (saddleWidth a) u :=
    funext (actualSaddleIntegrand_scaled ha)
  rw [hfun, integral_const_mul, abs_of_pos hw] at hi
  change (a : ℂ) * Complex.exp (2 * kapaevG a a) *
      (∫ u : ℝ, saddleScaledDensity (saddleWidth a) u) =
        (saddleWidth a : ℂ) * actualSaddleIntegral a at hi
  have he : Complex.exp (-2 * kapaevG a a) * Complex.exp (2 * kapaevG a a) = 1 := by
    rw [← Complex.exp_add]
    convert! Complex.exp_zero using 1
    ring
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  apply (mul_left_cancel₀ (mul_ne_zero ha0 (Complex.exp_ne_zero (2 * kapaevG a a))))
  rw [hi, Complex.ofReal_div]
  simp only [neg_mul] at he ⊢
  field_simp
  linear_combination (saddleWidth a : ℂ) * actualSaddleIntegral a * he

/-- Real-axis leading asymptotics for the actual integral, first in the intrinsic width scale. -/
theorem actualSaddleIntegral_width_tendsto :
    Tendsto (fun a : ℝ => ((saddleWidth a / a : ℝ) : ℂ) *
      Complex.exp (-2 * kapaevG a a) * actualSaddleIntegral a) atTop
        (𝓝 ((Real.sqrt (Real.pi / 72) : ℂ) * (-6 * I))) := by
  apply (saddleScaledIntegral_tendsto.comp saddleWidth_tendsto).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (actualSaddleIntegral_scaled ha).symm

lemma saddleWidth_ratio {a : ℝ} (ha : 0 < a) :
    saddleWidth a / a = (3 : ℝ) ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) := by
  have he : Real.sqrt (Real.sqrt (3 * a)) =
      (3 : ℝ) ^ (1 / 4 : ℝ) * a ^ (1 / 4 : ℝ) := by
    calc
      _ = (3 * a) ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
        rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * a)]
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      _ = _ := by
        rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) ha.le]
  unfold saddleWidth saddleScale
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  rw [show a * Real.sqrt (Real.sqrt (3 * a)) / a = Real.sqrt (Real.sqrt (3 * a)) by
    field_simp]
  exact he

lemma saddle_gaussian_constant :
    ((Real.rpow 3 (1 / 4 : ℝ) : ℂ))⁻¹ *
      ((Real.sqrt (Real.pi / 72) : ℂ) * (-6 * I)) =
        -I * (Real.sqrt Real.pi : ℂ) /
          ((Real.sqrt 2 : ℂ) * (Real.rpow 3 (1 / 4 : ℝ) : ℂ)) := by
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs72 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72)
  have h72 : Real.sqrt 72 = 6 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 72, Real.sqrt_nonneg 2]
  rw [Real.sqrt_div Real.pi_pos.le, h72]
  push_cast
  ring

/-- The exact leading constant of the actual g-integral, with the downward orientation. -/
theorem actualSaddleIntegral_leading :
    Tendsto (fun a : ℝ => (Real.rpow a (1 / 4 : ℝ) : ℂ) *
      Complex.exp (-2 * kapaevG a a) * actualSaddleIntegral a) atTop
        (𝓝 (-I * (Real.sqrt Real.pi : ℂ) /
          ((Real.sqrt 2 : ℂ) * (Real.rpow 3 (1 / 4 : ℝ) : ℂ)))) := by
  have ht := actualSaddleIntegral_width_tendsto.const_mul
    ((Real.rpow 3 (1 / 4 : ℝ) : ℂ))⁻¹
  rw [saddle_gaussian_constant] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [saddleWidth_ratio ha, Complex.ofReal_mul]
  have hc : (Real.rpow 3 (1 / 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp
  simp only [Real.rpow_eq_pow]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
