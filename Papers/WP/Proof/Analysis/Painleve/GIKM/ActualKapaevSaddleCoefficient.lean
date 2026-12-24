import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleIntegral

/-! The actual downward-contour Cauchy model, its coefficient, and coordinate arithmetic. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveSpectralActual PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

def saddleModelMatrix (a : ℝ) : Mat2 :=
  !![1, -(Real.sqrt (3 * a) : ℂ); (Real.sqrt (3 * a) : ℂ)⁻¹, -1]

def actualSaddleCauchy (a : ℝ) (lam : ℂ) : ℂ :=
  ∫ q : ℝ, actualSaddleIntegrand a q / (saddleContour a q - lam)

def actualSaddleModel (a : ℝ) (s lam : ℂ) : Mat2 :=
  1 + (s / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a lam) • saddleModelMatrix a

def actualSaddleP1 (a : ℝ) (s : ℂ) : Mat2 :=
  (-(s / ((4 : ℂ) * (Real.pi : ℂ) * I)) * actualSaddleIntegral a) • saddleModelMatrix a

lemma saddleModelMatrix_sq {a : ℝ} (ha : 0 < a) :
    saddleModelMatrix a * saddleModelMatrix a = 0 := by
  have hs : (Real.sqrt (3 * a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hgen (r : ℂ) (hr : r ≠ 0) :
      (!![1, -r; r⁻¹, -1] : Mat2) * !![1, -r; r⁻¹, -1] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
  exact hgen _ hs

lemma actualSaddleModel_inverse {a : ℝ} (ha : 0 < a) (s lam : ℂ) :
    actualSaddleModel a s lam *
      (1 - (s / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a lam) • saddleModelMatrix a) =
    1 ∧
    (1 - (s / ((4 : ℂ) * (Real.pi : ℂ) * I) * actualSaddleCauchy a lam) • saddleModelMatrix a) *
      actualSaddleModel a s lam = 1 := by
  let N : Mat2 := (s / ((4 : ℂ) * (Real.pi : ℂ) * I) *
    actualSaddleCauchy a lam) • saddleModelMatrix a
  have hn : N * N = 0 := by
    dsimp [N]
    rw [smul_mul_assoc, mul_smul_comm, saddleModelMatrix_sq ha, smul_zero, smul_zero]
  change (1 + N) * (1 - N) = 1 ∧ (1 - N) * (1 + N) = 1
  constructor
  · calc
      _ = 1 - N * N := by noncomm_ring
      _ = _ := by rw [hn, sub_zero]
  · calc
      _ = 1 - N * N := by noncomm_ring
      _ = _ := by rw [hn, sub_zero]

lemma actualSaddleIntegrand_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (actualSaddleIntegrand a) := by
  have he : actualSaddleIntegrand a = fun q =>
      (Real.exp (2 * saddleScale a * saddleCore q) : ℂ) * saddleContourDeriv a q :=
    funext (actualSaddleIntegrand_eq ha)
  rw [he]
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (saddleCore_continuous.const_mul (2 * saddleScale a)))).mul
    (saddleContourDeriv_continuous a)

lemma saddle_denominator_lower {a r : ℝ} (ha : 0 < a) (_hr : 0 ≤ r) (q : ℝ) :
    r + a ≤ ‖saddleContour a q + (r : ℂ)‖ := by
  have hh := Complex.re_le_norm (saddleContour a q + (r : ℂ))
  simp only [Complex.add_re, Complex.ofReal_re] at hh
  linarith [saddleContour_re_lower ha q]

lemma saddle_ratio_bound {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (q : ℝ) :
    ‖(-(r : ℂ)) * actualSaddleIntegrand a q /
      (saddleContour a q + (r : ℂ))‖ ≤ ‖actualSaddleIntegrand a q‖ := by
  have hb := saddle_denominator_lower ha hr q
  have hpos : 0 < ‖saddleContour a q + (r : ℂ)‖ := by linarith
  rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  apply (div_le_iff₀ hpos).mpr
  nlinarith [norm_nonneg (actualSaddleIntegrand a q)]

lemma saddle_ratio_tendsto (z : ℂ) :
    Tendsto (fun r : ℝ => -(r : ℂ) / (z + (r : ℂ))) atTop (𝓝 (-1)) := by
  have hi : Tendsto (fun r : ℝ => (r : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
  have hh := (((hi.const_mul z).add_const 1).inv₀ (by norm_num : (z * 0 + 1 : ℂ) ≠ 0)).neg
  norm_num only [mul_zero, zero_add, inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

/-- The coefficient is actually extracted from the Cauchy integral, on its negative lambda tail. -/
theorem actualSaddleCauchy_coefficient {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => -(r : ℂ) * actualSaddleCauchy a (-(r : ℂ))) atTop
      (𝓝 (-actualSaddleIntegral a)) := by
  have hmeas (r : ℝ) (hr : 0 ≤ r) : AEStronglyMeasurable (fun q : ℝ =>
      -(r : ℂ) * actualSaddleIntegrand a q / (saddleContour a q + (r : ℂ))) := by
    have hc : Continuous (saddleContour a) := by unfold saddleContour saddleV; fun_prop
    have hn (q : ℝ) : saddleContour a q + (r : ℂ) ≠ 0 := by
      intro h
      have hh := saddle_denominator_lower ha hr q
      rw [h, norm_zero] at hh
      linarith
    exact (((actualSaddleIntegrand_continuous ha).const_mul (-(r : ℂ))).div
      (hc.add continuous_const) hn).aestronglyMeasurable
  have hpoint (q : ℝ) : Tendsto (fun r : ℝ =>
      -(r : ℂ) * actualSaddleIntegrand a q / (saddleContour a q + (r : ℂ))) atTop
        (𝓝 (-actualSaddleIntegrand a q)) := by
    convert! (saddle_ratio_tendsto (saddleContour a q)).mul_const
      (actualSaddleIntegrand a q) using 1
    · funext r; ring
    · ring
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖actualSaddleIntegrand a q‖)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact hmeas r hr)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        exact ae_of_all _ (saddle_ratio_bound ha hr))
    (actualSaddleIntegrand_integrable ha).norm (ae_of_all _ hpoint)
  simp only [integral_neg] at hh
  convert! hh using 1
  funext r
  rw [actualSaddleCauchy, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun q => by dsimp only; rw [sub_neg_eq_add]; ring)

/-- The complete actual model matrix has the advertised P1, with its downward-contour minus sign. -/
theorem actualSaddleModel_coefficient {a : ℝ} (ha : 0 < a) (s : ℂ) :
    Tendsto (fun r : ℝ => (-(r : ℂ)) • (actualSaddleModel a s (-(r : ℂ)) - 1)) atTop
      (𝓝 (actualSaddleP1 a s)) := by
  have hh := ((actualSaddleCauchy_coefficient ha).const_mul
    (s / ((4 : ℂ) * (Real.pi : ℂ) * I))).smul_const (saddleModelMatrix a)
  convert! hh using 1
  · funext r
    simp only [actualSaddleModel, add_sub_cancel_left, smul_smul]
    congr 1
    ring
  · dsimp [actualSaddleP1]
    congr 1
    ring

lemma actualSaddleP1_entries (a : ℝ) (s : ℂ) :
    actualSaddleP1 a s = !![
      -(s / ((4 : ℂ) * (Real.pi : ℂ) * I)) * actualSaddleIntegral a,
      (s / ((4 : ℂ) * (Real.pi : ℂ) * I)) * actualSaddleIntegral a * (Real.sqrt (3 * a) : ℂ);
      -(s / ((4 : ℂ) * (Real.pi : ℂ) * I)) * actualSaddleIntegral a / (Real.sqrt (3 * a) : ℂ),
      (s / ((4 : ℂ) * (Real.pi : ℂ) * I)) * actualSaddleIntegral a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualSaddleP1, saddleModelMatrix, div_eq_mul_inv]

lemma actualSaddleP1_diagonal (a : ℝ) (s : ℂ) :
    actualSaddleP1 a s 0 0 = -(s / ((4 : ℂ) * (Real.pi : ℂ) * I)) *
      actualSaddleIntegral a := by
  change (_ : ℂ) * 1 = _
  exact mul_one _

/-- Actual diagonal coefficient leading constant, for every fixed complex s. -/
theorem actualSaddleP1_leading (s : ℂ) :
    Tendsto (fun a : ℝ => (Real.rpow a (1 / 4 : ℝ) : ℂ) *
      Complex.exp (-2 * kapaevG a a) * actualSaddleP1 a s 0 0) atTop
        (𝓝 (s / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
          (Real.rpow 3 (1 / 4 : ℝ) : ℂ)))) := by
  have hh := actualSaddleIntegral_leading.const_mul
    (-(s / ((4 : ℂ) * (Real.pi : ℂ) * I)))
  convert! hh using 1
  · funext a
    rw [actualSaddleP1_diagonal]
    ring
  · congr 1
    have hs : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) :=
      by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h3 : (Real.rpow 3 (1 / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
    linear_combination -s * hs

/-- The paper's negative-x exponential action, before any RH or family identification. -/
def kapaevSaddleAction : ℝ := Real.rpow 2 (11 / 4 : ℝ) * Real.rpow 3 (1 / 4 : ℝ) / 5

lemma kapaev_to_original_action :
    kapaevSaddleAction * Real.rpow (Real.rpow 6 (1 / 5 : ℝ)) (5 / 4 : ℝ) =
      8 * Real.sqrt 3 / 5 := by
  have h6 : Real.rpow 6 (1 / 4 : ℝ) =
      Real.rpow 2 (1 / 4 : ℝ) * Real.rpow 3 (1 / 4 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  simp only [Real.rpow_eq_pow] at h6 ⊢
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6),
    show (1 / 5 : ℝ) * (5 / 4 : ℝ) = 1 / 4 by norm_num, h6]
  unfold kapaevSaddleAction
  simp only [Real.rpow_eq_pow]
  calc
    _ = (Real.rpow 2 (11 / 4 : ℝ) * Real.rpow 2 (1 / 4 : ℝ)) *
        (Real.rpow 3 (1 / 4 : ℝ) * Real.rpow 3 (1 / 4 : ℝ)) / 5 := by
      simp only [Real.rpow_eq_pow]; ring
    _ = _ := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num [Real.sqrt_eq_rpow]

lemma kapaev_to_original_amplitude :
    Real.rpow 6 (2 / 5 : ℝ) * Real.rpow 2 (-11 / 8 : ℝ) *
      Real.rpow 3 (-1 / 8 : ℝ) *
        Real.rpow (Real.rpow 6 (1 / 5 : ℝ)) (-1 / 8 : ℝ) =
          Real.rpow 3 (1 / 4 : ℝ) / 2 := by
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  have h6 : Real.rpow 6 (2 / 5 : ℝ) * Real.rpow 6 ((1 / 5 : ℝ) * (-1 / 8 : ℝ)) =
      Real.rpow 6 (3 / 8 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
    congr 1
    norm_num
  calc
    _ = (Real.rpow 6 (2 / 5 : ℝ) * Real.rpow 6 ((1 / 5 : ℝ) * (-1 / 8 : ℝ))) *
        Real.rpow 2 (-11 / 8 : ℝ) * Real.rpow 3 (-1 / 8 : ℝ) := by
      simp only [Real.rpow_eq_pow]; ring
    _ = _ := by
      simp only [Real.rpow_eq_pow] at h6 ⊢
      rw [h6, show (6 : ℝ) = 2 * 3 by norm_num,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3)]
      calc
        _ = (Real.rpow 2 (3 / 8 : ℝ) * Real.rpow 2 (-11 / 8 : ℝ)) *
            (Real.rpow 3 (3 / 8 : ℝ) * Real.rpow 3 (-1 / 8 : ℝ)) := by
          simp only [Real.rpow_eq_pow]; ring
        _ = _ := by
          simp only [Real.rpow_eq_pow]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          norm_num [div_eq_mul_inv]
          ring

lemma saddleScale_rpow {a : ℝ} (ha : 0 < a) :
    saddleScale a = Real.sqrt 3 * Real.rpow a (5 / 2 : ℝ) := by
  unfold saddleScale
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [Real.sqrt_eq_rpow, Real.rpow_eq_pow]
  calc
    _ = (3 : ℝ) ^ (1 / 2 : ℝ) * ((a : ℝ) ^ (2 : ℝ) * a ^ (1 / 2 : ℝ)) := by
      norm_num
      ring
    _ = _ := by rw [← Real.rpow_add ha]; norm_num

/-- The literal original g saddle action at x=-6a^2 has the paper's negative-x action. -/
lemma kapaevG_negative_axis_action {a : ℝ} (ha : 0 < a) :
    2 * kapaevG a a =
      -((kapaevSaddleAction * Real.rpow (6 * a ^ 2) (5 / 4 : ℝ) : ℝ) : ℂ) := by
  have hconst : kapaevSaddleAction * Real.rpow 6 (5 / 4 : ℝ) =
      (48 / 5 : ℝ) * Real.sqrt 3 := by
    unfold kapaevSaddleAction
    simp only [Real.rpow_eq_pow]
    rw [show (6 : ℝ) = 2 * 3 by norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3)]
    calc
      _ = ((2 : ℝ) ^ (11 / 4 : ℝ) * 2 ^ (5 / 4 : ℝ)) *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * 3 ^ (5 / 4 : ℝ)) / 5 := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        norm_num only [show (11 / 4 : ℝ) + 5 / 4 = 4 by norm_num,
          show (1 / 4 : ℝ) + 5 / 4 = 1 + 1 / 2 by norm_num, Real.rpow_natCast]
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
        norm_num [Real.sqrt_eq_rpow]
        ring
  have hp : Real.rpow (6 * a ^ 2) (5 / 4 : ℝ) =
      Real.rpow 6 (5 / 4 : ℝ) * Real.rpow a (5 / 2 : ℝ) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg a),
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    norm_num
  rw [kapaevG_saddle ha, hp, ← mul_assoc, hconst, saddleScale_rpow ha]
  push_cast
  ring

/-- The explicit curve really goes from its upper infinite end to its lower infinite end. -/
lemma saddleContour_im_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun q : ℝ => -(saddleContour a q).im) atTop atTop := by
  have hh : Tendsto (fun q : ℝ => (6 * a) * q) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  apply tendsto_atTop_mono' atTop _ hh
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  rw [saddleContour_im]
  have hp := mul_le_mul_of_nonneg_left (saddleP_ge_one q)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * a) hq)
  nlinarith only [hp]

end WP.Analysis.PainleveKapaevSaddleActual
