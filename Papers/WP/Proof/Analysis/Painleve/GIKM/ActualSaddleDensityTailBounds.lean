import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelBoundaryJump
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual density derivative and decay estimates for full off-curve normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric MeasureTheory
open PainleveInfinityActual
open scoped Topology NNReal

/-- SAME exponential density restricted to the SAME original contour. -/
def saddleCurveDensity (a q : ℝ) : ℂ := saddleDensity a (saddleContour a q)

def saddleDensityAmplitude (a : ℝ) : ℝ := Real.exp (-(48 / 5 : ℝ) * saddleScale a)
def saddleDensityRate (a : ℝ) : ℝ := (288 / 5 : ℝ) * saddleScale a

def saddleCurveDensityDeriv (a q : ℝ) : ℂ :=
  4 * (saddleContour a q - a) * branchRoot (saddleContour a q + 2 * a) *
    saddleContourDeriv a q * saddleCurveDensity a q

lemma saddleCurveDensity_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (saddleCurveDensity a) := saddleDensity_continuous_curve ha

lemma kapaevG_hasDerivAt {a : ℝ} {z : ℂ} (hz : z + 2 * a ∈ slitPlane) :
    HasDerivAt (kapaevG a) (2 * (z - a) * branchRoot (z + 2 * a)) z := by
  have hb := (branchRoot_hasDerivAt hz).comp z ((hasDerivAt_id z).add_const (2 * (a : ℂ)))
  have hn := branchRoot_ne_zero (slitPlane_ne_zero hz)
  have he : kapaevG a = fun w => (4 / 5 : ℂ) * branchRoot (w + 2 * a) ^ 5 -
      4 * (a : ℂ) * branchRoot (w + 2 * a) ^ 3 := funext (kapaevG_root_form a)
  rw [he]
  apply (((hb.pow 5).const_mul (4 / 5 : ℂ)).sub
    ((hb.pow 3).const_mul (4 * (a : ℂ)))).congr_deriv
  dsimp only [Function.comp_def, id_eq]
  calc
    _ = 2 * branchRoot (z + 2 * a) ^ 3 - 6 * a * branchRoot (z + 2 * a) := by
      field_simp
      ring
    _ = _ := by rw [pow_succ, branchRoot_sq]; ring

lemma saddleContour_shift_slit {a : ℝ} (ha : 0 < a) (q : ℝ) :
    saddleContour a q + 2 * a ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  norm_num [add_re, mul_re]
  linarith [saddleContour_re_lower ha q]

lemma saddleCurveDensity_hasDerivAt {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (saddleCurveDensity a) (saddleCurveDensityDeriv a q) q := by
  have hg := ((kapaevG_hasDerivAt (saddleContour_shift_slit ha q)).hasFDerivAt.restrictScalars
    ℝ).comp_hasDerivAt q
    (saddleContour_hasDerivAt a q)
  apply (hg.const_mul 2).cexp.congr_deriv
  dsimp [saddleCurveDensityDeriv, saddleCurveDensity, saddleDensity]
  ring

lemma saddleDensityAmplitude_pos (a : ℝ) : 0 < saddleDensityAmplitude a := Real.exp_pos _
lemma saddleDensityRate_pos {a : ℝ} (ha : 0 < a) : 0 < saddleDensityRate a := by
  unfold saddleDensityRate
  positivity [saddleScale_pos ha]

lemma saddleCurveDensity_norm {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖saddleCurveDensity a q‖ = Real.exp (2 * saddleScale a * saddleCore q) := by
  rw [saddleCurveDensity, saddleDensity, Complex.norm_exp, kapaevG_contour ha]
  norm_num [mul_re]
  ring

lemma saddleCurveDensity_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖saddleCurveDensity a q‖ ≤
      saddleDensityAmplitude a * Real.exp (-saddleDensityRate a * q ^ 2) := by
  rw [saddleCurveDensity_norm ha, saddleDensityAmplitude, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := kapaevG_contour_descent ha q
  rw [kapaevG_contour ha, kapaevG_saddle ha] at hh
  norm_num [sub_re] at hh
  dsimp [saddleDensityRate]
  linarith

lemma saddleContour_from_saddle_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖saddleContour a q - a‖ ≤ 30 * a * (1 + |q|) ^ 2 := by
  have hv := saddleV_norm_bound q
  have hn : ‖saddleV q‖ ^ 2 + 1 ≤ 10 * (1 + |q|) ^ 2 := by
    nlinarith [sq_nonneg (‖saddleV q‖ - 3 * (1 + |q|)), norm_nonneg (saddleV q),
      abs_nonneg q]
  calc
    _ = ‖(3 * (a : ℂ)) * (saddleV q ^ 2 - 1)‖ := by congr 1; dsimp [saddleContour]; ring
    _ ≤ 3 * a * (‖saddleV q‖ ^ 2 + 1) := by
      rw [norm_mul, norm_mul]
      norm_num only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      gcongr
      have hh := norm_sub_le (saddleV q ^ 2) (1 : ℂ)
      rw [norm_pow, norm_one] at hh
      exact hh
    _ ≤ _ := by nlinarith

lemma saddleContour_root_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖branchRoot (saddleContour a q + 2 * a)‖ ≤ 3 * Real.sqrt (3 * a) * (1 + |q|) := by
  rw [saddleContour_root ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [saddleV_norm_bound q, Real.sqrt_nonneg (3 * a)]

lemma saddleCurveDensityDeriv_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖saddleCurveDensityDeriv a q‖ ≤
      32400 * saddleScale a * (1 + |q|) ^ 4 * ‖saddleCurveDensity a q‖ := by
  rw [saddleCurveDensityDeriv, norm_mul, norm_mul, norm_mul, norm_mul]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ 4 * (30 * a * (1 + |q|) ^ 2) *
        (3 * Real.sqrt (3 * a) * (1 + |q|)) *
        (90 * a * (1 + |q|)) * ‖saddleCurveDensity a q‖ := by
      gcongr
      · exact saddleContour_from_saddle_bound ha q
      · exact saddleContour_root_bound ha q
      · exact saddleContourDeriv_bound ha q
    _ = _ := by dsimp [saddleScale]; ring

lemma saddleContour_height_separation {a : ℝ} (ha : 0 < a) (q p : ℝ) :
    6 * a * |q - p| ≤ |(saddleContour a q).im - (saddleContour a p).im| := by
  have hf : Differentiable ℝ (fun t => -(saddleContour a t).im) :=
    fun t => (saddleContour_im_hasDerivAt a t).neg.differentiableAt
  have hder : ∀ t : ℝ, 6 * a ≤ deriv (fun t => -(saddleContour a t).im) t := by
    intro t
    change 6 * a ≤ deriv (-(fun t => (saddleContour a t).im)) t
    rw [(saddleContour_im_hasDerivAt a t).neg.deriv]
    have hp := saddleP_ge_one t
    have hd := saddlePDeriv_mul_nonneg t
    nlinarith
  rcases le_total p q with hpq | hqp
  · have hh := mul_sub_le_image_sub_of_le_deriv hf hder hpq
    rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
    have hb : (saddleContour a p).im - (saddleContour a q).im ≤
        |(saddleContour a q).im - (saddleContour a p).im| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  · have hh := mul_sub_le_image_sub_of_le_deriv hf hder hqp
    rw [abs_of_nonpos (sub_nonpos.mpr hqp)]
    have hb := le_abs_self ((saddleContour a q).im - (saddleContour a p).im)
    linarith

lemma saddleHorizontal_denominator {a : ℝ} (ha : 0 < a) {z : ℂ} {p : ℝ}
    (hp : (saddleContour a p).im = z.im) (q : ℝ) :
    6 * a * |q - p| ≤ ‖saddleContour a q - z‖ := by
  have hh := saddleContour_height_separation ha q p
  rw [hp] at hh
  exact hh.trans (by simpa only [sub_im] using abs_im_le_norm (saddleContour a q - z))

/-- A true uniform derivative bound on the moving unit arc. -/
def saddleLocalDensityBound (a p : ℝ) : ℝ :=
  32400 * saddleScale a * saddleDensityAmplitude a * (|p| + 2) ^ 4 *
    Real.exp (-saddleDensityRate a * (|p| - 1) ^ 2)

lemma saddleLocalDensityBound_nonneg {a : ℝ} (ha : 0 < a) (p : ℝ) :
    0 ≤ saddleLocalDensityBound a p := by
  unfold saddleLocalDensityBound
  positivity [saddleScale_pos ha, saddleDensityAmplitude_pos a]

lemma saddleCurveDensityDeriv_local_bound {a p q : ℝ} (ha : 0 < a) (hp : 2 ≤ |p|)
    (hq : |q - p| ≤ 1) : ‖saddleCurveDensityDeriv a q‖ ≤ saddleLocalDensityBound a p := by
  have hqU : |q| ≤ |p| + 1 := by
    have hh := abs_sub_le q p 0
    simp only [sub_zero] at hh
    linarith
  have hqL : |p| - 1 ≤ |q| := by
    have hh := abs_sub_le p q 0
    rw [abs_sub_comm p q] at hh
    simp only [sub_zero] at hh
    linarith
  have hs : (|p| - 1) ^ 2 ≤ q ^ 2 := by nlinarith [sq_abs q]
  have he : Real.exp (-saddleDensityRate a * q ^ 2) ≤
      Real.exp (-saddleDensityRate a * (|p| - 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hs (saddleDensityRate_pos ha).le]
  have hτ := saddleScale_pos ha
  have hA := saddleDensityAmplitude_pos a
  apply (saddleCurveDensityDeriv_bound ha q).trans
  calc
    _ ≤ 32400 * saddleScale a * (1 + |q|) ^ 4 *
        (saddleDensityAmplitude a * Real.exp (-saddleDensityRate a * q ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (saddleCurveDensity_bound ha q) (by positivity)
    _ ≤ 32400 * saddleScale a * (|p| + 2) ^ 4 *
        (saddleDensityAmplitude a * Real.exp (-saddleDensityRate a * (|p| - 1) ^ 2)) := by
      have hpow : (1 + |q|) ^ 4 ≤ (|p| + 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
        (mul_le_mul_of_nonneg_left he hA.le) (by positivity) (by positivity)
    _ = _ := by dsimp [saddleLocalDensityBound]; ring

lemma saddleCurveDensity_local_sub_bound {a p q : ℝ} (ha : 0 < a) (hp : 2 ≤ |p|)
    (hq : |q - p| ≤ 1) :
    ‖saddleCurveDensity a q - saddleCurveDensity a p‖ ≤ saddleLocalDensityBound a p * |q - p| := by
  have hq' : q ∈ Icc (p - 1) (p + 1) := by
    have hh := abs_le.mp hq
    constructor <;> linarith [hh.1, hh.2]
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t (_ht : t ∈ Icc (p - 1) (p + 1)) =>
      (saddleCurveDensity_hasDerivAt ha t).differentiableAt)
    (fun t (ht : t ∈ Icc (p - 1) (p + 1)) => by
      rw [(saddleCurveDensity_hasDerivAt ha t).deriv]
      apply saddleCurveDensityDeriv_local_bound ha hp
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (convex_Icc (p - 1) (p + 1))
    (show p ∈ Icc (p - 1) (p + 1) by constructor <;> linarith) hq'
  simpa only [Real.norm_eq_abs] using hh

lemma polynomialGaussian_shift_tendsto {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun t : ℝ => (t + 2) ^ n * Real.exp (-b * (t - 1) ^ 2)) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => t ^ n * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (n : ℝ)).tendsto_zero_of_tendsto
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
  have hlim : Tendsto (fun t : ℝ => (4 : ℝ) ^ n *
      ((t - 1) ^ n * Real.exp (-b * (t - 1) ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq, sub_eq_add_neg] using
      (hh.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).const_mul (4 ^ n)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    rw [← mul_assoc, ← mul_pow]
    gcongr
    linarith

lemma saddleLocalDensityBound_weighted_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ => saddleLocalDensityBound a p * (|p| + 2))
      (cocompact ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun p : ℝ => |p|) (cocompact ℝ) atTop := by
    convert! (tendsto_norm_cocompact_atTop (E := ℝ)) using 1
  have hh := ((polynomialGaussian_shift_tendsto (saddleDensityRate_pos ha) 5).comp hnorm).const_mul
    (32400 * saddleScale a * saddleDensityAmplitude a)
  convert! hh using 1
  · funext p
    dsimp [saddleLocalDensityBound]
    ring
  · simp only [mul_zero]

end WP.Analysis.PainleveKapaevSaddleActual
