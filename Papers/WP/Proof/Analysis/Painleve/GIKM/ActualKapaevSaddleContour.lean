import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSpectralConeNormalization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual Kapaev g-function and its downward real-parameter steepest contour. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveInfinityActual PainlevePhaseInverseActual PainleveSpectralActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def saddleD (q : ℝ) : ℝ := Real.sqrt (1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4)
def saddleP (q : ℝ) : ℝ := Real.sqrt (q ^ 2 + 1 / 2 + saddleD q / 2)
def saddleV (q : ℝ) : ℂ := (saddleP q : ℂ) - (q : ℂ) * I

def saddleContour (a q : ℝ) : ℂ := 3 * (a : ℂ) * saddleV q ^ 2 - 2 * a

def kapaevG (a : ℝ) (lam : ℂ) : ℂ :=
  (4 / 5 : ℂ) * (lam + 2 * a) ^ (5 / 2 : ℂ) -
    4 * (a : ℂ) * (lam + 2 * a) ^ (3 / 2 : ℂ)

def saddleScale (a : ℝ) : ℝ := a ^ 2 * Real.sqrt (3 * a)
def saddleCore (q : ℝ) : ℝ :=
  -(12 / 5 : ℝ) * saddleP q *
    (1 + saddleD q + 12 * q ^ 2 * saddleD q + (48 / 5 : ℝ) * q ^ 4)

def saddleC (q : ℝ) : ℝ := ((8 / 3 : ℝ) + (16 / 5 : ℝ) * q ^ 2) / (saddleD q + 1)
def saddleA (q : ℝ) : ℝ := 1 + saddleC q / 2

def saddleDecay (q : ℝ) : ℝ := (12 / 5 : ℝ) *
  (2 * saddleA q / (saddleP q + 1) +
    saddleP q * (saddleC q + 12 * saddleD q + (48 / 5 : ℝ) * q ^ 2))

@[fun_prop] lemma saddleD_continuous : Continuous saddleD := by
  unfold saddleD
  fun_prop

@[fun_prop] lemma saddleP_continuous : Continuous saddleP := by
  unfold saddleP
  fun_prop

lemma saddleD_sq (q : ℝ) :
    saddleD q ^ 2 = 1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4 := by
  exact Real.sq_sqrt (by positivity)

lemma saddleD_ge_one (q : ℝ) : 1 ≤ saddleD q := by
  have hs := saddleD_sq q
  have hn := Real.sqrt_nonneg (1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4)
  change 0 ≤ saddleD q at hn
  nlinarith [sq_nonneg q, sq_nonneg (q ^ 2)]

lemma saddleD_ge_sq (q : ℝ) : q ^ 2 ≤ saddleD q := by
  have hs := saddleD_sq q
  have hn := (saddleD_ge_one q)
  nlinarith [sq_nonneg q, sq_nonneg (q ^ 2)]

lemma saddleP_sq (q : ℝ) : saddleP q ^ 2 = q ^ 2 + 1 / 2 + saddleD q / 2 := by
  exact Real.sq_sqrt (by have := saddleD_ge_one q; positivity)

lemma saddleP_ge_one (q : ℝ) : 1 ≤ saddleP q := by
  have hs := saddleP_sq q
  have hn := Real.sqrt_nonneg (q ^ 2 + 1 / 2 + saddleD q / 2)
  change 0 ≤ saddleP q at hn
  nlinarith [saddleD_ge_one q, sq_nonneg q]

lemma saddleP_ge_abs (q : ℝ) : |q| ≤ saddleP q := by
  have hs := saddleP_sq q
  have hp := saddleP_ge_one q
  nlinarith [sq_abs q, abs_nonneg q, saddleD_ge_one q]

lemma saddleD_upper (q : ℝ) : saddleD q ≤ 2 + 2 * q ^ 2 := by
  have hs := saddleD_sq q
  have hn := saddleD_ge_one q
  nlinarith [sq_nonneg q, sq_nonneg (q ^ 2)]

lemma saddleP_upper (q : ℝ) : saddleP q ≤ 2 * (1 + |q|) := by
  have hs := saddleP_sq q
  have hp := saddleP_ge_one q
  have hd := saddleD_upper q
  nlinarith [sq_abs q, abs_nonneg q, sq_nonneg q]

lemma saddleD_sub_one (q : ℝ) : saddleD q - 1 = q ^ 2 * saddleC q := by
  have hd := saddleD_ge_one q
  have hne : saddleD q + 1 ≠ 0 := by linarith
  unfold saddleC
  rw [← mul_div_assoc]
  apply (eq_div_iff hne).mpr
  nlinarith [saddleD_sq q]

lemma saddleP_sub_one (q : ℝ) :
    saddleP q - 1 = q ^ 2 * saddleA q / (saddleP q + 1) := by
  have hp := saddleP_ge_one q
  apply (eq_div_iff (by linarith : saddleP q + 1 ≠ 0)).mpr
  have he := saddleD_sub_one q
  dsimp [saddleA]
  nlinarith [saddleP_sq q]

lemma saddleCore_exact (q : ℝ) : saddleCore q - saddleCore 0 = -q ^ 2 * saddleDecay q := by
  have hd0 : saddleD 0 = 1 := by norm_num [saddleD]
  have hp0 : saddleP 0 = 1 := by norm_num [saddleP, hd0]
  calc
    _ = -(12 / 5 : ℝ) * (2 * (saddleP q - 1) + saddleP q *
        ((saddleD q - 1) + 12 * q ^ 2 * saddleD q + (48 / 5 : ℝ) * q ^ 4)) := by
      dsimp [saddleCore]
      simp only [hd0, hp0]
      ring
    _ = _ := by
      rw [saddleP_sub_one, saddleD_sub_one]
      dsimp [saddleDecay]
      ring

lemma saddleDecay_lower (q : ℝ) : (144 / 5 : ℝ) ≤ saddleDecay q := by
  have hD := saddleD_ge_one q
  have hP := saddleP_ge_one q
  have hC : 0 ≤ saddleC q := by unfold saddleC; positivity
  have hA : 0 ≤ saddleA q := by unfold saddleA; positivity
  have hfrac : 0 ≤ 2 * saddleA q / (saddleP q + 1) := by positivity
  have hmul : 12 ≤ saddleP q * (saddleC q + 12 * saddleD q + (48 / 5 : ℝ) * q ^ 2) := by
    have hb : 12 ≤ saddleC q + 12 * saddleD q + (48 / 5 : ℝ) * q ^ 2 := by
      nlinarith [sq_nonneg q]
    nlinarith
  dsimp [saddleDecay]
  linarith

lemma saddleDecay_continuous : Continuous saddleDecay := by
  have hD : Continuous saddleD := by unfold saddleD; fun_prop
  have hP : Continuous saddleP := by unfold saddleP; fun_prop
  have hC : Continuous saddleC := by
    unfold saddleC
    apply Continuous.div
    · fun_prop
    · exact hD.add continuous_const
    · intro q
      change saddleD q + 1 ≠ 0
      linarith [saddleD_ge_one q]
  have hA : Continuous saddleA := continuous_const.add (hC.div_const 2)
  have hfrac := (hA.const_mul 2).div (hP.add_const 1) (fun q => by
    change saddleP q + 1 ≠ 0
    linarith [saddleP_ge_one q])
  have hprod := hP.mul ((hC.add (hD.const_mul 12)).add
    ((continuous_pow 2).const_mul (48 / 5)))
  exact (hfrac.add hprod).const_mul (12 / 5)

lemma saddleDecay_zero : saddleDecay 0 = 36 := by
  norm_num [saddleDecay, saddleA, saddleC, saddleP, saddleD]

lemma saddle_polynomial_identity (q : ℝ) :
    3 * saddleV q ^ 5 - 5 * saddleV q ^ 3 =
      ((-saddleP q * (1 + saddleD q + 12 * q ^ 2 * saddleD q +
        (48 / 5 : ℝ) * q ^ 4) : ℝ) : ℂ) := by
  let p := saddleP q
  let d := saddleD q
  have hp : p ^ 2 - q ^ 2 - 1 / 2 - d / 2 = 0 := by
    dsimp [p, d]; linarith [saddleP_sq q]
  have hd : d ^ 2 - 1 - (8 / 3 : ℝ) * q ^ 2 - (16 / 5 : ℝ) * q ^ 4 = 0 := by
    dsimp [d]; linarith [saddleD_sq q]
  have hc : 15 * p ^ 4 - 30 * p ^ 2 * q ^ 2 + 3 * q ^ 4 - 15 * p ^ 2 + 5 * q ^ 2 = 0 := by
    linear_combination 15 * (p ^ 2 - q ^ 2 - 1 / 2 + d / 2) * hp + (15 / 4 : ℝ) * hd
  apply Complex.ext
  · change (3 * ((p : ℂ) - (q : ℂ) * I) ^ 5 -
      5 * ((p : ℂ) - (q : ℂ) * I) ^ 3).re =
        -p * (1 + d + 12 * q ^ 2 * d + (48 / 5 : ℝ) * q ^ 4)
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      one_re, one_im]
    norm_num
    linear_combination (p / 5) * hc - p * (24 * q ^ 2 + 2) * hp
  · change (3 * ((p : ℂ) - (q : ℂ) * I) ^ 5 -
      5 * ((p : ℂ) - (q : ℂ) * I) ^ 3).im = 0
    simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      one_re, one_im]
    norm_num
    linear_combination -q * hc

lemma kapaevG_root_form (a : ℝ) (lam : ℂ) :
    kapaevG a lam = (4 / 5 : ℂ) * branchRoot (lam + 2 * a) ^ 5 -
      4 * (a : ℂ) * branchRoot (lam + 2 * a) ^ 3 := by
  have h5 : (lam + 2 * a) ^ (5 / 2 : ℂ) = branchRoot (lam + 2 * a) ^ 5 := by
    rw [branchRoot, ← Complex.cpow_mul_nat]; norm_num
  have h3 : (lam + 2 * a) ^ (3 / 2 : ℂ) = branchRoot (lam + 2 * a) ^ 3 := by
    rw [branchRoot, ← Complex.cpow_mul_nat]; norm_num
  rw [kapaevG, h5, h3]

lemma saddleContour_root {a : ℝ} (ha : 0 < a) (q : ℝ) :
    branchRoot (saddleContour a q + 2 * a) = (Real.sqrt (3 * a) : ℂ) * saddleV q := by
  have hs : (Real.sqrt (3 * a) : ℂ) ^ 2 = 3 * a := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * a)
  have he : saddleContour a q + 2 * a = ((Real.sqrt (3 * a) : ℂ) * saddleV q) ^ 2 := by
    rw [mul_pow, hs, saddleContour]; ring
  rw [he]
  apply branchRoot_square_of_re_pos
  have hp : 0 < saddleP q := zero_lt_one.trans_le (saddleP_ge_one q)
  have hr : 0 < Real.sqrt (3 * a) := Real.sqrt_pos.mpr (by positivity)
  simpa [saddleV, Complex.mul_re] using mul_pos hr hp

lemma kapaevG_contour {a : ℝ} (ha : 0 < a) (q : ℝ) :
    kapaevG a (saddleContour a q) = ((saddleScale a * saddleCore q : ℝ) : ℂ) := by
  have hs : (Real.sqrt (3 * a) : ℂ) ^ 2 - 3 * a = 0 := by
    have hh : (Real.sqrt (3 * a) : ℂ) ^ 2 = 3 * a := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * a)
    rw [hh, sub_self]
  have he : kapaevG a (saddleContour a q) =
      (12 / 5 : ℂ) * (saddleScale a : ℂ) * (3 * saddleV q ^ 5 - 5 * saddleV q ^ 3) := by
    rw [kapaevG_root_form, saddleContour_root ha]
    dsimp [saddleScale]
    push_cast
    linear_combination (4 / 5 : ℂ) * (Real.sqrt (3 * a) : ℂ) *
      ((Real.sqrt (3 * a) : ℂ) ^ 2 + 3 * a) * saddleV q ^ 5 * hs -
      4 * a * (Real.sqrt (3 * a) : ℂ) * saddleV q ^ 3 * hs
  rw [he, saddle_polynomial_identity]
  dsimp [saddleCore]
  push_cast
  ring

lemma saddleContour_zero (a : ℝ) : saddleContour a 0 = a := by
  norm_num [saddleContour, saddleV, saddleP, saddleD]
  ring

lemma saddleCore_zero : saddleCore 0 = -(24 / 5 : ℝ) := by
  norm_num [saddleCore, saddleP, saddleD]

lemma kapaevG_saddle {a : ℝ} (ha : 0 < a) :
    kapaevG a a = ((-(24 / 5 : ℝ) * saddleScale a : ℝ) : ℂ) := by
  rw [← saddleContour_zero a, kapaevG_contour ha, saddleCore_zero]
  push_cast
  ring

lemma saddleContour_im (a q : ℝ) :
    (saddleContour a q).im = -6 * a * saddleP q * q := by
  simp [saddleContour, saddleV, pow_two, Complex.mul_im, Complex.mul_re]
  ring

lemma saddleContour_re (a q : ℝ) :
    (saddleContour a q).re = a * (-(1 / 2 : ℝ) + (3 / 2 : ℝ) * saddleD q) := by
  simp only [saddleContour, saddleV, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  norm_num
  linear_combination 3 * a * saddleP_sq q

lemma saddleContour_re_lower {a : ℝ} (ha : 0 < a) (q : ℝ) :
    a ≤ (saddleContour a q).re := by
  rw [saddleContour_re]
  nlinarith [saddleD_ge_one q]

lemma saddleContour_downward {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (saddleContour a q).im < 0 ∧ 0 < (saddleContour a (-q)).im := by
  rw [saddleContour_im, saddleContour_im]
  have hp := zero_lt_one.trans_le (saddleP_ge_one q)
  have hn := zero_lt_one.trans_le (saddleP_ge_one (-q))
  constructor
  · have hh : 0 < 6 * a * saddleP q * q := by positivity
    nlinarith only [hh]
  · have hh : 0 < 6 * a * saddleP (-q) * q := by positivity
    nlinarith only [hh]

lemma kapaevG_contour_im {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (kapaevG a (saddleContour a q)).im = 0 := by
  rw [kapaevG_contour ha]
  rfl

lemma saddleScale_pos {a : ℝ} (ha : 0 < a) : 0 < saddleScale a := by
  unfold saddleScale
  positivity

lemma kapaevG_contour_descent {a : ℝ} (ha : 0 < a) (q : ℝ) :
    2 * (kapaevG a (saddleContour a q) - kapaevG a a).re ≤
      -(288 / 5 : ℝ) * saddleScale a * q ^ 2 := by
  rw [kapaevG_contour ha, kapaevG_saddle ha]
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hh := saddleCore_exact q
  rw [saddleCore_zero] at hh
  have hdec := mul_le_mul_of_nonneg_left (saddleDecay_lower q)
    (mul_nonneg (saddleScale_pos ha).le (sq_nonneg q))
  calc
    _ = 2 * saddleScale a * (saddleCore q - saddleCore 0) := by
      rw [saddleCore_zero]; ring
    _ = -2 * saddleScale a * q ^ 2 * saddleDecay q := by
      rw [saddleCore_exact]; ring
    _ ≤ _ := by nlinarith only [hdec]

def saddlePDeriv (q : ℝ) : ℝ :=
  q * (1 + ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q) / saddleP q

def saddleContourDeriv (a q : ℝ) : ℂ :=
  6 * (a : ℂ) * saddleV q * ((saddlePDeriv q : ℂ) - I)

lemma saddleD_hasDerivAt (q : ℝ) :
    HasDerivAt saddleD (q * ((8 / 3 : ℝ) + (32 / 5 : ℝ) * q ^ 2) / saddleD q) q := by
  have hd := (((hasDerivAt_id q).pow 2).const_mul (8 / 3 : ℝ) |>.const_add 1).add
    (((hasDerivAt_id q).pow 4).const_mul (16 / 5 : ℝ))
  have hpos : 0 < 1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4 := by positivity
  apply (hd.sqrt hpos.ne').congr_deriv
  change _ / (2 * saddleD q) = _
  simp only [id_eq]
  ring

lemma saddleP_hasDerivAt (q : ℝ) : HasDerivAt saddleP (saddlePDeriv q) q := by
  have hd := (((hasDerivAt_id q).pow 2).add_const (1 / 2)).add
    ((saddleD_hasDerivAt q).div_const 2)
  have hpos : 0 < q ^ 2 + 1 / 2 + saddleD q / 2 := by
    have := saddleD_ge_one q
    positivity
  apply (hd.sqrt hpos.ne').congr_deriv
  change _ / (2 * saddleP q) = saddlePDeriv q
  unfold saddlePDeriv
  simp only [id_eq]
  ring

lemma saddleV_hasDerivAt (q : ℝ) :
    HasDerivAt saddleV ((saddlePDeriv q : ℂ) - I) q := by
  unfold saddleV
  convert! (saddleP_hasDerivAt q).ofReal_comp.sub
    ((hasDerivAt_id q).ofReal_comp.mul_const I) using 1
  simp only [Complex.ofReal_one, one_mul]

lemma saddleContour_hasDerivAt (a q : ℝ) :
    HasDerivAt (saddleContour a) (saddleContourDeriv a q) q := by
  have hd := (((saddleV_hasDerivAt q).pow 2).const_mul
    (3 * (a : ℂ))).sub_const (2 * (a : ℂ))
  apply hd.congr_deriv
  dsimp [saddleContourDeriv]
  ring

@[fun_prop] lemma saddlePDeriv_continuous : Continuous saddlePDeriv := by
  have hd : Continuous saddleD := by unfold saddleD; fun_prop
  have hp : Continuous saddleP := by unfold saddleP; fun_prop
  unfold saddlePDeriv
  have hfrac : Continuous (fun q : ℝ =>
      ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q) :=
    ((continuous_const : Continuous (fun _ : ℝ => (2 / 3 : ℝ))).add
      ((continuous_pow 2).const_mul (8 / 5))).div hd
      (fun q => by linarith [saddleD_ge_one q])
  exact (continuous_id.mul (continuous_const.add hfrac)).div hp
    (fun q => by linarith [saddleP_ge_one q])

lemma saddleContourDeriv_continuous (a : ℝ) : Continuous (saddleContourDeriv a) := by
  unfold saddleContourDeriv saddleV
  fun_prop

lemma saddleContourDeriv_zero (a : ℝ) : saddleContourDeriv a 0 = -6 * a * I := by
  norm_num [saddleContourDeriv, saddlePDeriv, saddleV, saddleP, saddleD]

lemma saddlePDeriv_bound (q : ℝ) : |saddlePDeriv q| ≤ 4 := by
  have hd := saddleD_ge_one q
  have hdq := saddleD_ge_sq q
  have hp := saddleP_ge_one q
  have hpq := saddleP_ge_abs q
  have hfrac : 0 ≤ ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q := by positivity
  have hfrac_upper : ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q ≤ 3 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
    nlinarith [sq_nonneg q]
  unfold saddlePDeriv
  rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < saddleP q),
    abs_of_pos (by linarith : 0 < 1 + ((2 / 3 : ℝ) + (8 / 5 : ℝ) * q ^ 2) / saddleD q)]
  apply (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr
  nlinarith [abs_nonneg q]

lemma saddleV_norm_bound (q : ℝ) : ‖saddleV q‖ ≤ 3 * (1 + |q|) := by
  have hp := saddleP_ge_one q
  calc
    _ ≤ ‖(saddleP q : ℂ)‖ + ‖(q : ℂ) * I‖ := norm_sub_le _ _
    _ = saddleP q + |q| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ saddleP q)]
    _ ≤ _ := by linarith [saddleP_upper q]

lemma saddleContourDeriv_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖saddleContourDeriv a q‖ ≤ 90 * a * (1 + |q|) := by
  have hv := saddleV_norm_bound q
  have hp := saddlePDeriv_bound q
  have hvd : ‖(saddlePDeriv q : ℂ) - I‖ ≤ 5 := by
    calc
      _ ≤ ‖(saddlePDeriv q : ℂ)‖ + ‖(I : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        simp only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
        linarith only [hp]
  unfold saddleContourDeriv
  rw [norm_mul, norm_mul, norm_mul]
  norm_num only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  calc
    _ ≤ 6 * a * (3 * (1 + |q|)) * 5 := by gcongr
    _ = _ := by ring

end WP.Analysis.PainleveKapaevSaddleActual
