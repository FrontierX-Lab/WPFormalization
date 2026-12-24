import Papers.WP.Proof.Analysis.Painleve.CCH.ActualInfinityKernelRemainder

/-! Exact rational estimates for the actual small-parameter quotient. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveRadiusFive
open Complex Set Filter Metric MeasureTheory
open PainleveCardano PainleveNativeElliptic PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveNativeLowerContour
open scoped _root_.Topology

lemma norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [add_re, add_im, one_re, one_im, zero_add]
  ring

lemma one_add_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) : 1 + z ≠ 0 := by
  intro h
  have he : z = -1 := by linear_combination h
  norm_num [he] at hz

lemma re_z_div_one_add_sq (z : ℂ) :
    (z / (1 + z) ^ 2).re =
      (z.re * (1 + ‖z‖ ^ 2) + 2 * ‖z‖ ^ 2) / (1 + 2 * z.re + ‖z‖ ^ 2) ^ 2 := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn]
  simp only [Complex.div_re, Complex.normSq_apply,
    pow_two, mul_re, mul_im, add_re, add_im, one_re, one_im, zero_add]
  ring

lemma re_z_div_one_add_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) (hx : 0 ≤ z.re) :
    (z / (1 + z) ^ 2).re ≤ 5 / 36 := by
  have hn := norm_nonneg z
  have hxr : z.re ≤ 1 / 5 := (le_abs_self _).trans ((abs_re_le_norm z).trans hz)
  have hv : ‖z‖ ^ 2 ≤ 1 / 25 := by nlinarith
  have hf1 : 0 ≤ (1 / 25 - ‖z‖ ^ 2) *
      (62 + 16 * z.re - 5 * (‖z‖ ^ 2 + 1 / 25)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hf2 : 0 ≤ (1 / 5 - z.re) * (316 / 25 - 20 * z.re) :=
    mul_nonneg (by linarith) (by linarith)
  have he : 5 * (1 + 2 * z.re + ‖z‖ ^ 2) ^ 2 -
      36 * (z.re * (1 + ‖z‖ ^ 2) + 2 * ‖z‖ ^ 2) =
      (1 / 25 - ‖z‖ ^ 2) * (62 + 16 * z.re - 5 * (‖z‖ ^ 2 + 1 / 25)) +
        (1 / 5 - z.re) * (316 / 25 - 20 * z.re) := by ring
  rw [re_z_div_one_add_sq]
  apply (div_le_iff₀ (sq_pos_of_pos (by nlinarith : 0 < 1 + 2 * z.re + ‖z‖ ^ 2))).mpr
  nlinarith

lemma norm_z_div_one_add_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) : ‖z / (1 + z) ^ 2‖ ≤ 5 / 31 := by
  have hn := norm_nonneg z
  have hnn : 0 < ‖1 + z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (one_add_ne_zero hz))
  have hp : 0 ≤ (1 / 5 - ‖z‖) * (5 - ‖z‖) :=
    mul_nonneg (by linarith) (by linarith)
  rw [norm_div, norm_pow]
  apply (div_le_iff₀ hnn).mpr
  rw [norm_one_add_sq]
  nlinarith

lemma radius_coefficient_product {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) : ‖(a : ℂ) * z‖ ≤ 1 / 10 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ha.1])]
  exact (mul_le_mul ha.2 hz (norm_nonneg z) (by norm_num)).trans_eq (by norm_num)

lemma radius_linear_denominator {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) : 9 / 10 ≤ ‖1 - (a : ℂ) * z‖ := by
  have hh := norm_sub_le (1 - (a : ℂ) * z) (-((a : ℂ) * z))
  have he : (1 - (a : ℂ) * z) - -((a : ℂ) * z) = 1 := by ring
  rw [he, norm_one, norm_neg] at hh
  linarith [radius_coefficient_product hz ha]

lemma radius_perturbed_denominator {z e : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) (he : ‖e‖ ≤ 251 / 40000) :
    35749 / 40000 ≤ ‖1 - (a : ℂ) * z + e‖ := by
  have hh := norm_sub_le (1 - (a : ℂ) * z + e) e
  rw [add_sub_cancel_right] at hh
  linarith [radius_linear_denominator hz ha]

lemma radius_linear_ratio {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    ‖(a : ℂ) * z / (1 - (a : ℂ) * z)‖ ≤ 1 / 9 := by
  have hd := radius_linear_denominator hz ha
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - (a : ℂ) * z‖)).mpr
  linarith [radius_coefficient_product hz ha]

lemma radius_main_fraction_re {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    (z / (1 + z) ^ 2 / (1 - (a : ℂ) * z)).re ≤ 175 / 1116 := by
  let f := z / (1 + z) ^ 2
  have hd := radius_linear_denominator hz ha
  have hd0 : 1 - (a : ℂ) * z ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖1 - (a : ℂ) * z‖ ≠ 0)
  have he : f / (1 - (a : ℂ) * z) =
      f + f * ((a : ℂ) * z / (1 - (a : ℂ) * z)) := by field_simp [hd0]; ring
  have hfr := re_z_div_one_add_sq_le hz (by linarith [norm_nonneg z])
  have hfn := norm_z_div_one_add_sq_le hz hx
  have hr := radius_linear_ratio hz ha
  have hb := (le_abs_self _).trans (abs_re_le_norm (f * ((a : ℂ) * z / (1 - (a : ℂ) * z))))
  rw [norm_mul] at hb
  change (f / (1 - (a : ℂ) * z)).re ≤ _
  rw [he, add_re]
  have hp : ‖f‖ * ‖(a : ℂ) * z / (1 - (a : ℂ) * z)‖ ≤ (5 / 31) * (1 / 9) := by
    exact mul_le_mul hfn hr (norm_nonneg _) (by norm_num)
  dsimp [f] at *
  linarith

lemma radius_main_fraction_norm {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    ‖z / (1 + z) ^ 2 / (1 - (a : ℂ) * z)‖ ≤ 50 / 279 := by
  have hd := radius_linear_denominator hz ha
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - (a : ℂ) * z‖)).mpr
  linarith [norm_z_div_one_add_sq_le hz hx]

def radiusMainTerm (z : ℂ) (a : ℝ) : ℂ :=
  I * ((Real.sqrt 3 * (2 - a) : ℝ) : ℂ) * (z / (1 + z) ^ 2 / (1 - (a : ℂ) * z))

lemma radius_main_coefficient {a : ℝ} (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    0 ≤ Real.sqrt 3 * (2 - a) ∧ Real.sqrt 3 * (2 - a) ≤ 217 / 80 := by
  have hs : Real.sqrt 3 ≤ 7 / 4 := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg 3) (by linarith [ha.2])
  · nlinarith [ha.1, ha.2, Real.sqrt_nonneg 3]

lemma radiusMainTerm_im_le {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    (radiusMainTerm z a).im ≤ 43 / 100 := by
  have hc := radius_main_coefficient ha
  have hh := radius_main_fraction_re hz hx ha
  have hm := mul_le_mul_of_nonneg_left hh hc.1
  simp only [radiusMainTerm, mul_im, mul_re, I_im, I_re, ofReal_re, ofReal_im,
    zero_mul, one_mul, mul_zero, zero_add, sub_zero]
  nlinarith

lemma radiusMainTerm_norm_le {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    ‖radiusMainTerm z a‖ ≤ 1085 / 2232 := by
  have hc := radius_main_coefficient ha
  have hh := radius_main_fraction_norm hz hx ha
  rw [radiusMainTerm, norm_mul, norm_mul, norm_I, one_mul, norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_mul hc.2 hh (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

lemma radius_prefactor_norm {z : ℂ} (hx : ‖z‖ ≤ 2 * z.re) :
    ‖1 - infinitySchwarzValue * z‖ ≤ ‖1 + z‖ := by
  have hx0 : 0 ≤ z.re := by linarith [norm_nonneg z]
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hx 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have habs : |z.im| ≤ Real.sqrt 3 * z.re := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) hx0)).mp
    rw [sq_abs, mul_pow, h3]
    nlinarith
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp habs).1 (Real.sqrt_nonneg 3)
  have hxy : 0 ≤ 3 * z.re + Real.sqrt 3 * z.im := by nlinarith
  have hqnorm : ‖infinitySchwarzValue * z‖ = ‖z‖ := by
    rw [norm_mul, infinityValue_norm, one_mul]
  have he : ‖1 - infinitySchwarzValue * z‖ ^ 2 =
      ‖1 + z‖ ^ 2 - 3 * z.re - Real.sqrt 3 * z.im := by
    rw [sub_eq_add_neg, norm_one_add_sq, norm_neg, hqnorm, norm_one_add_sq]
    simp only [neg_re, mul_re, infinityValue_re, infinityValue_im]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

lemma radius_prefactor_ratio {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) (hx : ‖z‖ ≤ 2 * z.re) :
    ‖(1 - infinitySchwarzValue * z) / (1 + z)‖ ≤ 1 := by
  rw [norm_div]
  apply (div_le_one (norm_pos_iff.mpr (one_add_ne_zero hz))).mpr
  exact radius_prefactor_norm hx

lemma radius_phase_coefficient : infinitySchwarzValue * (infinitySchwarzValue + 1) =
    -I * (Real.sqrt 3 : ℂ) := by
  calc
    _ = infinitySchwarzValue ^ 2 + infinitySchwarzValue := by ring
    _ = 2 * infinitySchwarzValue - 1 := by rw [infinityValue_square]; ring
    _ = _ := by
      apply Complex.ext
      · simp [mul_re, infinityValue_re, infinityValue_im]
      · simp [mul_im, infinityValue_re, infinityValue_im]
        ring

lemma radius_cubic_cancellation (z : ℂ) (a : ℝ) :
    infinitySchwarzValue * (1 - infinitySchwarzValue * z) ^ 2 *
        (1 + (a : ℂ) * infinitySchwarzValue * z) -
      infinitySchwarzValue * (1 + z) ^ 2 * (1 - (a : ℂ) * z) =
    I * ((Real.sqrt 3 * (2 - a) : ℝ) : ℂ) * z +
      infinitySchwarzValue * (1 - 2 * (a : ℂ)) *
        (infinitySchwarzValue ^ 2 - 1) * z ^ 2 := by
  calc
    _ = ((a : ℂ) - 2) * (infinitySchwarzValue * (infinitySchwarzValue + 1)) * z +
      infinitySchwarzValue * (1 - 2 * (a : ℂ)) *
        (infinitySchwarzValue ^ 2 - 1) * z ^ 2 +
      (a : ℂ) * infinitySchwarzValue * (infinitySchwarzValue ^ 3 + 1) * z ^ 3 := by ring
    _ = _ := by rw [radius_phase_coefficient, infinityValue_cube]; push_cast; ring

lemma radius_quadratic_coefficient {a : ℝ} (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) :
    ‖infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1)‖ ≤ 7 / 40 := by
  have he : infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1) =
      -((1 - 2 * a : ℝ) : ℂ) * (1 + infinitySchwarzValue) := by
    have hh := infinityValue_cube
    push_cast
    linear_combination (1 - 2 * (a : ℂ)) * hh
  have hnorm : ‖1 + infinitySchwarzValue‖ ≤ 7 / 4 := by
    have hh := norm_one_add_sq infinitySchwarzValue
    rw [infinityValue_re, infinityValue_norm] at hh
    nlinarith [norm_nonneg (1 + infinitySchwarzValue)]
  rw [he, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ha.2])]
  have hm := mul_le_mul (show 1 - 2 * a ≤ (1 / 10 : ℝ) by linarith [ha.1])
    hnorm (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  norm_num at hm
  exact hm

def radiusPerturbedQuotient (z : ℂ) (a : ℝ) (e0 e1 : ℂ) : ℂ :=
  infinitySchwarzValue * (1 - infinitySchwarzValue * z) ^ 2 *
    (1 + (a : ℂ) * infinitySchwarzValue * z + e1) /
      ((1 + z) ^ 2 * (1 - (a : ℂ) * z + e0))

lemma radius_main_perturbation_norm {z e : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2))
    (he : ‖e‖ ≤ 251 / 40000) :
    ‖-(radiusMainTerm z a) * e / (1 - (a : ℂ) * z + e)‖ ≤ 1 / 250 := by
  have hd := radius_perturbed_denominator hz ha he
  rw [norm_div, norm_mul, norm_neg]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - (a : ℂ) * z + e‖)).mpr
  have hh := mul_le_mul (radiusMainTerm_norm_le hz hx ha) he (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1085 / 2232)
  nlinarith

lemma radius_quadratic_perturbation_norm {z e : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2))
    (he : ‖e‖ ≤ 251 / 40000) :
    ‖infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1) * z ^ 2 /
      ((1 + z) ^ 2 * (1 - (a : ℂ) * z + e))‖ ≤ 7 / 1000 := by
  have hd := radius_perturbed_denominator hz ha he
  have hratio : ‖z ^ 2 / (1 + z) ^ 2‖ ≤ 1 / 31 := by
    have hh := mul_le_mul hz (norm_z_div_one_add_sq_le hz hx) (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have heq : z ^ 2 / (1 + z) ^ 2 = z * (z / (1 + z) ^ 2) := by ring
    rw [heq, norm_mul, norm_div, norm_pow]
    norm_num at hh
    exact hh
  have hid : infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1) *
      z ^ 2 / ((1 + z) ^ 2 * (1 - (a : ℂ) * z + e)) =
      (infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1)) *
        (z ^ 2 / (1 + z) ^ 2) / (1 - (a : ℂ) * z + e) := by
    rw [div_mul_eq_div_div, mul_div_assoc]
  rw [hid, norm_div, norm_mul]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - (a : ℂ) * z + e‖)).mpr
  have hh := mul_le_mul (radius_quadratic_coefficient ha) hratio (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 7 / 40)
  nlinarith

lemma radius_error_perturbation_norm {z e0 e1 : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2))
    (he0 : ‖e0‖ ≤ 251 / 40000) (he1 : ‖e1‖ ≤ 251 / 40000) :
    ‖infinitySchwarzValue *
      (((1 - infinitySchwarzValue * z) / (1 + z)) ^ 2 * e1 - e0) /
        (1 - (a : ℂ) * z + e0)‖ ≤ 3 / 200 := by
  have hd := radius_perturbed_denominator hz ha he0
  have hratio := pow_le_pow_left₀ (norm_nonneg _) (radius_prefactor_ratio hz hx) 2
  rw [norm_div, norm_mul, infinityValue_norm, one_mul]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - (a : ℂ) * z + e0‖)).mpr
  have hh := norm_sub_le (((1 - infinitySchwarzValue * z) / (1 + z)) ^ 2 * e1) e0
  rw [norm_mul, norm_pow] at hh
  have hp := mul_le_mul hratio he1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 ^ 2)
  nlinarith

private lemma radius_field_identity (A F e e1 U V b N Q : ℂ)
    (hA : A ≠ 0) (hF : F ≠ 0) (he : F + e ≠ 0)
    (hpoly : b * U ^ 2 * V - b * A ^ 2 * F = N + Q) :
    b * U ^ 2 * (V + e1) / (A ^ 2 * (F + e)) = b + N / (A ^ 2 * F) +
      (-(N / (A ^ 2 * F)) * e / (F + e)) + Q / (A ^ 2 * (F + e)) +
      b * ((U / A) ^ 2 * e1 - e) / (F + e) := by
  field_simp [hA, hF, he]
  linear_combination F * hpoly

lemma radius_quotient_decomposition {z e0 e1 : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2)) (he0 : ‖e0‖ ≤ 251 / 40000) :
    radiusPerturbedQuotient z a e0 e1 = infinitySchwarzValue + radiusMainTerm z a +
      (-(radiusMainTerm z a) * e0 / (1 - (a : ℂ) * z + e0)) +
      (infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1) * z ^ 2 /
        ((1 + z) ^ 2 * (1 - (a : ℂ) * z + e0))) +
      infinitySchwarzValue *
        (((1 - infinitySchwarzValue * z) / (1 + z)) ^ 2 * e1 - e0) /
          (1 - (a : ℂ) * z + e0) := by
  have hA := one_add_ne_zero hz
  have hF : 1 - (a : ℂ) * z ≠ 0 := norm_ne_zero_iff.mp (by
    have hh := radius_linear_denominator hz ha
    linarith)
  have hE : 1 - (a : ℂ) * z + e0 ≠ 0 := norm_ne_zero_iff.mp (by
    have hh := radius_perturbed_denominator hz ha he0
    linarith)
  have hc := radius_cubic_cancellation z a
  have hid := radius_field_identity (1 + z) (1 - (a : ℂ) * z) e0 e1
    (1 - infinitySchwarzValue * z) (1 + (a : ℂ) * infinitySchwarzValue * z)
    infinitySchwarzValue (I * ((Real.sqrt 3 * (2 - a) : ℝ) : ℂ) * z)
    (infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1) * z ^ 2)
    hA hF hE hc
  simpa only [radiusPerturbedQuotient, radiusMainTerm, div_mul_eq_div_div, mul_div_assoc]
    using hid

/-- A finite algebraic certificate; its inputs are later supplied by the actual kernels. -/
theorem radiusPerturbedQuotient_im_lt {z e0 e1 : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1 / 5)
    (hx : ‖z‖ ≤ 2 * z.re) (ha : a ∈ Icc (9 / 20 : ℝ) (1 / 2))
    (he0 : ‖e0‖ ≤ 251 / 40000) (he1 : ‖e1‖ ≤ 251 / 40000) :
    (radiusPerturbedQuotient z a e0 e1).im < -2 / 5 := by
  have hm := radiusMainTerm_im_le hz hx ha
  have h0 := radius_main_perturbation_norm hz hx ha he0
  have h1 := radius_quadratic_perturbation_norm hz hx ha he0
  have h2 := radius_error_perturbation_norm hz hx ha he0 he1
  have hi0 := (le_abs_self _).trans (abs_im_le_norm
    (-(radiusMainTerm z a) * e0 / (1 - (a : ℂ) * z + e0)))
  have hi1 := (le_abs_self _).trans (abs_im_le_norm
    (infinitySchwarzValue * (1 - 2 * (a : ℂ)) * (infinitySchwarzValue ^ 2 - 1) * z ^ 2 /
      ((1 + z) ^ 2 * (1 - (a : ℂ) * z + e0))))
  have hi2 := (le_abs_self _).trans (abs_im_le_norm
    (infinitySchwarzValue *
      (((1 - infinitySchwarzValue * z) / (1 + z)) ^ 2 * e1 - e0) /
        (1 - (a : ℂ) * z + e0)))
  have hs : (12 / 7 : ℝ) < Real.sqrt 3 := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  rw [radius_quotient_decomposition hz ha he0]
  simp only [add_im, infinityValue_im]
  linarith

end WP.Analysis.PainleveRadiusFive
