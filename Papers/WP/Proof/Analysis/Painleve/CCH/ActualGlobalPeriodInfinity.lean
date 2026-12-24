import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPositiveBoundaryPeriods
import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform normalization at infinity of the actual global period kernels. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveUnboundedSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods
open scoped Topology

def upperInfinity : Filter ℂ := cocompact ℂ ⊓ 𝓟 upperParameterDomain

def infinityPhase : ℂ := exp ((Real.pi : ℂ) * I / 3)
def infinityScale (s : ℂ) : ℂ := infinityPhase * cardanoZ s

def infinityRootConstant (k : Fin 3) : ℂ := cardanoOmega ^ k.val / infinityPhase

lemma infinityPhase_ne_zero : infinityPhase ≠ 0 := exp_ne_zero _
lemma infinityScale_ne_zero (s : ℂ) : infinityScale s ≠ 0 :=
  mul_ne_zero infinityPhase_ne_zero (cardanoZ_ne_zero s)
lemma infinityPhase_norm : ‖infinityPhase‖ = 1 := by simp [infinityPhase, norm_exp, mul_re]
lemma infinityScale_norm (s : ℂ) : ‖infinityScale s‖ = ‖cardanoZ s‖ := by
  simp [infinityScale, infinityPhase_norm]

lemma upperInfinity_memH : ∀ᶠ s : ℂ in upperInfinity, 0 < s.im :=
  (show ∀ᶠ s : ℂ in 𝓟 upperParameterDomain, 0 < s.im by simp [upperParameterDomain]).filter_mono
    inf_le_right

lemma upperInfinity_norm_tendsto : Tendsto norm upperInfinity atTop :=
  tendsto_norm_cocompact_atTop.mono_left inf_le_left

/-- A uniform exact algebraic estimate, not a single-ray asymptotic. -/
theorem cardanoQ_infinity_error {s : ℂ} (hs : 0 < s.im) : ‖cardanoQ s + 3 * s‖ ≤ 3 := by
  have hh := cardanoQ_add_inv hs
  have he : cardanoQ s + 3 * s = -2 - (cardanoQ s)⁻¹ := by
    dsimp [cardanoA] at hh
    linear_combination hh
  have hi : ‖(cardanoQ s)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (lt_trans zero_lt_one (cardanoQ_norm_gt_one hs))).mpr
      (cardanoQ_norm_gt_one hs).le
  rw [he]
  calc
    ‖(-2 : ℂ) - (cardanoQ s)⁻¹‖ ≤ ‖(-2 : ℂ)‖ + ‖(cardanoQ s)⁻¹‖ := norm_sub_le _ _
    _ ≤ 3 := by
      have hi' : ‖cardanoQ s‖⁻¹ ≤ 1 := by simpa only [norm_inv, Function.comp_def] using hi
      norm_num
      linarith

lemma cardanoQ_infinity_growth {s : ℂ} (hs : 0 < s.im) :
    3 * ‖s‖ - 3 ≤ ‖cardanoQ s‖ := by
  have hh := norm_sub_le (cardanoQ s + 3 * s) (cardanoQ s)
  have he : cardanoQ s + 3 * s - cardanoQ s = 3 * s := by ring
  rw [he, norm_mul] at hh
  norm_num at hh
  linarith [cardanoQ_infinity_error hs]

lemma cardanoQ_norm_tendsto_infinity : Tendsto (fun s => ‖cardanoQ s‖) upperInfinity atTop := by
  apply Filter.tendsto_atTop.mpr
  intro a
  filter_upwards [upperInfinity_memH,
    upperInfinity_norm_tendsto.eventually_ge_atTop ((a + 3) / 3)] with s hs hn
  linarith [cardanoQ_infinity_growth hs]

lemma infinityScale_norm_cube {s : ℂ} (hs : 0 < s.im) :
    ‖infinityScale s‖ ^ 3 = ‖cardanoQ s‖ := by
  rw [infinityScale_norm]
  simpa only [norm_pow] using congrArg norm (cardanoZ_cube hs)

lemma infinityScale_norm_tendsto : Tendsto (fun s => ‖infinityScale s‖) upperInfinity atTop := by
  apply Filter.tendsto_atTop.mpr
  intro a
  filter_upwards [upperInfinity_memH,
    cardanoQ_norm_tendsto_infinity.eventually_gt_atTop ((max a 0) ^ 3)] with s hs hq
  by_contra! hn
  have ha : ‖infinityScale s‖ ≤ max a 0 := (le_of_lt hn).trans (le_max_left _ _)
  have hc := pow_le_pow_left₀ (norm_nonneg (infinityScale s)) ha 3
  rw [infinityScale_norm_cube hs] at hc
  linarith

lemma infinityScale_inv_tendsto : Tendsto (fun s => (infinityScale s)⁻¹) upperInfinity (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def] using
    tendsto_inv_atTop_zero.comp infinityScale_norm_tendsto

lemma infinityRootConstant_ne_zero (k : Fin 3) : infinityRootConstant k ≠ 0 :=
  div_ne_zero (pow_ne_zero _ cardanoOmega_ne_zero) infinityPhase_ne_zero

lemma infinityRootConstant_norm (k : Fin 3) : ‖infinityRootConstant k‖ = 1 := by
  have hO : ‖cardanoOmega‖ = 1 := by simp [cardanoOmega, norm_exp, mul_re]
  simp [infinityRootConstant, norm_pow, hO, infinityPhase_norm]

lemma scaledRoot_exact (k : Fin 3) (s : ℂ) :
    cardanoRoot k s / infinityScale s = infinityRootConstant k - (infinityScale s)⁻¹ +
      (infinityRootConstant k)⁻¹ * (infinityScale s)⁻¹ ^ 2 := by
  have he : cardanoW k s = infinityRootConstant k * infinityScale s := by
    unfold cardanoW infinityRootConstant infinityScale
    field_simp [infinityPhase_ne_zero]
  rw [cardanoRoot, he]
  field_simp [infinityScale_ne_zero s, infinityRootConstant_ne_zero k]
  ring

theorem scaledRoot_tendsto (k : Fin 3) :
    Tendsto (fun s => cardanoRoot k s / infinityScale s) upperInfinity
      (𝓝 (infinityRootConstant k)) := by
  have hc : Tendsto (fun _ : ℂ => infinityRootConstant k) upperInfinity
      (𝓝 (infinityRootConstant k)) := tendsto_const_nhds
  have hi : Tendsto (fun _ : ℂ => (infinityRootConstant k)⁻¹) upperInfinity
      (𝓝 ((infinityRootConstant k)⁻¹)) := tendsto_const_nhds
  have hh := (hc.sub infinityScale_inv_tendsto).add
    (hi.mul (infinityScale_inv_tendsto.pow 2))
  simpa only [sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero,
    ← scaledRoot_exact] using hh


lemma infinityScale_exp (s : ℂ) :
    infinityScale s = exp (log (cardanoQ s) / 3 + (Real.pi : ℂ) * I / 3) := by
  rw [infinityScale, infinityPhase, cardanoZ, ← exp_add]
  congr 1
  ring

lemma infinityScale_re_pos {s : ℂ} (hs : 0 < s.im) : 0 < (infinityScale s).re := by
  rw [infinityScale_exp, exp_re]
  apply mul_pos (Real.exp_pos _)
  have hb := cardanoTheta_bounds hs
  have he : (log (cardanoQ s) / 3 + (Real.pi : ℂ) * I / 3).im =
      cardanoTheta s + Real.pi / 3 := by simp [cardanoTheta, Complex.log_im]
  rw [he]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

lemma sqrt_mul_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    sqrt (a * b) = sqrt a * sqrt b := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hAa := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have hAb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have he : log (a * b) = log a + log b :=
    Complex.log_mul ha0 hb0 ⟨by linarith, by linarith⟩
  change (a * b) ^ (2⁻¹ : ℂ) = a ^ (2⁻¹ : ℂ) * b ^ (2⁻¹ : ℂ)
  rw [cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), cpow_def_of_ne_zero ha0,
    cpow_def_of_ne_zero hb0, he, add_mul, exp_add]

lemma infinityPhase_re : infinityPhase.re = 1 / 2 := by
  simp [infinityPhase, exp_re, mul_re, mul_im, Real.cos_pi_div_three]
lemma infinityPhase_im : infinityPhase.im = Real.sqrt 3 / 2 := by
  simp [infinityPhase, exp_im, mul_re, mul_im, Real.sin_pi_div_three]
lemma infinityPhase_cube : infinityPhase ^ 3 = -1 := by
  rw [infinityPhase, ← exp_nat_mul]
  convert Complex.exp_pi_mul_I using 1
  congr 1
  ring
lemma omega_eq_phase_square : cardanoOmega = infinityPhase ^ 2 := by
  rw [cardanoOmega, infinityPhase, ← exp_nat_mul]
  congr 1
  ring
lemma infinityRootConstant_zero : infinityRootConstant 0 = infinityPhase⁻¹ := by
  simp [infinityRootConstant]
lemma infinityRootConstant_one : infinityRootConstant 1 = infinityPhase := by
  rw [infinityRootConstant]
  norm_num
  rw [omega_eq_phase_square]
  field_simp [infinityPhase_ne_zero]
lemma infinityRootConstant_two : infinityRootConstant 2 = -1 := by
  rw [infinityRootConstant]
  norm_num
  rw [omega_eq_phase_square]
  apply (div_eq_iff infinityPhase_ne_zero).mpr
  linear_combination infinityPhase * infinityPhase_cube

lemma infinityPhase_inv_re : (infinityPhase⁻¹).re = 1 / 2 := by
  rw [inv_re, normSq_eq_norm_sq, infinityPhase_norm, infinityPhase_re]
  norm_num
lemma infinityPhase_inv_im : (infinityPhase⁻¹).im = -Real.sqrt 3 / 2 := by
  rw [inv_im, normSq_eq_norm_sq, infinityPhase_norm, infinityPhase_im]
  ring

def normalizedJShape (v : Fin 3 → ℂ) : ℂ :=
  (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) * (v 0 - v 2) ^ 2 * rightSqrt (v 0 - v 2) *
    lowerKernelIntegral ((v 0 - v 1) / (v 0 - v 2))
def normalizedHatShape (v : Fin 3 → ℂ) : ℂ :=
  (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) * (v 0 - v 1) ^ 2 *
    rightKernelIntegral (v 1 - v 2, v 0 - v 1)

lemma normalizedJShape_continuousAt {v : Fin 3 → ℂ} (hv : v 0 - v 2 ≠ 0) :
    ContinuousAt normalizedJShape v := by
  have ha : Continuous (fun v : Fin 3 → ℂ => v 0 - v 2) := by fun_prop
  have hb : Continuous (fun v : Fin 3 → ℂ => v 0 - v 1) := by fun_prop
  exact ((continuous_const.mul (ha.pow 2)).mul
    (rightSqrt_continuous.comp ha)).continuousAt.mul
      (lowerKernelIntegral_continuous.continuousAt.comp (hb.continuousAt.div ha.continuousAt hv))

lemma normalizedHatShape_continuous : Continuous normalizedHatShape := by
  have ha : Continuous (fun v : Fin 3 → ℂ => v 0 - v 1) := by fun_prop
  have hp : Continuous (fun v : Fin 3 → ℂ => (v 1 - v 2, v 0 - v 1)) := by fun_prop
  exact (continuous_const.mul (ha.pow 2)).mul (rightKernelIntegral_continuous.comp hp)

lemma infinityTriple_gap_re :
    (infinityRootConstant 0 - infinityRootConstant 2).re = 3 / 2 ∧
      (infinityRootConstant 1 - infinityRootConstant 2).re = 3 / 2 := by
  rw [infinityRootConstant_zero, infinityRootConstant_one, infinityRootConstant_two]
  simp only [sub_re, neg_re, one_re, infinityPhase_inv_re, infinityPhase_re]
  norm_num

lemma scaledRoots_tendsto :
    Tendsto (fun s k => cardanoRoot k s / infinityScale s) upperInfinity
      (𝓝 infinityRootConstant) := tendsto_pi_nhds.mpr scaledRoot_tendsto

lemma scaledTriangle_eventually_right : ∀ᶠ s : ℂ in upperInfinity,
    0 < ((cardanoRoot 0 s - cardanoRoot 2 s) / infinityScale s).re ∧
      0 < ((cardanoRoot 1 s - cardanoRoot 2 s) / infinityScale s).re := by
  have hA := Complex.continuous_re.continuousAt.tendsto.comp
    ((scaledRoot_tendsto 0).sub (scaledRoot_tendsto 2))
  have hB := Complex.continuous_re.continuousAt.tendsto.comp
    ((scaledRoot_tendsto 1).sub (scaledRoot_tendsto 2))
  have hLA : (0 : ℝ) < (infinityRootConstant 0 - infinityRootConstant 2).re := by
    rw [infinityTriple_gap_re.1]
    norm_num
  have hLB : (0 : ℝ) < (infinityRootConstant 1 - infinityRootConstant 2).re := by
    rw [infinityTriple_gap_re.2]
    norm_num
  filter_upwards [hA.eventually (Ioi_mem_nhds hLA), hB.eventually (Ioi_mem_nhds hLB)]
    with s hA hB
  simpa only [sub_div, Function.comp_def] using And.intro hA hB


lemma normalized_actual_J {s : ℂ} (hs : 0 < s.im)
    (hA : 0 < ((cardanoRoot 0 s - cardanoRoot 2 s) / infinityScale s).re) :
    globalOriginalJ s / (infinityScale s ^ 2 * sqrt (infinityScale s)) =
      normalizedJShape (fun k => cardanoRoot k s / infinityScale s) := by
  let v := fun k => cardanoRoot k s / infinityScale s
  have hA' : 0 < (v 0 - v 2).re := by simpa [v, sub_div] using hA
  have ha : segmentScale s = infinityScale s * (v 0 - v 2) := by
    dsimp [v, segmentScale, nativeRoot1, nativeRoot3]
    field_simp [infinityScale_ne_zero s]
  have hd : cardanoRoot 0 s - cardanoRoot 2 s ≠ 0 := segmentScale_ne_zero hs
  have hζ : segmentZeta s = (v 0 - v 1) / (v 0 - v 2) := by
    rw [segmentZeta_formula hs]
    dsimp [v, segmentScale, nativeRoot1, nativeRoot2, nativeRoot3]
    field_simp [infinityScale_ne_zero s, hd]
  rw [actualJ_auxiliary_kernel hs, ha, hζ,
    sqrt_mul_of_re_pos (infinityScale_re_pos hs) hA']
  change _ = normalizedJShape v
  rw [normalizedJShape, rightSqrt_eq hA'.le]
  field_simp [infinityScale_ne_zero s,
    complex_sqrt_ne_zero (infinityScale_ne_zero s)]

lemma affine_right_pos {a b : ℂ} (ha : 0 < a.re) (hab : 0 < (a + b).re)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (a + b * (t : ℂ)).re := by
  have he : (a + b * (t : ℂ)).re = (1 - t) * a.re + t * (a + b).re := by
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    ring
  rw [he]
  by_cases ht0 : t = 0
  · simpa [ht0] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hab)

lemma normalized_actual_Hat {s : ℂ} (hs : 0 < s.im)
    (hA : 0 < ((cardanoRoot 0 s - cardanoRoot 2 s) / infinityScale s).re)
    (hB : 0 < ((cardanoRoot 1 s - cardanoRoot 2 s) / infinityScale s).re) :
    globalOriginalHat s / (infinityScale s ^ 2 * sqrt (infinityScale s)) =
      normalizedHatShape (fun k => cardanoRoot k s / infinityScale s) := by
  let v := fun k => cardanoRoot k s / infinityScale s
  have hA' : 0 < (v 0 - v 2).re := by simpa [v, sub_div] using hA
  have hB' : 0 < (v 1 - v 2).re := by simpa [v, sub_div] using hB
  have ha : hatSegmentScale s = infinityScale s * (v 0 - v 1) := by
    dsimp [v, hatSegmentScale, nativeRoot2, nativeRoot3]
    field_simp [infinityScale_ne_zero s]
  have hpath (t : ℝ) : nativeRoot2 s - nativeRoot1 s + hatSegmentScale s * (t : ℂ) =
      infinityScale s * ((v 1 - v 2) + (v 0 - v 1) * (t : ℂ)) := by
    dsimp [v, hatSegmentScale, nativeRoot1, nativeRoot2, nativeRoot3]
    field_simp [infinityScale_ne_zero s]
  have hI : rightKernelIntegral (nativeRoot2 s - nativeRoot1 s, hatSegmentScale s) =
      sqrt (infinityScale s) * rightKernelIntegral (v 1 - v 2, v 0 - v 1) := by
    unfold rightKernelIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    have hp : 0 < ((v 1 - v 2) + (v 0 - v 1) * (t : ℂ)).re :=
      affine_right_pos hB' (by simpa using hA') ht'
    have hactual : 0 ≤ (nativeRoot2 s - nativeRoot1 s +
        hatSegmentScale s * (t : ℂ)).re := by
      have hh := hatSegmentPoint_right_of_r1 hs ht'
      simp only [hatSegmentPoint, add_re, sub_re] at hh ⊢
      linarith
    dsimp only
    rw [rightSqrt_eq hactual, rightSqrt_eq hp.le, hpath,
      sqrt_mul_of_re_pos (infinityScale_re_pos hs) hp]
    ring
  rw [actualHat_auxiliary_kernel hs, hI, ha]
  change _ = normalizedHatShape v
  unfold normalizedHatShape
  field_simp [infinityScale_ne_zero s,
    complex_sqrt_ne_zero (infinityScale_ne_zero s)]

theorem actual_global_normalized_limits :
    Tendsto (fun s => globalOriginalJ s /
      (infinityScale s ^ 2 * sqrt (infinityScale s))) upperInfinity
        (𝓝 (normalizedJShape infinityRootConstant)) ∧
    Tendsto (fun s => globalOriginalHat s /
      (infinityScale s ^ 2 * sqrt (infinityScale s))) upperInfinity
        (𝓝 (normalizedHatShape infinityRootConstant)) := by
  have hd : infinityRootConstant 0 - infinityRootConstant 2 ≠ 0 := by
    intro he
    have hh := infinityTriple_gap_re.1
    rw [he, zero_re] at hh
    norm_num at hh
  constructor
  · apply ((normalizedJShape_continuousAt hd).tendsto.comp scaledRoots_tendsto).congr'
    filter_upwards [upperInfinity_memH, scaledTriangle_eventually_right] with s hs hh
    exact (normalized_actual_J hs hh.1).symm
  · apply (normalizedHatShape_continuous.continuousAt.tendsto.comp scaledRoots_tendsto).congr'
    filter_upwards [upperInfinity_memH, scaledTriangle_eventually_right] with s hs hh
    exact (normalized_actual_Hat hs hh.1 hh.2).symm


def infinitySchwarzValue : ℂ := infinityPhase⁻¹

lemma infinityValue_re : infinitySchwarzValue.re = 1 / 2 := infinityPhase_inv_re
lemma infinityValue_im : infinitySchwarzValue.im = -Real.sqrt 3 / 2 := infinityPhase_inv_im
lemma infinityValue_im_neg : infinitySchwarzValue.im < 0 := by
  rw [infinityValue_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)
lemma infinityValue_norm : ‖infinitySchwarzValue‖ = 1 := by
  rw [infinitySchwarzValue, norm_inv, infinityPhase_norm]
  norm_num
lemma infinityValue_ne_zero : infinitySchwarzValue ≠ 0 := inv_ne_zero infinityPhase_ne_zero
lemma infinityValue_cube : infinitySchwarzValue ^ 3 = -1 := by
  rw [infinitySchwarzValue, inv_pow, infinityPhase_cube]
  norm_num
lemma infinityPhase_eq_one_sub_value : infinityPhase = 1 - infinitySchwarzValue := by
  apply Complex.ext <;>
    norm_num [infinityPhase_re, infinityPhase_im, infinityValue_re, infinityValue_im]
  ring
lemma infinityValue_square : infinitySchwarzValue ^ 2 = infinitySchwarzValue - 1 := by
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    norm_num [pow_two, mul_re, mul_im, infinityValue_re, infinityValue_im] <;> nlinarith [h3]

lemma infinityGap_square : (1 + infinitySchwarzValue) ^ 2 = 3 * infinitySchwarzValue := by
  linear_combination infinityValue_square
lemma infinityGap_re : (1 + infinitySchwarzValue).re = 3 / 2 := by
  simp only [add_re, one_re, infinityValue_re]
  norm_num
lemma infinityGap_ne_zero : 1 + infinitySchwarzValue ≠ 0 := by
  intro he
  have hh := infinityGap_re
  rw [he, zero_re] at hh
  norm_num at hh
lemma infinityGap23 : infinitySchwarzValue - infinityPhase = -I * (Real.sqrt 3 : ℂ) := by
  apply Complex.ext <;> simp [infinityValue_re, infinityValue_im, infinityPhase_re,
    infinityPhase_im, mul_re, mul_im]
  ring

lemma infinityGap_sqrt : sqrt (1 + infinitySchwarzValue) =
    infinitySchwarzValue * triangleKappa * ((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) := by
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr : (((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ)) ^ 2 = (Real.sqrt 3 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have he : infinitySchwarzValue ^ 2 * I * (Real.sqrt 3 : ℂ) =
      1 + infinitySchwarzValue := by
    have h33 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
    apply Complex.ext <;>
      norm_num [pow_two, mul_re, mul_im, infinityValue_re, infinityValue_im] <;>
        nlinarith [h3, h33]
  apply eq_of_square_of_re_pos
  · rw [lowerSqrt_square, mul_pow, mul_pow, triangleKappa_square, hr, he]
  · exact lowerSqrt_re_pos_of_re_pos (by rw [infinityGap_re]; norm_num)
  · have hk := triangleKappa_re_pos
    have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hss : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.mpr hs
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, mul_zero, sub_zero,
      infinityValue_re, infinityValue_im, triangleKappa_im_eq_re]
    nlinarith [mul_pos hk hs]

lemma infinityLowerIntegral_re_pos : 0 < (lowerKernelIntegral infinitySchwarzValue).re := by
  let f := fun t : ℝ => (segmentWeight t : ℂ) * lowerBankSqrt (infinitySchwarzValue - (t : ℂ))
  have hf : Continuous f := by
    apply (Complex.continuous_ofReal.comp segmentWeight_continuous).mul
    apply lowerBankSqrt_continuous.comp
    fun_prop
  have hR (t : ℝ) : 0 < (lowerBankSqrt (infinitySchwarzValue - (t : ℂ))).re := by
    have hi : (infinitySchwarzValue - (t : ℂ)).im < 0 := by simpa using infinityValue_im_neg
    rw [← sqrt_eq_lowerBank hi]
    exact sqrt_re_pos_of_im_ne hi.ne
  have hn (t : ℝ) : 0 ≤ (f t).re := by
    simpa [f, mul_re] using mul_nonneg (segmentWeight_nonneg t) (hR t).le
  have hp : 0 < (f (1 / 2)).re := by
    have hq : 0 < segmentWeight (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    simpa [f, mul_re] using mul_pos hq (hR (1 / 2))
  have hh : 0 < ∫ t : ℝ in (0 : ℝ)..1, (f t).re := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      (Complex.continuous_re.comp hf).continuousOn
    · intro t _ht
      exact hn t
    · exact ⟨1 / 2, by norm_num, hp⟩
  have he : (lowerKernelIntegral infinitySchwarzValue).re =
      ∫ t : ℝ in (0 : ℝ)..1, (f t).re :=
    (intervalIntegral.intervalIntegral_re (hf.intervalIntegrable 0 1)).symm
  rwa [he]

lemma infinityHatKernel_rotation (t : ℝ) :
    rightSqrt ((infinityPhase + 1) + (infinitySchwarzValue - infinityPhase) * (t : ℂ)) =
      triangleKappa * ((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) *
        lowerBankSqrt (infinitySchwarzValue - (t : ℂ)) := by
  have hi : (infinitySchwarzValue - (t : ℂ)).im < 0 := by simpa using infinityValue_im_neg
  have he : (infinityPhase + 1) + (infinitySchwarzValue - infinityPhase) * (t : ℂ) =
      (I * (infinitySchwarzValue - (t : ℂ))) * (Real.sqrt 3 : ℂ) := by
    have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> norm_num [mul_re, mul_im, infinityPhase_re, infinityPhase_im,
      infinityValue_re, infinityValue_im] <;> nlinarith [h3]
  have hr : 0 < (I * (infinitySchwarzValue - (t : ℂ))).re := by
    simpa [mul_re] using neg_pos.mpr hi
  have hr' : 0 < (((infinityPhase + 1) +
      (infinitySchwarzValue - infinityPhase) * (t : ℂ))).re := by
    rw [he]
    simpa [mul_re] using mul_pos hr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  rw [rightSqrt_eq hr'.le, he, sqrt_mul_real_nonneg hr (Real.sqrt_nonneg 3),
    sqrt_I_mul_of_im_neg hi, sqrt_eq_lowerBank hi]
  ring

lemma infinityHatIntegral_rotation :
    rightKernelIntegral (infinityPhase + 1, infinitySchwarzValue - infinityPhase) =
      triangleKappa * ((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) *
        lowerKernelIntegral infinitySchwarzValue := by
  unfold rightKernelIntegral lowerKernelIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp only
  rw [infinityHatKernel_rotation]
  ring

lemma infinityZeta : (infinitySchwarzValue - infinityPhase) / (1 + infinitySchwarzValue) =
    infinitySchwarzValue := by
  apply (div_eq_iff infinityGap_ne_zero).mpr
  rw [infinityPhase_eq_one_sub_value]
  linear_combination -infinityValue_square

lemma normalizedOriginalJ_limit_ne_zero : normalizedJShape infinityRootConstant ≠ 0 := by
  have hi : lowerKernelIntegral infinitySchwarzValue ≠ 0 := by
    intro he
    have hh := infinityLowerIntegral_re_pos
    simp [he] at hh
  unfold normalizedJShape
  rw [infinityRootConstant_zero, infinityRootConstant_one, infinityRootConstant_two]
  change (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
    (infinitySchwarzValue - -1) ^ 2 * rightSqrt (infinitySchwarzValue - -1) *
      lowerKernelIntegral ((infinitySchwarzValue - infinityPhase) /
        (infinitySchwarzValue - -1)) ≠ 0
  rw [show infinitySchwarzValue - -1 = 1 + infinitySchwarzValue by ring,
    infinityZeta, rightSqrt_eq (by rw [infinityGap_re]; norm_num)]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      native_vertical_scale_ne_zero) (pow_ne_zero 2 infinityGap_ne_zero))
    (complex_sqrt_ne_zero infinityGap_ne_zero)) hi

lemma normalizedOriginalPair_limit_phase :
    normalizedHatShape infinityRootConstant =
      infinitySchwarzValue * normalizedJShape infinityRootConstant := by
  unfold normalizedHatShape normalizedJShape
  rw [infinityRootConstant_zero, infinityRootConstant_one, infinityRootConstant_two]
  change (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
    (infinitySchwarzValue - infinityPhase) ^ 2 *
      rightKernelIntegral (infinityPhase - -1, infinitySchwarzValue - infinityPhase) =
    infinitySchwarzValue * ((-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      (infinitySchwarzValue - -1) ^ 2 * rightSqrt (infinitySchwarzValue - -1) *
        lowerKernelIntegral ((infinitySchwarzValue - infinityPhase) /
          (infinitySchwarzValue - -1)))
  rw [show infinityPhase - -1 = infinityPhase + 1 by ring,
    show infinitySchwarzValue - -1 = 1 + infinitySchwarzValue by ring,
    infinityZeta, rightSqrt_eq (by rw [infinityGap_re]; norm_num),
    infinityHatIntegral_rotation, infinityGap23, infinityGap_square, infinityGap_sqrt]
  have hB : (-I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    have h3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    rw [mul_pow, neg_sq, I_sq, h3]
    ring
  rw [hB]
  linear_combination (-3 * (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) * triangleKappa *
    ((Real.sqrt (Real.sqrt 3) : ℝ) : ℂ) * lowerKernelIntegral infinitySchwarzValue) *
      infinityValue_cube

/-- The actual whole-H limit has the original phase, fixed by the two kernels. -/
theorem globalOriginalSchwarz_infinity :
    Tendsto globalOriginalSchwarz upperInfinity (𝓝 infinitySchwarzValue) := by
  have hh := actual_global_normalized_limits.2.div actual_global_normalized_limits.1
    normalizedOriginalJ_limit_ne_zero
  have he : normalizedHatShape infinityRootConstant / normalizedJShape infinityRootConstant =
      infinitySchwarzValue := by
    rw [normalizedOriginalPair_limit_phase,
      mul_div_cancel_right₀ _ normalizedOriginalJ_limit_ne_zero]
  rw [he] at hh
  apply hh.congr'
  filter_upwards [upperInfinity_memH] with s hs
  change (globalOriginalHat s / (infinityScale s ^ 2 * sqrt (infinityScale s))) /
    (globalOriginalJ s / (infinityScale s ^ 2 * sqrt (infinityScale s))) =
      globalOriginalHat s / globalOriginalJ s
  field_simp [infinityScale_ne_zero s, complex_sqrt_ne_zero (infinityScale_ne_zero s),
    globalOriginalJ_ne_zero hs]


lemma infinityValue_original_phase : infinitySchwarzValue = exp (-((Real.pi : ℂ) * I / 3)) := by
  rw [infinitySchwarzValue, infinityPhase, ← exp_neg]

/-- The filter limit is genuinely uniform over every direction in H. -/
theorem globalOriginalSchwarz_infinity_uniform (e : ℝ) (he : 0 < e) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, 0 < s.im → R ≤ ‖s‖ →
      ‖globalOriginalSchwarz s - infinitySchwarzValue‖ < e := by
  have hh := (Metric.tendsto_nhds.mp globalOriginalSchwarz_infinity) e he
  change {s : ℂ | dist (globalOriginalSchwarz s) infinitySchwarzValue < e} ∈
    cocompact ℂ ⊓ 𝓟 upperParameterDomain at hh
  rw [mem_inf_principal, ← Metric.cobounded_eq_cocompact] at hh
  obtain ⟨r, _hr, hb⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hh
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro s hs hn
  have hr : r ≤ ‖s‖ := (le_max_left _ _).trans hn
  simpa only [Set.mem_ofPred_eq, dist_eq_norm] using hb hr hs

/-- This follows from the full upper-domain estimate and true incoming traces,
not from identifying a raw total value on the positive ray. -/
theorem positiveSchwarz_infinity :
    Tendsto positiveSchwarz atTop (𝓝 infinitySchwarzValue) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨R, hR, hb⟩ := globalOriginalSchwarz_infinity_uniform (e / 2) (half_pos he)
  refine ⟨R + 1, ?_⟩
  intro x hx
  have hxp : 0 < x := by linarith
  have := upper_real_neBot x
  have hxN : ‖(x : ℂ)‖ = x := by simp [abs_of_pos hxp]
  have hn : Tendsto norm (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 ‖(x : ℂ)‖) :=
    continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (x : ℂ), R < ‖s‖ :=
    hn.eventually (Ioi_mem_nhds (by rw [hxN]; linarith))
  have hle : ‖positiveSchwarz x - infinitySchwarzValue‖ ≤ e / 2 := by
    apply le_of_tendsto ((positiveSchwarz_upper_trace hxp).sub_const infinitySchwarzValue).norm
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hn
    exact (hb s hs hn.le).le
  simpa only [dist_eq_norm] using hle.trans_lt (by linarith : e / 2 < e)

instance upperInfinity_neBot : NeBot upperInfinity := by
  change NeBot (cocompact ℂ ⊓ 𝓟 upperParameterDomain)
  rw [← Metric.cobounded_eq_cocompact]
  apply Filter.hasBasis_cobounded_norm.inf_principal_neBot_iff.mpr
  intro R _hR
  let a : ℝ := max R 0 + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_right R 0]
  refine ⟨(a : ℂ) * I, ?_, ?_⟩
  · change R ≤ ‖(a : ℂ) * I‖
    simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    linarith [le_max_left R 0]
  · change 0 < ((a : ℂ) * I).im
    simpa using ha

end WP.Analysis.PainleveUnboundedSchwarz
