import Papers.WP.Proof.Analysis.Painleve.CCH.ActualInfinitySmallParameter

/-! Explicit square-root remainder and the actual shared equilateral kernel.
All constants are proved bounds, not numerical inputs or asymptotic premises. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveRadiusFive
open Complex Set Filter Metric MeasureTheory
open PainleveCardano PainleveNativeElliptic PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveNativeLowerContour PainleveNativeExpandedLower
open scoped _root_.Topology

lemma sqrt_re_square (z : ℂ) : (sqrt z).re ^ 2 - (sqrt z).im ^ 2 = z.re := by
  have h := congrArg Complex.re (lowerSqrt_square z)
  simpa only [pow_two, mul_re] using h

lemma sqrt_norm_square (z : ℂ) : (sqrt z).re ^ 2 + (sqrt z).im ^ 2 = ‖z‖ := by
  have h := congrArg norm (lowerSqrt_square z)
  rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simpa only [pow_two] using h

def rootTaylor3 (z : ℂ) : ℂ := 1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16

lemma rootTaylor3_norm_sub_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    ‖rootTaylor3 z - 1‖ ≤ 1 / 5 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h3 := pow_le_pow_left₀ (norm_nonneg z) hz 3
  have he : rootTaylor3 z - 1 = z / 2 - z ^ 2 / 8 + z ^ 3 / 16 := by
    unfold rootTaylor3
    ring
  rw [he]
  calc
    _ ≤ ‖z / 2 - z ^ 2 / 8‖ + ‖z ^ 3 / 16‖ := norm_add_le _ _
    _ ≤ (‖z / 2‖ + ‖z ^ 2 / 8‖) + ‖z ^ 3 / 16‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ 1 / 5 := by
      simp only [norm_div, norm_pow, Complex.norm_ofNat]
      norm_num at h2 h3 ⊢
      linarith

lemma sqrt_one_add_re_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    4 / 5 ≤ (sqrt (1 + z)).re := by
  have hr := lowerSqrt_re_nonneg (1 + z)
  have hs := sqrt_re_square (1 + z)
  have hl := (abs_le.mp (abs_re_le_norm z)).1
  simp only [add_re, one_re] at hs
  nlinarith [sq_nonneg (sqrt (1 + z)).im]

lemma rootTaylor3_re_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    4 / 5 ≤ (rootTaylor3 z).re := by
  have hh := rootTaylor3_norm_sub_one hz
  have hl := (abs_le.mp (abs_re_le_norm (rootTaylor3 z - 1))).1
  simp only [sub_re, one_re] at hl
  linarith

lemma rootTaylor3_residual (z : ℂ) :
    1 + z - rootTaylor3 z ^ 2 = -(5 / 64) * z ^ 4 + z ^ 5 / 64 - z ^ 6 / 256 := by
  unfold rootTaylor3
  ring

lemma rootTaylor3_residual_norm {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    ‖1 + z - rootTaylor3 z ^ 2‖ ≤ 521 / 4000000 := by
  have h4 := pow_le_pow_left₀ (norm_nonneg z) hz 4
  have h5 := pow_le_pow_left₀ (norm_nonneg z) hz 5
  have h6 := pow_le_pow_left₀ (norm_nonneg z) hz 6
  rw [rootTaylor3_residual]
  calc
    _ ≤ ‖-(5 / 64 : ℂ) * z ^ 4 + z ^ 5 / 64‖ + ‖z ^ 6 / 256‖ := norm_sub_le _ _
    _ ≤ (‖-(5 / 64 : ℂ) * z ^ 4‖ + ‖z ^ 5 / 64‖) + ‖z ^ 6 / 256‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ 521 / 4000000 := by
      simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
      norm_num at h4 h5 h6 ⊢
      linarith

/-- A completely algebraic finite remainder, without a binomial-series axiom. -/
theorem rootTaylor3_error {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    ‖sqrt (1 + z) - rootTaylor3 z‖ ≤ 1 / 5000 := by
  have hden : 1 ≤ ‖sqrt (1 + z) + rootTaylor3 z‖ := by
    have hh := (le_abs_self _).trans (abs_re_le_norm (sqrt (1 + z) + rootTaylor3 z))
    simp only [add_re] at hh
    linarith [sqrt_one_add_re_lower hz, rootTaylor3_re_lower hz]
  have he : (sqrt (1 + z) - rootTaylor3 z) * (sqrt (1 + z) + rootTaylor3 z) =
      1 + z - rootTaylor3 z ^ 2 := by
    calc
      _ = sqrt (1 + z) ^ 2 - rootTaylor3 z ^ 2 := by ring
      _ = _ := by rw [lowerSqrt_square]
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have hh := rootTaylor3_residual_norm hz
  nlinarith [norm_nonneg (sqrt (1 + z) - rootTaylor3 z)]

def infinityBase (t : ℝ) : ℂ := 3 / 2 + I * ((Real.sqrt 3 : ℂ) / 2 - Real.sqrt 3 * (t : ℂ))

lemma infinityBase_re (t : ℝ) : (infinityBase t).re = 3 / 2 := by
  simp [infinityBase, mul_re, mul_im]

lemma infinityBase_norm_sq (t : ℝ) :
    ‖infinityBase t‖ ^ 2 = 3 * (t ^ 2 - t + 1) := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [infinityBase, add_re, add_im, div_re, div_im, mul_re, mul_im,
    I_re, I_im, zero_mul, one_mul, mul_zero,
    ofReal_re, ofReal_im, sub_re, sub_im, add_zero, sub_zero, zero_sub]
  norm_num
  nlinarith

lemma infinityBase_norm_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    3 / 2 ≤ ‖infinityBase t‖ ∧ ‖infinityBase t‖ ≤ 7 / 4 := by
  have hn := infinityBase_norm_sq t
  have h0 := norm_nonneg (infinityBase t)
  have hp : t * (1 - t) ≥ 0 := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]

lemma infinityBase_sqrt_re_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    6 / 5 ≤ (sqrt (infinityBase t)).re ∧ (sqrt (infinityBase t)).re ≤ 13 / 10 := by
  have ha := sqrt_re_square (infinityBase t)
  have hb := sqrt_norm_square (infinityBase t)
  have hr := lowerSqrt_re_nonneg (infinityBase t)
  rw [infinityBase_re] at ha
  have hh := infinityBase_norm_bounds ht
  constructor <;> nlinarith

lemma infinityBase_sqrt_norm_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖sqrt (infinityBase t)‖ ≤ (21 / 20) * (sqrt (infinityBase t)).re := by
  have ha := sqrt_re_square (infinityBase t)
  have hb := sqrt_norm_square (infinityBase t)
  have hc := congrArg norm (lowerSqrt_square (infinityBase t))
  rw [norm_pow] at hc
  rw [infinityBase_re] at ha
  have hr := lowerSqrt_re_nonneg (infinityBase t)
  have hn := norm_nonneg (sqrt (infinityBase t))
  have hh := infinityBase_norm_bounds ht
  nlinarith

lemma semicircleWeight_integrable : IntervalIntegrable segmentWeight volume (0 : ℝ) 1 :=
  segmentWeight_continuous.intervalIntegrable _ _

lemma semicircleWeight_le_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : segmentWeight t ≤ 1 / 2 := by
  have hh := segmentWeight_square ht
  have hn := segmentWeight_nonneg t
  nlinarith [sq_nonneg (t - 1 / 2)]

theorem semicircleWeight_mass_lower : (1 / 3 : ℝ) ≤ ∫ t : ℝ in (0 : ℝ)..1, segmentWeight t := by
  have hi : IntervalIntegrable (fun t : ℝ => 2 * t * (1 - t)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 - (2 / 3) * x ^ 3)
      (2 * t * (1 - t)) t := by
    convert ((hasDerivAt_id t).pow 2).sub (((hasDerivAt_id t).pow 3).const_mul (2 / 3)) using 1
    · ext x
      dsimp
    · norm_num
      ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  norm_num at he
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hi semicircleWeight_integrable (fun t ht => by
      have h0 := segmentWeight_nonneg t
      have hh := segmentWeight_square ht
      have hb := semicircleWeight_le_half ht
      nlinarith)
  rwa [he] at hm

/-- The one nontrivial weight moment is supplied by an actual endpoint FTC. -/
theorem semicircleWeight_second_moment :
    (∫ t : ℝ in (0 : ℝ)..1, (2 * t - 1) ^ 2 * segmentWeight t) =
      (∫ t : ℝ in (0 : ℝ)..1, segmentWeight t) / 4 := by
  let F : ℝ → ℝ := fun t => (2 * t - 1) * (t * (1 - t)) ^ (3 / 2 : ℝ)
  have hc : Continuous F := by
    have hp : (0 : ℝ) ≤ 3 / 2 := by norm_num
    unfold F
    fun_prop
  have hpoly : Continuous (fun t : ℝ => (2 * t - 1) ^ 2 * segmentWeight t) := by
    exact (by fun_prop : Continuous (fun t : ℝ => (2 * t - 1) ^ 2)).mul
      segmentWeight_continuous
  have hprime : IntervalIntegrable (fun t : ℝ => segmentWeight t / 2 -
      2 * ((2 * t - 1) ^ 2 * segmentWeight t)) volume 0 1 :=
    (semicircleWeight_integrable.div_const _).sub ((hpoly.intervalIntegrable _ _).const_mul _)
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (segmentWeight t / 2 - 2 * ((2 * t - 1) ^ 2 * segmentWeight t)) t := by
    have ht0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
    have hp : (t * (1 - t)) ^ (3 / 2 : ℝ) = t * (1 - t) * segmentWeight t := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg ht0 (by norm_num) (by norm_num), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      rfl
    have hroot := ((hasDerivAt_id t).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).rpow_const
        (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
    convert (((hasDerivAt_id t).const_mul 2).sub_const 1).mul hroot using 1
    · rfl
    · dsimp
      rw [hp]
      norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      rw [← Real.sqrt_eq_rpow]
      dsimp [segmentWeight]
      ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn hd hprime
  norm_num [F] at he
  rw [intervalIntegral.integral_sub (semicircleWeight_integrable.div_const _)
      ((hpoly.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at he
  linarith

def infinityMomentKernel (n : ℕ) (t : ℝ) : ℂ :=
  (segmentWeight t : ℂ) * sqrt (infinityBase t) *
    (star (infinityBase t) / infinityBase t) ^ n

def infinityMoment (n : ℕ) : ℂ := ∫ t : ℝ in (0 : ℝ)..1, infinityMomentKernel n t

lemma infinityBase_ne_zero (t : ℝ) : infinityBase t ≠ 0 := by
  intro he
  have hh := infinityBase_re t
  rw [he, zero_re] at hh
  norm_num at hh

lemma infinityBase_continuous : Continuous infinityBase := by
  unfold infinityBase
  fun_prop

lemma infinityMomentKernel_continuous (n : ℕ) : Continuous (infinityMomentKernel n) := by
  have hs : Continuous (fun t => sqrt (infinityBase t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_sqrt (Or.inl (by rw [infinityBase_re]; norm_num))).comp
      infinityBase_continuous.continuousAt
  exact ((Complex.continuous_ofReal.comp segmentWeight_continuous).mul hs).mul
    ((infinityBase_continuous.star.div infinityBase_continuous infinityBase_ne_zero).pow n)

lemma infinityBase_reflect (t : ℝ) : infinityBase (1 - t) = star (infinityBase t) := by
  apply Complex.ext
  · simp [infinityBase, mul_re, mul_im]
  · simp [infinityBase, mul_re, mul_im]
    ring

lemma infinityWeight_reflect (t : ℝ) : segmentWeight (1 - t) = segmentWeight t := by
  unfold segmentWeight
  congr 1
  ring

lemma infinityMomentKernel_reflect (n : ℕ) (t : ℝ) :
    infinityMomentKernel n (1 - t) = star (infinityMomentKernel n t) := by
  rw [infinityMomentKernel, infinityWeight_reflect, infinityBase_reflect,
    sqrt_star_of_re_pos (by rw [infinityBase_re]; norm_num)]
  simp only [infinityMomentKernel, star_mul, star_div₀, star_pow,
    Complex.star_def, conj_ofReal]
  ring

theorem infinityMoment_im_zero (n : ℕ) : (infinityMoment n).im = 0 := by
  have hstar : star (infinityMoment n) = infinityMoment n := by
    unfold infinityMoment
    simp only [Complex.star_def]
    rw [← intervalIntegral.intervalIntegral_conj]
    have he := intervalIntegral.integral_comp_sub_left (infinityMomentKernel n)
      (a := (0 : ℝ)) (b := 1) 1
    calc
      _ = ∫ t : ℝ in (0 : ℝ)..1, infinityMomentKernel n (1 - t) :=
        intervalIntegral.integral_congr (fun t _ => (infinityMomentKernel_reflect n t).symm)
      _ = _ := by simpa only [sub_self, sub_zero] using he
  have hh := congrArg Complex.im hstar
  simp only [Complex.star_def, conj_im] at hh
  linarith

lemma infinityMoment_zero_re :
    (infinityMoment 0).re = ∫ t : ℝ in (0 : ℝ)..1,
      segmentWeight t * (sqrt (infinityBase t)).re := by
  have hi := (infinityMomentKernel_continuous 0).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hh : (∫ t : ℝ in (0 : ℝ)..1, infinityMomentKernel 0 t).re =
      ∫ t : ℝ in (0 : ℝ)..1, (infinityMomentKernel 0 t).re :=
    (intervalIntegral.intervalIntegral_re hi).symm
  simpa only [infinityMoment, infinityMomentKernel, pow_zero, mul_one,
    Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using hh

theorem infinityMoment_zero_re_lower : (2 / 5 : ℝ) ≤ (infinityMoment 0).re := by
  have hg : Continuous (fun t : ℝ => (sqrt (infinityBase t)).re) := by
    have hh := infinityMomentKernel_continuous 0
    apply continuous_iff_continuousAt.mpr
    intro t
    exact Complex.continuous_re.continuousAt.comp
      ((Complex.continuousAt_sqrt (Or.inl (by rw [infinityBase_re]; norm_num))).comp
        infinityBase_continuous.continuousAt)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (semicircleWeight_integrable.const_mul (6 / 5))
    ((segmentWeight_continuous.mul hg).intervalIntegrable _ _)
    (fun t ht => by
      simpa only [Pi.mul_apply, mul_comm] using
        mul_le_mul_of_nonneg_left (infinityBase_sqrt_re_bounds ht).1
          (segmentWeight_nonneg t))
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [infinityMoment_zero_re]
  change (6 / 5) * (∫ t : ℝ in (0 : ℝ)..1, segmentWeight t) ≤
    ∫ t : ℝ in (0 : ℝ)..1, segmentWeight t * (sqrt (infinityBase t)).re at hmono
  nlinarith [semicircleWeight_mass_lower]

lemma infinityBase_phase_norm (t : ℝ) : ‖star (infinityBase t) / infinityBase t‖ = 1 := by
  rw [norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (infinityBase_ne_zero t))

theorem infinityMoment_norm_bound (n : ℕ) :
    ‖infinityMoment n‖ ≤ (21 / 20) * (infinityMoment 0).re := by
  have hn : Continuous (fun t : ℝ => (sqrt (infinityBase t)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact Complex.continuous_re.continuousAt.comp
      ((Complex.continuousAt_sqrt (Or.inl (by rw [infinityBase_re]; norm_num))).comp
        infinityBase_continuous.continuousAt)
  have hi := ((segmentWeight_continuous.mul hn).const_mul (21 / 20)).intervalIntegrable
    (μ := volume) (0 : ℝ) 1
  have hh := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (f := infinityMomentKernel n) (g := fun t : ℝ =>
      (21 / 20) * (segmentWeight t * (sqrt (infinityBase t)).re)) (by
      apply Filter.Eventually.of_forall
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      rw [infinityMomentKernel, norm_mul, norm_mul, norm_pow, infinityBase_phase_norm,
        one_pow, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (segmentWeight_nonneg t)]
      have hp := infinityBase_sqrt_norm_bound ht'
      nlinarith [segmentWeight_nonneg t]) hi
  rw [intervalIntegral.integral_const_mul, ← infinityMoment_zero_re] at hh
  exact hh

lemma infinityFirstMoment_re_point (t : ℝ) :
    (sqrt (infinityBase t) * (star (infinityBase t) / infinityBase t)).re =
      (sqrt (infinityBase t)).re * (3 / ‖infinityBase t‖ - 1) := by
  let v := sqrt (infinityBase t)
  have hv : v ≠ 0 := complex_sqrt_ne_zero (infinityBase_ne_zero t)
  have he : v * (star (infinityBase t) / infinityBase t) = star v ^ 2 / v := by
    calc
      _ = v * (star (v ^ 2) / v ^ 2) := by rw [show v ^ 2 = infinityBase t from lowerSqrt_square _]
      _ = _ := by rw [star_pow]; field_simp [hv]
  change (v * (star (infinityBase t) / infinityBase t)).re = _
  rw [he]
  have hn : 0 < ‖infinityBase t‖ := norm_pos_iff.mpr (infinityBase_ne_zero t)
  have ha := sqrt_re_square (infinityBase t)
  rw [infinityBase_re] at ha
  have hb := sqrt_norm_square (infinityBase t)
  have hnorm : v.re * v.re + v.im * v.im = ‖infinityBase t‖ := by
    simpa only [pow_two] using hb
  simp only [Complex.div_re, Complex.normSq_apply, pow_two, Complex.star_def,
    mul_re, mul_im, conj_re, conj_im]
  rw [hnorm]
  change _ = v.re * (3 / ‖infinityBase t‖ - 1)
  field_simp
  linear_combination 2 * v.re * ha - v.re * hb

lemma infinityFirstFactor_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    3 / ‖infinityBase t‖ - 1 ≤ 1 := by
  have hn : 0 < ‖infinityBase t‖ := norm_pos_iff.mpr (infinityBase_ne_zero t)
  have hh := infinityBase_norm_bounds ht
  have hd : 3 / ‖infinityBase t‖ ≤ 2 := (div_le_iff₀ hn).mpr (by linarith)
  linarith

lemma infinityFirstFactor_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - (2 * t - 1) ^ 2 / 3 ≤ 3 / ‖infinityBase t‖ - 1 := by
  let U := (2 * t - 1) ^ 2
  have hU0 : 0 ≤ U := sq_nonneg _
  have hU1 : U ≤ 1 := by dsimp [U]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hn : 0 < ‖infinityBase t‖ := norm_pos_iff.mpr (infinityBase_ne_zero t)
  have he : ‖infinityBase t‖ ^ 2 = (9 + 3 * U) / 4 := by
    rw [infinityBase_norm_sq]
    dsimp [U]
    ring
  have hpos : 0 ≤ 2 - U / 3 := by linarith
  have hp : (‖infinityBase t‖ * (2 - U / 3)) ^ 2 ≤ 9 := by
    calc
      _ = 9 - 3 / 4 * U ^ 2 + 1 / 12 * U ^ 3 := by rw [mul_pow, he]; ring
      _ ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hU1) (sq_nonneg U)]
  have hm : ‖infinityBase t‖ * (2 - U / 3) ≤ 3 := by
    nlinarith [mul_nonneg hn.le hpos]
  have hd : 2 - U / 3 ≤ 3 / ‖infinityBase t‖ := (le_div_iff₀ hn).mpr (by nlinarith)
  change 1 - U / 3 ≤ _
  linarith

lemma infinitySqrtRe_continuous : Continuous (fun t : ℝ => (sqrt (infinityBase t)).re) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact Complex.continuous_re.continuousAt.comp
    ((Complex.continuousAt_sqrt (Or.inl (by rw [infinityBase_re]; norm_num))).comp
      infinityBase_continuous.continuousAt)

lemma infinityMoment_re (n : ℕ) : (infinityMoment n).re =
    ∫ t : ℝ in (0 : ℝ)..1, (infinityMomentKernel n t).re := by
  exact (intervalIntegral.intervalIntegral_re
    ((infinityMomentKernel_continuous n).intervalIntegrable (μ := volume) 0 1)).symm

lemma infinityMomentKernel_one_re (t : ℝ) :
    (infinityMomentKernel 1 t).re = segmentWeight t * (sqrt (infinityBase t)).re *
      (3 / ‖infinityBase t‖ - 1) := by
  simp only [infinityMomentKernel, pow_one, mul_assoc]
  rw [Complex.mul_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [infinityFirstMoment_re_point]

theorem infinityMoment_one_upper : (infinityMoment 1).re ≤ (infinityMoment 0).re := by
  rw [infinityMoment_re 1, infinityMoment_zero_re]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((Complex.continuous_re.comp (infinityMomentKernel_continuous 1)).intervalIntegrable _ _)
    ((segmentWeight_continuous.mul infinitySqrtRe_continuous).intervalIntegrable _ _)
  intro t ht
  change (infinityMomentKernel 1 t).re ≤ segmentWeight t * (sqrt (infinityBase t)).re
  rw [infinityMomentKernel_one_re]
  have hh := infinityFirstFactor_upper ht
  have hp := mul_nonneg (segmentWeight_nonneg t) (lowerSqrt_re_nonneg (infinityBase t))
  nlinarith

theorem infinityMoment_one_lower : (9 / 10) * (infinityMoment 0).re ≤ (infinityMoment 1).re := by
  let W : ℝ := ∫ t : ℝ in (0 : ℝ)..1, segmentWeight t
  let U : ℝ → ℝ := fun t => (2 * t - 1) ^ 2
  let G : ℝ → ℝ := fun t => segmentWeight t * (sqrt (infinityBase t)).re
  have hg : Continuous G := segmentWeight_continuous.mul infinitySqrtRe_continuous
  have hu : Continuous U := by unfold U; fun_prop
  have hGU : IntervalIntegrable (fun t => G t * U t) volume (0 : ℝ) 1 :=
    (hg.mul hu).intervalIntegrable _ _
  have hWU : IntervalIntegrable (fun t => segmentWeight t * U t) volume (0 : ℝ) 1 :=
    (segmentWeight_continuous.mul hu).intervalIntegrable _ _
  have hm0 : (6 / 5) * W ≤ (infinityMoment 0).re := by
    rw [infinityMoment_zero_re]
    have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (semicircleWeight_integrable.const_mul (6 / 5)) (hg.intervalIntegrable _ _)
      (fun t ht => by
        dsimp [G]
        have hr := (infinityBase_sqrt_re_bounds ht).1
        nlinarith [segmentWeight_nonneg t])
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh
  have hGUbound : (∫ t : ℝ in (0 : ℝ)..1, G t * U t) ≤ (13 / 40) * W := by
    have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hGU (hWU.const_mul (13 / 10)) (fun t ht => by
        dsimp [G, U]
        have hr := (infinityBase_sqrt_re_bounds ht).2
        have hw := mul_nonneg (segmentWeight_nonneg t) (sq_nonneg (2 * t - 1))
        nlinarith)
    rw [intervalIntegral.integral_const_mul] at hh
    have he : (∫ t : ℝ in (0 : ℝ)..1, segmentWeight t * U t) = W / 4 := by
      simpa only [U, mul_comm] using semicircleWeight_second_moment
    rw [he] at hh
    nlinarith
  have hm1 : (infinityMoment 0).re - (∫ t : ℝ in (0 : ℝ)..1, G t * U t) / 3 ≤
      (infinityMoment 1).re := by
    rw [infinityMoment_re 1, infinityMoment_zero_re]
    have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      ((hg.intervalIntegrable _ _).sub (hGU.div_const 3))
      ((Complex.continuous_re.comp (infinityMomentKernel_continuous 1)).intervalIntegrable _ _)
        (fun t ht => by
        change G t - G t * U t / 3 ≤ (infinityMomentKernel 1 t).re
        rw [infinityMomentKernel_one_re]
        dsimp [G, U]
        have hr := infinityFirstFactor_lower ht
        have hw := mul_nonneg (segmentWeight_nonneg t) (lowerSqrt_re_nonneg (infinityBase t))
        nlinarith)
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hGU.div_const 3),
      intervalIntegral.integral_div] at hh
    exact hh
  have hW0 : 0 ≤ W := by
    apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    intro t _
    exact segmentWeight_nonneg t
  nlinarith

def infinityCommonKernel (q : ℂ) : ℂ := ∫ t : ℝ in (0 : ℝ)..1,
  (segmentWeight t : ℂ) * sqrt (infinityBase t + q * star (infinityBase t))

def infinityNormalizedKernel (q : ℂ) : ℂ :=
  infinityCommonKernel q / ((infinityMoment 0).re : ℂ)

def infinityLinearSlope : ℝ := (infinityMoment 1).re / (2 * (infinityMoment 0).re)

theorem infinityLinearSlope_bounds :
    9 / 20 ≤ infinityLinearSlope ∧ infinityLinearSlope ≤ 1 / 2 := by
  have h0 := infinityMoment_zero_re_lower
  have hp : 0 < 2 * (infinityMoment 0).re := by linarith
  rw [infinityLinearSlope]
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith [infinityMoment_one_lower]
  · apply (div_le_iff₀ hp).mpr
    linarith [infinityMoment_one_upper]

lemma infinityCommonRadicand_re_pos {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (infinityBase t + q * star (infinityBase t)).re := by
  have hr := (abs_le.mp (abs_re_le_norm (q * star (infinityBase t)))).1
  rw [norm_mul, norm_star] at hr
  have hb := infinityBase_norm_bounds ht
  rw [add_re, infinityBase_re]
  nlinarith [norm_nonneg q]

lemma infinityBase_phase_nonneg {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) (t : ℝ) :
    0 < (1 + q * (star (infinityBase t) / infinityBase t)).re := by
  have hr := (abs_le.mp (abs_re_le_norm
    (q * (star (infinityBase t) / infinityBase t)))).1
  rw [norm_mul, infinityBase_phase_norm, mul_one] at hr
  simp only [add_re, one_re]
  linarith

lemma infinityCommonRoot_factor {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) (t : ℝ) :
    sqrt (infinityBase t + q * star (infinityBase t)) =
      sqrt (infinityBase t) * sqrt (1 + q * (star (infinityBase t) / infinityBase t)) := by
  have he : infinityBase t + q * star (infinityBase t) =
      infinityBase t * (1 + q * (star (infinityBase t) / infinityBase t)) := by
    field_simp [infinityBase_ne_zero t]
  rw [he]
  exact sqrt_mul_of_re_pos (by rw [infinityBase_re]; norm_num)
    (infinityBase_phase_nonneg hq t)

lemma infinityKernelTaylor_integrand (q : ℂ) (t : ℝ) :
    (segmentWeight t : ℂ) * sqrt (infinityBase t) *
      rootTaylor3 (q * (star (infinityBase t) / infinityBase t)) =
      infinityMomentKernel 0 t + (q / 2) * infinityMomentKernel 1 t -
        (q ^ 2 / 8) * infinityMomentKernel 2 t + (q ^ 3 / 16) * infinityMomentKernel 3 t := by
  simp only [rootTaylor3, infinityMomentKernel, pow_zero, pow_one]
  ring

theorem infinityCommonKernel_taylor_error {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) :
    ‖infinityCommonKernel q - (infinityMoment 0 + (q / 2) * infinityMoment 1 -
      (q ^ 2 / 8) * infinityMoment 2 + (q ^ 3 / 16) * infinityMoment 3)‖ ≤ 1 / 5000 := by
  let f : ℝ → ℂ := fun t => (segmentWeight t : ℂ) *
    sqrt (infinityBase t + q * star (infinityBase t))
  let g : ℝ → ℂ := fun t => infinityMomentKernel 0 t + (q / 2) * infinityMomentKernel 1 t -
    (q ^ 2 / 8) * infinityMomentKernel 2 t + (q ^ 3 / 16) * infinityMomentKernel 3 t
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := by
    apply (Complex.continuous_ofReal.comp segmentWeight_continuous).continuousOn.mul
    intro t ht
    have hs : ContinuousAt sqrt (infinityBase t + q * star (infinityBase t)) :=
      Complex.continuousAt_sqrt (Or.inl (infinityCommonRadicand_re_pos hq ht).le)
    exact hs.comp_continuousWithinAt
      (f := fun t : ℝ => infinityBase t + q * star (infinityBase t))
      (infinityBase_continuous.add (infinityBase_continuous.star.const_mul q)).continuousWithinAt
  have hg : Continuous g := by
    exact (((infinityMomentKernel_continuous 0).add
      ((infinityMomentKernel_continuous 1).const_mul (q / 2))).sub
      ((infinityMomentKernel_continuous 2).const_mul (q ^ 2 / 8))).add
      ((infinityMomentKernel_continuous 3).const_mul (q ^ 3 / 16))
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - g t‖ ≤ 1 / 5000 := by
    intro t ht
    have hphase : ‖q * (star (infinityBase t) / infinityBase t)‖ ≤ 1 / 5 := by
      rwa [norm_mul, infinityBase_phase_norm, mul_one]
    have he := rootTaylor3_error hphase
    have hsqrt : ‖sqrt (infinityBase t)‖ ≤ 3 / 2 := by
      have hh := congrArg norm (lowerSqrt_square (infinityBase t))
      rw [norm_pow] at hh
      have hb := infinityBase_norm_bounds ht
      nlinarith [norm_nonneg (sqrt (infinityBase t))]
    have hw := semicircleWeight_le_half ht
    have hn := segmentWeight_nonneg t
    have hid : f t - g t = (segmentWeight t : ℂ) * sqrt (infinityBase t) *
        (sqrt (1 + q * (star (infinityBase t) / infinityBase t)) -
          rootTaylor3 (q * (star (infinityBase t) / infinityBase t))) := by
      dsimp [f, g]
      rw [← infinityKernelTaylor_integrand]
      have hp := infinityCommonRoot_factor hq t
      simp only [Complex.star_def] at hp ⊢
      rw [hp]
      ring
    rw [hid, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    have hp : segmentWeight t * ‖sqrt (infinityBase t)‖ ≤ 3 / 4 := by
      nlinarith [mul_le_mul hw hsqrt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hh := mul_le_mul hp he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    norm_num at hh
    simp only [Complex.star_def] at hh ⊢
    linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => f t - g t) (C := (1 / 5000 : ℝ)) (fun t ht => hbound t
      (Ioc_subset_Icc_self (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc (by norm_num))
    (hg.intervalIntegrable _ _)] at hh
  have hi (n : ℕ) := (infinityMomentKernel_continuous n).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have he : (∫ t : ℝ in (0 : ℝ)..1, g t) = infinityMoment 0 + (q / 2) * infinityMoment 1 -
      (q ^ 2 / 8) * infinityMoment 2 + (q ^ 3 / 16) * infinityMoment 3 := by
    dsimp [g]
    rw [intervalIntegral.integral_add ((hi 0).add ((hi 1).const_mul _)
      |>.sub ((hi 2).const_mul _)) ((hi 3).const_mul _),
      intervalIntegral.integral_sub ((hi 0).add ((hi 1).const_mul _)) ((hi 2).const_mul _),
      intervalIntegral.integral_add (hi 0) ((hi 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  rw [he] at hh
  simpa only [f, infinityCommonKernel, sub_zero, abs_one, mul_one] using hh

lemma infinityMoment_eq_real (n : ℕ) : infinityMoment n = ((infinityMoment n).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [ofReal_im]
    exact infinityMoment_im_zero n

/-- The actual kernel supplies the coefficient and the full quantitative error. -/
theorem infinityNormalizedKernel_error {q : ℂ} (hq : ‖q‖ ≤ 1 / 5) :
    ‖infinityNormalizedKernel q - 1 - (infinityLinearSlope : ℂ) * q‖ ≤ 251 / 40000 := by
  let T : ℂ := infinityMoment 0 + (q / 2) * infinityMoment 1 -
    (q ^ 2 / 8) * infinityMoment 2 + (q ^ 3 / 16) * infinityMoment 3
  have hm := infinityMoment_zero_re_lower
  have hp : 0 < (infinityMoment 0).re := by linarith
  have hn : ((infinityMoment 0).re : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have he : infinityNormalizedKernel q - 1 - (infinityLinearSlope : ℂ) * q =
      ((infinityCommonKernel q - T) + (-(q ^ 2 / 8) * infinityMoment 2 +
        (q ^ 3 / 16) * infinityMoment 3)) / ((infinityMoment 0).re : ℂ) := by
    unfold infinityNormalizedKernel infinityLinearSlope
    dsimp [T]
    rw [infinityMoment_eq_real 0, infinityMoment_eq_real 1]
    push_cast
    simp only [ofReal_re]
    field_simp [hn]
    ring
  have h2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
  have h3 := pow_le_pow_left₀ (norm_nonneg q) hq 3
  have h2b : ‖-(q ^ 2 / 8) * infinityMoment 2‖ ≤ (21 / 4000) * (infinityMoment 0).re := by
    rw [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ ((1 / 5 : ℝ) ^ 2 / 8) * ((21 / 20) * (infinityMoment 0).re) :=
        mul_le_mul (div_le_div_of_nonneg_right h2 (by norm_num))
          (infinityMoment_norm_bound 2) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have h3b : ‖(q ^ 3 / 16) * infinityMoment 3‖ ≤ (21 / 40000) * (infinityMoment 0).re := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_ofNat]
    calc
      _ ≤ ((1 / 5 : ℝ) ^ 3 / 16) * ((21 / 20) * (infinityMoment 0).re) :=
        mul_le_mul (div_le_div_of_nonneg_right h3 (by norm_num))
          (infinityMoment_norm_bound 3) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [he, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hh := norm_add_le (infinityCommonKernel q - T)
    (-(q ^ 2 / 8) * infinityMoment 2 + (q ^ 3 / 16) * infinityMoment 3)
  have hh' := norm_add_le (-(q ^ 2 / 8) * infinityMoment 2) ((q ^ 3 / 16) * infinityMoment 3)
  have ht := infinityCommonKernel_taylor_error hq
  change ‖infinityCommonKernel q - T‖ ≤ _ at ht
  linarith

end WP.Analysis.PainleveRadiusFive
