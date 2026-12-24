import Papers.WP.Proof.Analysis.Painleve.CCH.ReciprocalCubicCorrection
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Actual zero-energy reciprocal correction and its checked logarithmic primitive. -/
noncomputable section
namespace WP.Analysis.PainleveReciprocalRenormalization
open Complex ComplexOrder Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open scoped Topology

def reciprocalScale : ℂ := (Real.sqrt 3 : ℂ)
def regularCorrectionDensity (u : ℝ) : ℂ :=
  1 / (lowerRealAuxRoot u * (reciprocalScale + lowerRealAuxRoot u))
def centralLogPrimitive (u : ℝ) : ℂ := 2 * log (reciprocalScale + lowerRealAuxRoot u)

lemma reciprocalScale_square : reciprocalScale ^ 2 = 3 := native_vertical_scale_sq
lemma reciprocalScale_ne_zero : reciprocalScale ≠ 0 := native_vertical_scale_ne_zero
lemma reciprocalScale_re_pos : 0 < reciprocalScale.re := Real.sqrt_pos.mpr (by norm_num)

lemma scale_add_aux_re_pos (u : ℝ) : 0 < (reciprocalScale + lowerRealAuxRoot u).re := by
  simp only [Complex.add_re]
  linarith [reciprocalScale_re_pos, (lowerRealAuxRoot_nonneg u).1]

lemma scale_add_aux_ne_zero (u : ℝ) : reciprocalScale + lowerRealAuxRoot u ≠ 0 := by
  intro he
  have hh := scale_add_aux_re_pos u
  rw [he, zero_re] at hh
  linarith

lemma quadraticRoot_zero_abs (u : ℝ) : quadraticRoot 0 u = ((|u| : ℝ) : ℂ) := by
  have hh := lowerSqrt_square_upper_quadrant (z := ((|u| : ℝ) : ℂ))
    (by simp) (by simp)
  have he : ((|u| : ℝ) : ℂ) ^ 2 = (u : ℂ) ^ 2 := by exact_mod_cast sq_abs u
  rw [he] at hh
  simpa [quadraticRoot, quadraticEnergy] using hh

lemma correction_density_algebra {u v a : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hplus : a + v ≠ 0)
    (ha : a ^ 2 = 3) (hs : v ^ 2 = u + 3) :
    a / (u * v) - 1 / u = -1 / (v * (a + v)) := by
  field_simp [hu, hv, hplus]
  linear_combination ha - hs

lemma cubicCorrection_zero_negative {u : ℝ} (hu : -1 ≤ u) (hn : u < 0) :
    cubicCorrection 0 u = -regularCorrectionDensity u := by
  have hU : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hn)
  have hv := lowerRealAuxRoot_ne_zero (show u ≠ -3 by linarith)
  have hR : scalarReciprocal 0 u = reciprocalScale / ((u : ℂ) * lowerRealAuxRoot u) := by
    change 1 / lowerZeroScalarRoot u = _
    rw [lowerZeroScalarRoot_of_nonpos hn.le]
    unfold lowerRealRootCandidate reciprocalScale
    field_simp [hU, hv, native_vertical_scale_ne_zero]
  have hQ : quadraticReciprocal 0 u = 1 / (u : ℂ) := by
    rw [quadraticReciprocal, quadraticRoot_zero_abs, abs_of_neg hn]
    simp
  simp only [cubicCorrection, Complex.ofReal_zero, zero_mul, hR, hQ]
  simpa only [regularCorrectionDensity, neg_div] using
    correction_density_algebra hU hv (scale_add_aux_ne_zero u)
      reciprocalScale_square (lowerRealAuxRoot_square u)

lemma cubicCorrection_zero_positive {u : ℝ} (hp : 0 < u) :
    cubicCorrection 0 u = regularCorrectionDensity u := by
  have hU : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have hv := lowerRealAuxRoot_ne_zero (show u ≠ -3 by linarith)
  have hR : scalarReciprocal 0 u = -reciprocalScale / ((u : ℂ) * lowerRealAuxRoot u) := by
    change 1 / lowerZeroScalarRoot u = _
    rw [lowerZeroScalarRoot_of_nonneg hp.le]
    unfold lowerRealRootCandidate reciprocalScale
    field_simp [hU, hv, native_vertical_scale_ne_zero]
  have hQ : quadraticReciprocal 0 u = -1 / (u : ℂ) := by
    rw [quadraticReciprocal, quadraticRoot_zero_abs, abs_of_pos hp]
    ring
  have hh := correction_density_algebra hU hv (scale_add_aux_ne_zero u)
    reciprocalScale_square (lowerRealAuxRoot_square u)
  simp only [cubicCorrection, Complex.ofReal_zero, zero_mul, hR, hQ]
  change -reciprocalScale / ((u : ℂ) * lowerRealAuxRoot u) - -1 / (u : ℂ) = _
  unfold regularCorrectionDensity
  linear_combination -hh

lemma centralLogPrimitive_hasDerivAt {u : ℝ} (hu : u ≠ -3) :
    HasDerivAt centralLogPrimitive (regularCorrectionDensity u) u := by
  have hv := lowerRealAuxRoot_hasDerivAt hu
  have hh := ((hv.const_add reciprocalScale).clog_real
    (Or.inl (scale_add_aux_re_pos u))).const_mul 2
  convert hh using 1
  · rfl
  · dsimp [regularCorrectionDensity]
    field_simp [lowerRealAuxRoot_ne_zero hu, scale_add_aux_ne_zero u]

lemma centralLogPrimitive_continuous : Continuous centralLogPrimitive := by
  unfold centralLogPrimitive
  apply Continuous.const_mul
  exact continuous_iff_continuousAt.mpr fun u =>
    (continuousAt_clog (Or.inl (scale_add_aux_re_pos u))).comp
      (f := fun u => reciprocalScale + lowerRealAuxRoot u)
      (continuous_const.add lowerRealAuxRoot_continuous).continuousAt

lemma regularCorrectionDensity_continuousOn :
    ContinuousOn regularCorrectionDensity (Icc (-1 : ℝ) 1) :=
  continuousOn_const.div
    (lowerRealAuxRoot_continuous.mul
      (continuous_const.add lowerRealAuxRoot_continuous)).continuousOn
      (fun u hu => mul_ne_zero (lowerRealAuxRoot_ne_zero (by linarith [hu.1]))
        (scale_add_aux_ne_zero u))

/-- The true bounded correction integral is computed by two nonsingular primitives. -/
theorem cubicCorrection_zero_integral_primitive :
    (∫ u : ℝ in (-1 : ℝ)..1, cubicCorrection 0 u) =
      centralLogPrimitive 1 + centralLogPrimitive (-1) - 2 * centralLogPrimitive 0 := by
  have hDn : IntervalIntegrable regularCorrectionDensity volume (-1) 0 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (regularCorrectionDensity_continuousOn.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have hDp : IntervalIntegrable regularCorrectionDensity volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (regularCorrectionDensity_continuousOn.mono (Icc_subset_Icc (by norm_num) le_rfl))
  have hCn : IntervalIntegrable (cubicCorrection 0) volume (-1) 0 :=
    hDn.neg.congr_uIoo (fun u hu => by
      have he : u ∈ Ioo (-1 : ℝ) 0 := by
        simpa only [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hu
      exact (cubicCorrection_zero_negative he.1.le he.2).symm)
  have hCp : IntervalIntegrable (cubicCorrection 0) volume 0 1 :=
    hDp.congr_uIoo (fun u hu => by
      have he : u ∈ Ioo (0 : ℝ) 1 := by
        simpa only [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
      exact (cubicCorrection_zero_positive he.1).symm)
  have hFn : (∫ u : ℝ in (-1 : ℝ)..0, cubicCorrection 0 u) =
      -centralLogPrimitive 0 - -centralLogPrimitive (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      centralLogPrimitive_continuous.neg.continuousOn (fun u hu => by
        rw [cubicCorrection_zero_negative hu.1.le hu.2]
        exact (centralLogPrimitive_hasDerivAt (by linarith [hu.1] : u ≠ -3)).neg) hCn
  have hFp : (∫ u : ℝ in (0 : ℝ)..1, cubicCorrection 0 u) =
      centralLogPrimitive 1 - centralLogPrimitive 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      centralLogPrimitive_continuous.continuousOn (fun u hu => by
        rw [cubicCorrection_zero_positive hu.1]
        exact centralLogPrimitive_hasDerivAt (by linarith [hu.1])) hCp
  rw [← intervalIntegral.integral_add_adjacent_intervals hCn hCp, hFn, hFp]
  ring

def farDominant (u : ℝ) : ℝ := Real.sqrt 3 / Real.sqrt |u + 3|

def farLogPrimitive (u : ℝ) : ℂ :=
  log (reciprocalScale - lowerRealAuxRoot u) - log (reciprocalScale + lowerRealAuxRoot u)

lemma scalarRoot_zero_continuous : Continuous (scalarRoot 0) := by
  have he : scalarRoot 0 = fun u : ℝ => lowerLineRoot 0 (((u + 4) / 5 : ℝ) : ℂ) := by
    funext u
    exact scalarRoot_eq_lineRoot 0 u
  rw [he]
  exact lowerLineRoot_zero_real_continuous.comp (by fun_prop)

lemma scalarReciprocal_zero_measurable : Measurable (scalarReciprocal 0) :=
  measurable_const.div scalarRoot_zero_continuous.measurable

lemma scalarReciprocal_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (scalarReciprocal ((t : ℂ) * I)) := by
  have he : scalarReciprocal ((t : ℂ) * I) =
      fun u => cubicCorrection t u + quadraticReciprocal t u := by
    funext u
    simp [cubicCorrection]
  rw [he]
  exact (cubicCorrection_continuous ht).add (quadraticReciprocal_continuous ht)

lemma farDominant_integrable : IntervalIntegrable farDominant volume (-4) (-1) := by
  have hb (b : ℝ) (hb : 0 ≤ b) :
      IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt x) volume 0 b := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := b)
      (show -1 < -(1 / 2 : ℝ) by norm_num)).congr_uIoo
    intro x hx
    have hx' : 0 < x := by
      have he : x ∈ Ioo (0 : ℝ) b := by simpa only [uIoo_of_le hb] using hx
      exact he.1
    change x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x
    rw [Real.rpow_neg hx'.le, ← Real.sqrt_eq_rpow]
    simp
  have hl := (hb 1 (by norm_num)).comp_sub_left (-3)
  have hr := (hb 2 (by norm_num)).comp_add_right 3
  have hl0 : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt (-3 - u))
      volume (-4) (-3) := by convert hl.symm using 1 <;> norm_num
  have hr0 : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt (u + 3))
      volume (-3) (-1) := by convert hr using 1 <;> norm_num
  have hl' : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt |u + 3|) volume (-4) (-3) :=
    hl0.congr_uIoo (fun u hu => by
      have hu' : u ∈ Ioo (-4 : ℝ) (-3) := by
        simpa only [uIoo_of_le (by norm_num : (-4 : ℝ) ≤ -3)] using hu
      rw [abs_of_neg (by linarith [hu'.2] : u + 3 < 0)]
      simp only [neg_add_rev]
      ring_nf)
  have hr' : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt |u + 3|) volume (-3) (-1) :=
    hr0.congr_uIoo (fun u hu => by
      have hu' : u ∈ Ioo (-3 : ℝ) (-1) := by
        simpa only [uIoo_of_le (by norm_num : (-3 : ℝ) ≤ -1)] using hu
      rw [abs_of_pos (by linarith [hu'.1] : 0 < u + 3)])
  unfold farDominant
  simpa only [div_eq_mul_inv, one_mul] using (hl'.trans hr').const_mul (Real.sqrt 3)

lemma scalarReciprocal_far_bound {u : ℝ} (hu : u ∈ Icc (-4 : ℝ) (-1))
    (hz : u ≠ -3) (t : ℝ) :
    ‖scalarReciprocal ((t : ℂ) * I) u‖ ≤ farDominant u := by
  have hA : 0 < Real.sqrt |u + 3| := Real.sqrt_pos.mpr
    (abs_pos.mpr (by intro he; apply hz; linarith))
  have hS : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hP : |u + 3| / 3 ≤ ‖nativeCubic (u : ℂ) ((t : ℂ) * I)‖ := by
    have hre : (nativeCubic (u : ℂ) ((t : ℂ) * I)).re = u ^ 2 * (u + 3) / 3 := by
      simp [nativeCubic, pow_succ, Complex.mul_re, Complex.mul_im]
      ring
    have hab := Complex.abs_re_le_norm (nativeCubic (u : ℂ) ((t : ℂ) * I))
    rw [hre, abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hab
    have hu2 : 1 ≤ u ^ 2 := by nlinarith [hu.2]
    have hh : |u + 3| ≤ u ^ 2 * |u + 3| := le_mul_of_one_le_left (abs_nonneg _) hu2
    linarith
  have hs := congrArg norm (scalarRoot_square ((t : ℂ) * I) u)
  rw [norm_pow] at hs
  have hlow : Real.sqrt |u + 3| / Real.sqrt 3 ≤
      ‖scalarRoot ((t : ℂ) * I) u‖ := by
    rw [← Real.sqrt_div (abs_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hP.trans_eq hs.symm⟩
  have hRpos : 0 < ‖scalarRoot ((t : ℂ) * I) u‖ :=
    lt_of_lt_of_le (div_pos hA hS) hlow
  unfold scalarReciprocal farDominant
  rw [norm_div, norm_one]
  apply (div_le_iff₀ hRpos).mpr
  have hh := (div_le_iff₀ hS).mp hlow
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hA).mpr (by simpa [mul_comm] using hh)

lemma scalarRoot_zero_far_ne {u : ℝ} (hu : u ≤ -1) (hz : u ≠ -3) :
    scalarRoot 0 u ≠ 0 := by
  have hU : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  change lowerZeroScalarRoot u ≠ 0
  rw [lowerZeroScalarRoot_of_nonpos (by linarith)]
  exact div_ne_zero (mul_ne_zero hU (lowerRealAuxRoot_ne_zero hz))
    native_vertical_scale_ne_zero

lemma scalarReciprocal_far_zero_integrable :
    IntervalIntegrable (scalarReciprocal 0) volume (-4) (-1) := by
  apply farDominant_integrable.mono_fun'
    scalarReciprocal_zero_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne volume (-3 : ℝ))] with u hu hz
  have hu' : u ∈ Ioc (-4 : ℝ) (-1) := by
    simpa only [uIoc_of_le (by norm_num : (-4 : ℝ) ≤ -1)] using hu
  simpa using scalarReciprocal_far_bound ⟨hu'.1.le, hu'.2⟩ hz 0

lemma scale_sub_aux_re_pos {u : ℝ} (hu : u ≤ -1) :
    0 < (reciprocalScale - lowerRealAuxRoot u).re := by
  have hre : (lowerRealAuxRoot u).re = Real.sqrt (u + 3) := by
    change (sqrt ((u : ℂ) + 3)).re = _
    rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_add, Complex.re_sqrt_ofReal]
  have hh : Real.sqrt (u + 3) < Real.sqrt 3 := by
    exact (Real.sqrt_lt_sqrt_iff_of_pos (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
  simpa only [Complex.sub_re, hre, reciprocalScale, Complex.ofReal_re, sub_pos] using hh

lemma farLogPrimitive_hasDerivAt {u : ℝ} (hu : u ≤ -1) (hz : u ≠ -3) :
    HasDerivAt farLogPrimitive (scalarReciprocal 0 u) u := by
  have hv := lowerRealAuxRoot_hasDerivAt hz
  have hminus : reciprocalScale - lowerRealAuxRoot u ≠ 0 :=
    ne_zero_of_re_pos (scale_sub_aux_re_pos hu)
  have hplus := scale_add_aux_ne_zero u
  have hh := ((hv.const_sub reciprocalScale).clog_real
    (Or.inl (scale_sub_aux_re_pos hu))).sub
      ((hv.const_add reciprocalScale).clog_real (Or.inl (scale_add_aux_re_pos u)))
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have he : scalarReciprocal 0 u = reciprocalScale / ((u : ℂ) * lowerRealAuxRoot u) := by
    change 1 / lowerZeroScalarRoot u = _
    rw [lowerZeroScalarRoot_of_nonpos (by linarith)]
    unfold lowerRealRootCandidate reciprocalScale
    field_simp [hu0, lowerRealAuxRoot_ne_zero hz, native_vertical_scale_ne_zero]
  convert hh using 1
  · rfl
  · rw [he]
    field_simp [hu0, lowerRealAuxRoot_ne_zero hz, hminus, hplus]
    linear_combination (2 * reciprocalScale) * reciprocalScale_square -
      (2 * reciprocalScale) * lowerRealAuxRoot_square u

lemma farLogPrimitive_continuousOn : ContinuousOn farLogPrimitive (Icc (-4 : ℝ) (-1)) := by
  unfold farLogPrimitive
  exact ((continuousOn_const.sub lowerRealAuxRoot_continuous.continuousOn).clog
    (fun u hu => Or.inl (scale_sub_aux_re_pos hu.2))).sub
    ((continuousOn_const.add lowerRealAuxRoot_continuous.continuousOn).clog
      (fun u _ => Or.inl (scale_add_aux_re_pos u)))

lemma far_zero_integral_primitive :
    (∫ u : ℝ in (-4 : ℝ)..(-1), scalarReciprocal 0 u) =
      farLogPrimitive (-1) - farLogPrimitive (-4) := by
  have hl := scalarReciprocal_far_zero_integrable.mono_set
    (show uIcc (-4 : ℝ) (-3) ⊆ uIcc (-4 : ℝ) (-1) by
      simp only [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ -3),
        uIcc_of_le (by norm_num : (-4 : ℝ) ≤ -1)]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have hr := scalarReciprocal_far_zero_integrable.mono_set
    (show uIcc (-3 : ℝ) (-1) ⊆ uIcc (-4 : ℝ) (-1) by
      simp only [uIcc_of_le (by norm_num : (-3 : ℝ) ≤ -1),
        uIcc_of_le (by norm_num : (-4 : ℝ) ≤ -1)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hpl := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (farLogPrimitive_continuousOn.mono (Icc_subset_Icc le_rfl (by norm_num)))
    (fun u hu => farLogPrimitive_hasDerivAt (by linarith [hu.2]) (by linarith [hu.2])) hl
  have hpr := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (farLogPrimitive_continuousOn.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (fun u hu => farLogPrimitive_hasDerivAt hu.2.le (by linarith [hu.1])) hr
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hpl, hpr]
  ring

def arcLogPrimitive (p : ℝ) : ℂ :=
  log (lowerArcAuxRoot (p : ℂ) + reciprocalScale) -
    log (lowerArcAuxRoot (p : ℂ) - reciprocalScale)

lemma lowerArc_im_neg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (lowerArcCoordinate (p : ℂ)).im < 0 := by
  have hs : 0 < Real.sin (Real.pi * p) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hp.1) (by nlinarith [Real.pi_pos, hp.2])
  norm_num [lowerArcCoordinate, lowerArcPhase, Complex.exp_im,
    Complex.mul_im, Complex.mul_re] at ⊢
  nlinarith

lemma arc_log_slit {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    lowerArcAuxRoot (p : ℂ) + reciprocalScale ∈ slitPlane ∧
      lowerArcAuxRoot (p : ℂ) - reciprocalScale ∈ slitPlane := by
  by_cases hz : p = 0
  · subst p
    simp only [Complex.ofReal_zero, lowerArcAuxRoot_zero]
    have ha : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    constructor <;> apply Or.inl <;> norm_num [reciprocalScale] <;>
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  by_cases ho : p = 1
  · subst p
    simp only [Complex.ofReal_one, lowerArcAuxRoot_one]
    constructor <;> apply Or.inr <;> norm_num [reciprocalScale]
  have hi : (lowerArcAuxRoot (p : ℂ)).im ≠ 0 := by
    intro he
    have hh := congrArg Complex.im (lowerArcAuxRoot_square p)
    simp [pow_two, Complex.mul_im, he] at hh
    linarith [lowerArc_im_neg ⟨lt_of_le_of_ne hp.1 (Ne.symm hz),
      lt_of_le_of_ne hp.2 ho⟩]
  constructor <;> apply Or.inr <;> simpa [reciprocalScale] using hi

lemma arcLogPrimitive_continuousOn : ContinuousOn arcLogPrimitive (Icc (0 : ℝ) 1) := by
  unfold arcLogPrimitive
  exact ((lowerArcAuxRoot_real_continuous.continuousOn.add continuousOn_const).clog
    (fun p hp => (arc_log_slit hp).1)).sub
      ((lowerArcAuxRoot_real_continuous.continuousOn.sub continuousOn_const).clog
        (fun p hp => (arc_log_slit hp).2))

lemma arcLogPrimitive_hasDerivAt {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt arcLogPrimitive
      (lowerArcVelocity (p : ℂ) / lowerArcRoot 0 (p : ℂ)) p := by
  have hv := lowerArcAuxRoot_real_hasDerivAt p
  have hs := arc_log_slit hp
  have hh := ((hv.add_const reciprocalScale).clog_real hs.1).sub
    ((hv.sub_const reciprocalScale).clog_real hs.2)
  have hA := mem_slitPlane_iff_arg.mp hs.1
  have hB := mem_slitPlane_iff_arg.mp hs.2
  convert hh using 1
  · rfl
  · rw [lowerArcRoot_zero_eq_reference]
    unfold lowerArcReferenceRoot
    have hu : lowerArcCoordinate (p : ℂ) ≠ 0 := by
      intro he
      have hn := lowerArc_norm_lower p
      rw [he, norm_zero] at hn
      norm_num at hn
    field_simp [lowerArcAuxRoot_ne_zero p, hA.2, hB.2, hu,
      reciprocalScale_ne_zero, native_vertical_scale_ne_zero]
    have hscale : ((Real.sqrt 3 : ℝ) : ℂ) = reciprocalScale := rfl
    rw [hscale]
    linear_combination (2 * lowerArcVelocity (p : ℂ) * reciprocalScale) *
      reciprocalScale_square -
      (2 * lowerArcVelocity (p : ℂ) * reciprocalScale) * (lowerArcAuxRoot_square p)

lemma arc_zero_integral_primitive :
    (∫ p : ℝ in (0 : ℝ)..1,
      lowerArcVelocity (p : ℂ) / lowerArcRoot 0 (p : ℂ)) =
        arcLogPrimitive 1 - arcLogPrimitive 0 := by
  have hroot (p : ℝ) : lowerArcRoot 0 (p : ℂ) ≠ 0 := by
    rw [lowerArcRoot_zero_eq_reference]
    exact lowerArcReferenceRoot_ne_zero p
  have hi : IntervalIntegrable (fun p : ℝ =>
      lowerArcVelocity (p : ℂ) / lowerArcRoot 0 (p : ℂ)) volume 0 1 :=
    (lowerArcVelocity_real_continuous.div lowerArcRoot_zero_real_continuous
      hroot).intervalIntegrable 0 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    arcLogPrimitive_continuousOn (fun p hp => arcLogPrimitive_hasDerivAt ⟨hp.1.le, hp.2.le⟩) hi

end WP.Analysis.PainleveReciprocalRenormalization


