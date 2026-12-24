import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalPeriodInfinity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual two outer upper-boundary arcs. Boundary differentiation is
obtained from finite ordinary horizontal FTC, not a boundary-regularity input. -/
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

def globalSchwarzKernel (s : ℂ) : ℂ :=
  -24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ s ^ 2)
def positiveSchwarzKernel (x : ℝ) : ℂ :=
  -24 * (Real.pi : ℂ) * I / (5 * positiveJ x ^ 2)

lemma globalSchwarzKernel_analytic {s : ℂ} (hs : 0 < s.im) :
    AnalyticAt ℂ globalSchwarzKernel s :=
  analyticAt_const.div (analyticAt_const.mul ((globalOriginalJ_analytic s hs).pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (globalOriginalJ_ne_zero hs)))
lemma positiveSchwarzKernel_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt positiveSchwarzKernel x :=
  continuousAt_const.div (continuousAt_const.mul ((positiveJ_continuousAt hx).pow 2))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (positiveJ_ne_zero hx)))
lemma positiveSchwarzKernel_upper_trace {x : ℝ} (hx : 0 < x) :
    Tendsto globalSchwarzKernel (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (positiveSchwarzKernel x)) :=
  tendsto_const_nhds.div (((positiveJ_upper_trace hx).pow 2).const_mul (5 : ℂ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (positiveJ_ne_zero hx)))

lemma globalSchwarzKernel_norm_bound {s : ℂ} (hs : 0 < s.im) :
    ‖globalSchwarzKernel s‖ ≤ 100000 * (Real.pi + 1) := by
  have hn := globalOriginalJ_norm_lower hs
  have hp : 0 < 5 * ‖globalOriginalJ s‖ ^ 2 := by positivity
  have he : ‖globalSchwarzKernel s‖ = 24 * Real.pi / (5 * ‖globalOriginalJ s‖ ^ 2) := by
    simp [globalSchwarzKernel, norm_pow, abs_of_pos Real.pi_pos]
  rw [he, div_le_iff₀ hp]
  have hl : (5 : ℝ) * (1 / 32) ^ 2 ≤ 5 * ‖globalOriginalJ s‖ ^ 2 := by
    nlinarith [norm_nonneg (globalOriginalJ s)]
  nlinarith [mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 100000 * (Real.pi + 1)), Real.pi_pos]

lemma upperHorizontal_mem (x : ℝ) {e : ℝ} (he : 0 < e) :
    0 < ((x : ℂ) + I * (e : ℂ)).im := by simpa using he
lemma upperHorizontal_hasDerivAt (x : ℝ) {e : ℝ} (he : 0 < e) :
    HasDerivAt (fun t : ℝ => globalOriginalSchwarz ((t : ℂ) + I * (e : ℂ)))
      (globalSchwarzKernel ((x : ℂ) + I * (e : ℂ))) x := by
  have hh := (globalOriginalSchwarz_hasDerivAt (upperHorizontal_mem x he)).comp
    (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (I * (e : ℂ)))
  simpa only [Function.comp_def, one_mul, mul_one, id_eq, globalSchwarzKernel] using
    hh.comp_ofReal
lemma upperHorizontal_kernel_continuous {e : ℝ} (he : 0 < e) :
    Continuous (fun x : ℝ => globalSchwarzKernel ((x : ℂ) + I * (e : ℂ))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((globalSchwarzKernel_analytic (upperHorizontal_mem x he)).continuousAt.comp
    (f := fun x : ℝ => (x : ℂ) + I * (e : ℂ)) (by fun_prop))
lemma upperHorizontal_FTC (a b : ℝ) {e : ℝ} (he : 0 < e) :
    (∫ x : ℝ in a..b, globalSchwarzKernel ((x : ℂ) + I * (e : ℂ))) =
      globalOriginalSchwarz ((b : ℂ) + I * (e : ℂ)) -
        globalOriginalSchwarz ((a : ℂ) + I * (e : ℂ)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _hx => upperHorizontal_hasDerivAt x he)
    ((upperHorizontal_kernel_continuous he).intervalIntegrable a b)

lemma positiveSchwarz_boundary_FTC_ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    positiveSchwarz b - positiveSchwarz a = ∫ x : ℝ in a..b, positiveSchwarzKernel x := by
  have hb : 0 < b := ha.trans_le hab
  have hIntegral : Tendsto
      (fun e : ℝ => ∫ x : ℝ in a..b, globalSchwarzKernel ((x : ℂ) + I * (e : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ in a..b, positiveSchwarzKernel x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => 100000 * (Real.pi + 1))
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact ((upperHorizontal_kernel_continuous he).intervalIntegrable a b).def'
        |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact Filter.Eventually.of_forall fun x _hx => globalSchwarzKernel_norm_bound
        (upperHorizontal_mem x he)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun x hx => by
        have hx' : x ∈ Ioc a b := by simpa only [uIoc_of_le hab] using hx
        exact (positiveSchwarzKernel_upper_trace (ha.trans hx'.1)).comp (middleVertical_upper x)
  have hDiff := ((positiveSchwarz_upper_trace hb).comp (middleVertical_upper b)).sub
    ((positiveSchwarz_upper_trace ha).comp (middleVertical_upper a))
  apply tendsto_nhds_unique hDiff
  apply hIntegral.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact upperHorizontal_FTC a b he

lemma positiveSchwarz_boundary_FTC {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    positiveSchwarz b - positiveSchwarz a = ∫ x : ℝ in a..b, positiveSchwarzKernel x := by
  rcases le_total a b with hab | hba
  · exact positiveSchwarz_boundary_FTC_ordered ha hab
  · have hh := positiveSchwarz_boundary_FTC_ordered hb hba
    rw [intervalIntegral.integral_symm]
    linear_combination -hh

theorem positiveSchwarz_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt positiveSchwarz (positiveSchwarzKernel x) x := by
  have hc : ContinuousOn positiveSchwarzKernel (Ioi (0 : ℝ)) :=
    fun q hq => (positiveSchwarzKernel_continuousAt hq).continuousWithinAt
  have hm : StronglyMeasurableAtFilter positiveSchwarzKernel (𝓝 x) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc x hx
  have hh := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl : IntervalIntegrable positiveSchwarzKernel volume x x)
    hm (positiveSchwarzKernel_continuousAt hx)
  apply (hh.const_add (positiveSchwarz x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
  have he := positiveSchwarz_boundary_FTC hx hu
  linear_combination he


lemma positiveHat_pure_imaginary {x : ℝ} (hx : 0 < x) :
    positiveHat x = ((2 * (positiveJ x).im : ℝ) : ℂ) * I := by
  rw [positiveHat_conjugate_relation hx]
  apply Complex.ext <;> simp [mul_re, mul_im]
  ring

lemma positiveSchwarz_inverse_re {x : ℝ} (hx : 0 < x) :
    ((positiveSchwarz x)⁻¹).re = 1 / 2 := by
  have he : (positiveSchwarz x)⁻¹ * positiveHat x = positiveJ x := by
    rw [positiveSchwarz, inv_div, div_mul_cancel₀ _ (positiveHat_ne_zero hx)]
  have hh := congrArg Complex.im he
  rw [positiveHat_pure_imaginary hx] at hh
  have hi : ((positiveSchwarz x)⁻¹).re * (2 * (positiveJ x).im) = (positiveJ x).im := by
    simpa [mul_re, mul_im] using hh
  apply mul_right_cancel₀ (positiveJ_im_pos hx).ne'
  nlinarith [hi]

def positiveSchwarzHeight (x : ℝ) : ℝ := ((positiveSchwarz x)⁻¹).im

lemma positiveSchwarz_inverse {x : ℝ} (hx : 0 < x) :
    (positiveSchwarz x)⁻¹ = (1 / 2 : ℂ) + (positiveSchwarzHeight x : ℂ) * I := by
  apply Complex.ext
  · simpa using positiveSchwarz_inverse_re hx
  · simp [positiveSchwarzHeight]

lemma positiveHeight_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt positiveSchwarzHeight x :=
  Complex.continuous_im.continuousAt.comp
    ((positiveSchwarz_continuousAt hx).inv₀ (positiveSchwarz_ne_zero hx))

lemma positiveHeight_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt positiveSchwarzHeight (-6 * Real.pi / (5 * (positiveJ x).im ^ 2)) x := by
  have hh := (positiveSchwarz_hasDerivAt hx).inv (positiveSchwarz_ne_zero hx)
  let d : ℝ := -6 * Real.pi / (5 * (positiveJ x).im ^ 2)
  have hj : positiveJ x ≠ 0 := positiveJ_ne_zero hx
  have hb : (positiveJ x).im ≠ 0 := (positiveJ_im_pos hx).ne'
  have hH : positiveHat x ^ 2 = -4 * (((positiveJ x).im : ℂ)) ^ 2 := by
    rw [positiveHat_pure_imaginary hx]
    push_cast
    linear_combination (4 : ℂ) * (((positiveJ x).im : ℂ)) ^ 2 * I_sq
  have hc : -(positiveSchwarzKernel x) / positiveSchwarz x ^ 2 = (d : ℂ) * I := by
    have hp : -(positiveSchwarzKernel x) / positiveSchwarz x ^ 2 =
        24 * (Real.pi : ℂ) * I / (5 * positiveHat x ^ 2) := by
      unfold positiveSchwarzKernel positiveSchwarz
      field_simp [hj, positiveHat_ne_zero hx]
    rw [hp, hH]
    dsimp [d]
    push_cast
    field_simp [hb]
    ring
  rw [hc] at hh
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hh
  change HasDerivAt positiveSchwarzHeight (((d : ℂ) * I).im) x at hi
  simpa only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
    add_zero, mul_one] using hi

/-- A real height with genuine derivative, not an orbit-progress premise. -/
theorem positiveHeight_strictAntiOn : StrictAntiOn positiveSchwarzHeight (Ioi (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (positiveHeight_continuousAt hx).continuousWithinAt)
  intro x hx
  rw [isOpen_Ioi.interior_eq] at hx
  rw [(positiveHeight_hasDerivAt hx).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
    (mul_pos (by norm_num) (sq_pos_of_pos (positiveJ_im_pos hx)))

lemma positiveHeight_infinity :
    Tendsto positiveSchwarzHeight atTop (𝓝 (Real.sqrt 3 / 2)) := by
  have hh := (positiveSchwarz_infinity.inv₀ infinityValue_ne_zero)
  have he : infinitySchwarzValue⁻¹ = infinityPhase := by
    simp [infinitySchwarzValue]
  have hi := Complex.continuous_im.continuousAt.tendsto.comp hh
  unfold positiveSchwarzHeight
  simpa only [Function.comp_def, he, infinityPhase_im] using hi

lemma positiveHeight_gt_limit {x : ℝ} (hx : 0 < x) :
    Real.sqrt 3 / 2 < positiveSchwarzHeight x := by
  have hxp : 0 < x + 1 := by linarith
  have hle : Real.sqrt 3 / 2 ≤ positiveSchwarzHeight (x + 1) := by
    apply le_of_tendsto positiveHeight_infinity
    filter_upwards [Filter.eventually_gt_atTop (x + 1)] with q hq
    exact (positiveHeight_strictAntiOn hxp (hxp.trans hq) hq).le
  exact hle.trans_lt (positiveHeight_strictAntiOn hx hxp (by linarith))


lemma positiveSchwarz_zero_value : positiveSchwarz 0 = 0 := by
  have hr : positiveRadius 0 = 1 := by
    norm_num [positiveRadius, positiveMagnitude, middleA]
  have hi : (positiveRoot 0 0).im = 0 := by rw [positiveRoot3_im, hr]; norm_num
  rw [positiveSchwarz, positiveHat_coefficient]
  simp [hi]

lemma positiveSchwarz_zero : Tendsto positiveSchwarz (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hg : Tendsto globalOriginalSchwarz (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [ofReal_zero, middleSchwarz_endpoints.2] using
      globalOriginalSchwarz_middle_upper_trace
        (by norm_num [middleClosed] : (0 : ℝ) ∈ middleClosed)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hh := Metric.tendsto_nhds.mp hg (e / 2) (half_pos he)
  obtain ⟨d, hd, hB⟩ := Metric.mem_nhdsWithin_iff.mp hh
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℝ) (half_pos hd))] with x hx hxb
  have hxp : 0 < x := hx
  have := upper_real_neBot x
  have hxN : ‖(x : ℂ)‖ < d := by
    have hxR : |x| < d / 2 := by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hxb
    rw [norm_real, Real.norm_eq_abs]
    linarith
  have hnear : ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (x : ℂ), s ∈ ball (0 : ℂ) d :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hxN))
  have hle : ‖positiveSchwarz x‖ ≤ e / 2 := by
    apply le_of_tendsto (positiveSchwarz_upper_trace hxp).norm
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hb
    have hh : dist (globalOriginalSchwarz s) 0 < e / 2 := hB ⟨hb, hs⟩
    simpa only [dist_zero_right] using hh.le
  simpa only [dist_zero_right] using hle.trans_lt (by linarith : e / 2 < e)

lemma positiveHeight_zero_atTop :
    Tendsto positiveSchwarzHeight (𝓝[>] (0 : ℝ)) atTop := by
  have hn : Tendsto (fun x => ‖positiveSchwarz x‖) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using positiveSchwarz_zero.norm, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact norm_pos_iff.mpr (positiveSchwarz_ne_zero hx)
  have hi := tendsto_inv_nhdsGT_zero.comp hn
  apply Filter.tendsto_atTop.mpr
  intro a
  filter_upwards [self_mem_nhdsWithin, hi.eventually_gt_atTop (max a 0 + 1)] with x hx hInv
  have hy : 0 < positiveSchwarzHeight x :=
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).trans (positiveHeight_gt_limit hx)
  have hbound : ‖positiveSchwarz x‖⁻¹ ≤ 1 + positiveSchwarzHeight x := by
    rw [← norm_inv, positiveSchwarz_inverse hx]
    calc
      ‖(1 / 2 : ℂ) + (positiveSchwarzHeight x : ℂ) * I‖ ≤
          ‖(1 / 2 : ℂ)‖ + ‖(positiveSchwarzHeight x : ℂ) * I‖ := norm_add_le _ _
      _ = 1 / 2 + positiveSchwarzHeight x := by
        norm_num [norm_mul, Real.norm_eq_abs, abs_of_pos hy]
      _ ≤ 1 + positiveSchwarzHeight x := by linarith
  change max a 0 + 1 < ‖positiveSchwarz x‖⁻¹ at hInv
  linarith [le_max_left a 0]

lemma positiveHeight_surjOn :
    SurjOn positiveSchwarzHeight (Ioi (0 : ℝ)) (Ioi (Real.sqrt 3 / 2)) := by
  intro y hy
  have ha : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x ∧ y < positiveSchwarzHeight x := by
    filter_upwards [self_mem_nhdsWithin, positiveHeight_zero_atTop.eventually_gt_atTop y]
      with x hx hyx
    exact ⟨hx, hyx⟩
  obtain ⟨a, ha0, hay⟩ := ha.exists
  have hb : ∀ᶠ x : ℝ in atTop, a < x ∧ positiveSchwarzHeight x < y := by
    filter_upwards [Filter.eventually_gt_atTop a,
      positiveHeight_infinity.eventually (Iio_mem_nhds hy)] with x hx hxy
    exact ⟨hx, hxy⟩
  obtain ⟨b, hab, hby⟩ := hb.exists
  have hc : ContinuousOn positiveSchwarzHeight (Icc a b) := fun x hx =>
    (positiveHeight_continuousAt (ha0.trans_le hx.1)).continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab.le hc ⟨hby.le, hay.le⟩
  exact ⟨x, ha0.trans_le hx.1, he⟩


def outerCircleParameter (y : ℝ) : ℂ := ((1 / 2 : ℂ) + (y : ℂ) * I)⁻¹
def positiveOuterArc : Set ℂ :=
  {z | ‖z - 1‖ = 1 ∧ 0 < z.re ∧ z.re < 1 / 2 ∧ z.im < 0}
def negativeOuterArc : Set ℂ :=
  {z | ‖z‖ = 1 ∧ 1 / 2 < z.re ∧ z.re < 1 ∧ z.im < 0}

lemma outerDen_pos (y : ℝ) : 0 < 1 / 4 + y ^ 2 := by nlinarith [sq_nonneg y]
lemma outerCircleParameter_re (y : ℝ) :
    (outerCircleParameter y).re = (1 / 2) / (1 / 4 + y ^ 2) := by
  norm_num [outerCircleParameter, inv_re, normSq_apply, mul_re, mul_im, pow_two]
lemma outerCircleParameter_im (y : ℝ) :
    (outerCircleParameter y).im = -y / (1 / 4 + y ^ 2) := by
  norm_num [outerCircleParameter, inv_im, normSq_apply, mul_re, mul_im, pow_two]

lemma outerCircleParameter_circle (y : ℝ) : ‖outerCircleParameter y - 1‖ = 1 := by
  have hh : normSq (outerCircleParameter y - 1) = 1 := by
    rw [normSq_apply, sub_re, sub_im, one_re, one_im,
      outerCircleParameter_re, outerCircleParameter_im]
    field_simp [(outerDen_pos y).ne']
    ring
  rw [normSq_eq_norm_sq] at hh
  nlinarith [norm_nonneg (outerCircleParameter y - 1)]

lemma outerCircleParameter_mem {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    outerCircleParameter y ∈ positiveOuterArc := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < y := by linarith
  have hd : 1 < 1 / 4 + y ^ 2 := by nlinarith
  refine ⟨outerCircleParameter_circle y, ?_, ?_, ?_⟩
  · rw [outerCircleParameter_re]
    exact div_pos (by norm_num) (outerDen_pos y)
  · rw [outerCircleParameter_re, div_lt_iff₀ (outerDen_pos y)]
    linarith
  · rw [outerCircleParameter_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) (outerDen_pos y)

lemma outerCircleParameter_surjOn :
    SurjOn outerCircleParameter (Ioi (Real.sqrt 3 / 2)) positiveOuterArc := by
  intro z hz
  have hN : normSq z = 2 * z.re := by
    have hh : normSq (z - 1) = 1 := by rw [normSq_eq_norm_sq, hz.1]; norm_num
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero] at hh ⊢
    nlinarith
  have hNp : 0 < normSq z := by rw [hN]; linarith [hz.2.1]
  let y : ℝ := (z⁻¹).im
  have hyp : 0 < y := by
    dsimp [y]
    rw [inv_im]
    exact div_pos (neg_pos.mpr hz.2.2.2) hNp
  have hR : (z⁻¹).re = 1 / 2 := by
    rw [inv_re, hN]
    field_simp [hz.2.1.ne']
  have hy2 : 3 / 4 < y ^ 2 := by
    dsimp [y]
    rw [inv_im, div_pow, neg_sq]
    apply (lt_div_iff₀ (sq_pos_of_pos hNp)).mpr
    have he : z.re ^ 2 + z.im ^ 2 = 2 * z.re := by simpa only [normSq_apply, pow_two] using hN
    rw [hN]
    nlinarith [mul_pos hz.2.1 (sub_pos.mpr hz.2.2.1)]
  have h3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hy : Real.sqrt 3 / 2 < y := by nlinarith [Real.sqrt_nonneg 3]
  refine ⟨y, hy, ?_⟩
  apply inv_injective
  rw [outerCircleParameter, inv_inv]
  apply Complex.ext
  · simpa using hR.symm
  · simp [y]

lemma positiveSchwarz_parameter {x : ℝ} (hx : 0 < x) :
    positiveSchwarz x = outerCircleParameter (positiveSchwarzHeight x) := by
  rw [outerCircleParameter, ← positiveSchwarz_inverse hx, inv_inv]

theorem positiveSchwarz_mem_arc {x : ℝ} (hx : 0 < x) : positiveSchwarz x ∈ positiveOuterArc := by
  rw [positiveSchwarz_parameter hx]
  exact outerCircleParameter_mem (positiveHeight_gt_limit hx)

theorem positiveSchwarz_injOn : InjOn positiveSchwarz (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  apply positiveHeight_strictAntiOn.injOn ha hb
  exact congrArg (fun z : ℂ => (z⁻¹).im) hab

theorem positiveSchwarz_image : positiveSchwarz '' Ioi (0 : ℝ) = positiveOuterArc := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact positiveSchwarz_mem_arc hx
  · intro hz
    obtain ⟨y, hy, he⟩ := outerCircleParameter_surjOn hz
    obtain ⟨x, hx, hxy⟩ := positiveHeight_surjOn hy
    exact ⟨x, hx, by rw [positiveSchwarz_parameter hx, hxy, he]⟩

theorem positiveSchwarz_bijOn : BijOn positiveSchwarz (Ioi (0 : ℝ)) positiveOuterArc :=
  ⟨fun _ hx => positiveSchwarz_mem_arc hx, positiveSchwarz_injOn,
    fun z hz => by rw [← positiveSchwarz_image] at hz; exact hz⟩

lemma outerParameter_re_strictAntiOn :
    StrictAntiOn (fun y => (outerCircleParameter y).re) (Ioi (Real.sqrt 3 / 2)) := by
  intro a ha b hb hab
  have hap : 0 < a := (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).trans ha
  have hbp : 0 < b := hap.trans hab
  change (outerCircleParameter b).re < (outerCircleParameter a).re
  rw [outerCircleParameter_re, outerCircleParameter_re]
  apply div_lt_div_of_pos_left (by norm_num) (outerDen_pos a)
  nlinarith

theorem positiveSchwarz_re_strictMonoOn :
    StrictMonoOn (fun x => (positiveSchwarz x).re) (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  change (positiveSchwarz a).re < (positiveSchwarz b).re
  rw [positiveSchwarz_parameter ha, positiveSchwarz_parameter hb]
  exact outerParameter_re_strictAntiOn (positiveHeight_gt_limit hb) (positiveHeight_gt_limit ha)
    (positiveHeight_strictAntiOn ha hb hab)


/-- Static identity for the genuine whole-H period pair; no forced return is reflected. -/
theorem globalSchwarz_static_reflection {s : ℂ} (hs : 0 < s.im) :
    globalOriginalSchwarz s = 1 - star (globalOriginalSchwarz (periodReflection s)) := by
  have hφ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  have hH := globalOriginalHat_reflection hs
  have hJ := reflected_rootSegmentPeriod hφ
  rw [periodReflection_involution] at hJ
  change globalOriginalJ s = I * star (globalOriginalJ (periodReflection s)) at hJ
  have hn := globalOriginalJ_ne_zero hφ
  have he : globalOriginalHat s = globalOriginalJ s -
      I * star (globalOriginalHat (periodReflection s)) := by linear_combination hH
  unfold globalOriginalSchwarz
  rw [he, hJ, star_div₀]
  have hn' : star (globalOriginalJ (periodReflection s)) ≠ 0 := by simpa using hn
  field_simp [hn', I_ne_zero]

def negativeSchwarz (x : ℝ) : ℂ := 1 - star (positiveSchwarz (-4 / 3 - x))

lemma infinityValue_reflection : 1 - star infinitySchwarzValue = infinitySchwarzValue := by
  apply Complex.ext
  · simp only [sub_re, one_re, Complex.star_def, conj_re, infinityValue_re]
    norm_num
  · simp only [sub_im, one_im, Complex.star_def, conj_im, zero_sub, neg_neg]

lemma outer_reflection_positive {z : ℂ} (hz : z ∈ positiveOuterArc) :
    1 - star z ∈ negativeOuterArc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 1 - star z = -star (z - 1) by simp, norm_neg, norm_star, hz.1]
  · simp only [sub_re, one_re, Complex.star_def, conj_re]
    linarith [hz.2.2.1]
  · simp only [sub_re, one_re, Complex.star_def, conj_re]
    linarith [hz.2.1]
  · simpa only [sub_im, one_im, Complex.star_def, conj_im, zero_sub, neg_neg] using hz.2.2.2
lemma outer_reflection_negative {z : ℂ} (hz : z ∈ negativeOuterArc) :
    1 - star z ∈ positiveOuterArc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 1 - star z - 1 = -star z by ring, norm_neg, norm_star, hz.1]
  · simp only [sub_re, one_re, Complex.star_def, conj_re]
    linarith [hz.2.2.1]
  · simp only [sub_re, one_re, Complex.star_def, conj_re]
    linarith [hz.2.1]
  · simpa only [sub_im, one_im, Complex.star_def, conj_im, zero_sub, neg_neg] using hz.2.2.2

lemma upperReflection_tendsto (x : ℝ) :
    Tendsto periodReflection (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝[{s : ℂ | 0 < s.im}] ((-4 / 3 - x : ℝ) : ℂ)) := by
  have hc : Continuous periodReflection := by unfold periodReflection; fun_prop
  have he : periodReflection (x : ℂ) = ((-4 / 3 - x : ℝ) : ℂ) := by
    simp [periodReflection]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · rw [← he]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rwa [periodReflection_im]

/-- The full actual negative upper ray, not raw values of the old fixed contours. -/
theorem negativeSchwarz_upper_trace {x : ℝ} (hx : x < -4 / 3) :
    Tendsto globalOriginalSchwarz (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (negativeSchwarz x)) := by
  have hp : 0 < -4 / 3 - x := by linarith
  have hh := (positiveSchwarz_upper_trace hp).comp (upperReflection_tendsto x)
  have hS := (continuous_star.tendsto (positiveSchwarz (-4 / 3 - x))).comp hh
  apply (tendsto_const_nhds.sub hS).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (globalSchwarz_static_reflection hs).symm

lemma negativeSchwarz_continuousAt {x : ℝ} (hx : x < -4 / 3) :
    ContinuousAt negativeSchwarz x := by
  have hφ : ContinuousAt (fun x : ℝ => -4 / 3 - x) x := by fun_prop
  exact continuousAt_const.sub (continuous_star.continuousAt.comp
    ((positiveSchwarz_continuousAt (by linarith : 0 < -4 / 3 - x)).comp hφ))

theorem negativeSchwarz_mem_arc {x : ℝ} (hx : x < -4 / 3) :
    negativeSchwarz x ∈ negativeOuterArc :=
  outer_reflection_positive (positiveSchwarz_mem_arc (by linarith : 0 < -4 / 3 - x))

theorem negativeSchwarz_re_strictMonoOn :
    StrictMonoOn (fun x => (negativeSchwarz x).re) (Iio (-4 / 3 : ℝ)) := by
  intro a ha b hb hab
  change a < -4 / 3 at ha
  change b < -4 / 3 at hb
  have hA : 0 < -4 / 3 - a := by linarith
  have hB : 0 < -4 / 3 - b := by linarith
  have hh := positiveSchwarz_re_strictMonoOn hB hA (by linarith : -4 / 3 - b < -4 / 3 - a)
  change (negativeSchwarz a).re < (negativeSchwarz b).re
  simp only [negativeSchwarz, sub_re, one_re, Complex.star_def, conj_re]
  linarith

theorem negativeSchwarz_injOn : InjOn negativeSchwarz (Iio (-4 / 3 : ℝ)) := by
  intro a ha b hb he
  exact negativeSchwarz_re_strictMonoOn.injOn ha hb (congrArg Complex.re he)

theorem negativeSchwarz_image : negativeSchwarz '' Iio (-4 / 3 : ℝ) = negativeOuterArc := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact negativeSchwarz_mem_arc hx
  · intro hz
    have hp := outer_reflection_negative hz
    rw [← positiveSchwarz_image] at hp
    obtain ⟨a, ha, he⟩ := hp
    change 0 < a at ha
    refine ⟨-4 / 3 - a, by change (-4 / 3 : ℝ) - a < -4 / 3; linarith, ?_⟩
    rw [negativeSchwarz, show (-4 / 3 : ℝ) - (-4 / 3 - a) = a by ring, he]
    simp

theorem negativeSchwarz_bijOn :
    BijOn negativeSchwarz (Iio (-4 / 3 : ℝ)) negativeOuterArc :=
  ⟨fun _ hx => negativeSchwarz_mem_arc hx, negativeSchwarz_injOn,
    fun z hz => by rw [← negativeSchwarz_image] at hz; exact hz⟩

lemma negativeSchwarz_minus_limit :
    Tendsto negativeSchwarz (𝓝[<] (-4 / 3 : ℝ)) (𝓝 (1 : ℂ)) := by
  have hφ : Tendsto (fun x : ℝ => -4 / 3 - x) (𝓝[<] (-4 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun x : ℝ => -4 / 3 - x) := by fun_prop
      simpa only [sub_self] using
        (hc.continuousAt (x := (-4 / 3 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x < -4 / 3 at hx
      change 0 < -4 / 3 - x
      linarith
  have hh := (continuous_star.tendsto (0 : ℂ)).comp (positiveSchwarz_zero.comp hφ)
  unfold negativeSchwarz
  simpa only [Function.comp_def, star_zero, sub_zero] using
    (tendsto_const_nhds.sub hh : Tendsto (fun x => (1 : ℂ) - star
      (positiveSchwarz (-4 / 3 - x))) (𝓝[<] (-4 / 3 : ℝ)) (𝓝 (1 - star (0 : ℂ))))

lemma negativeSchwarz_infinity : Tendsto negativeSchwarz atBot (𝓝 infinitySchwarzValue) := by
  have hφ : Tendsto (fun x : ℝ => -4 / 3 - x) atBot atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [Filter.eventually_le_atBot (-4 / 3 - a)] with x hx
    linarith
  have hh := (continuous_star.tendsto infinitySchwarzValue).comp (positiveSchwarz_infinity.comp hφ)
  unfold negativeSchwarz
  simpa only [Function.comp_def, infinityValue_reflection] using
    (tendsto_const_nhds.sub hh : Tendsto (fun x => (1 : ℂ) - star
      (positiveSchwarz (-4 / 3 - x))) atBot (𝓝 (1 - star infinitySchwarzValue)))

end WP.Analysis.PainleveUnboundedSchwarz
