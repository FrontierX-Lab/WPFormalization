import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleDensityTailBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual estimates uniform on an entire horizontal line, including near the curve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric MeasureTheory Bornology
open scoped Topology

lemma real_log_difference_bound {d x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / d := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (C := 1 / d)
    (fun t (ht : t ∈ Ici d) => (Real.hasDerivAt_log (hd.trans_le ht).ne').differentiableAt)
    (fun t (ht : t ∈ Ici d) => by
      rw [Real.deriv_log, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd.trans_le ht))]
      simpa only [one_div] using one_div_le_one_div_of_le hd ht)
    (convex_Ici d) hy hx
  simpa only [Real.norm_eq_abs, one_div, div_eq_mul_inv, mul_comm, mul_one] using hh

lemma complex_log_difference_bound {d : ℝ} (hd : 0 < d) {v w : ℂ}
    (hv : d ≤ ‖v‖) (hw : d ≤ ‖w‖) :
    ‖log v - log w‖ ≤ ‖v - w‖ / d + 2 * Real.pi := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re, sub_im, log_re, log_im]
  apply add_le_add _ (abs_arg_sub_arg_lt v w).le
  exact (real_log_difference_bound hd hv hw).trans
    (div_le_div_of_nonneg_right (abs_norm_sub_norm_le v w) hd.le)

lemma saddleUnitArc_chord_bound {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ‖saddleContour a (p + 1) - saddleContour a (p - 1)‖ ≤ 180 * a * (|p| + 2) := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (C := 90 * a * (|p| + 2))
    (fun t (_ht : t ∈ Icc (p - 1) (p + 1)) => (saddleContour_hasDerivAt a t).differentiableAt)
    (fun t (ht : t ∈ Icc (p - 1) (p + 1)) => by
      rw [(saddleContour_hasDerivAt a t).deriv]
      apply (saddleContourDeriv_bound ha t).trans
      have hb : |t| ≤ |p| + 1 := by
        apply abs_le.mpr
        constructor <;> linarith [ht.1, ht.2, le_abs_self p, neg_abs_le p]
      nlinarith)
    (convex_Icc (p - 1) (p + 1))
    (show p - 1 ∈ Icc (p - 1) (p + 1) by constructor <;> linarith)
    (show p + 1 ∈ Icc (p - 1) (p + 1) by constructor <;> linarith)
  norm_num [Real.norm_eq_abs] at hh
  nlinarith

lemma saddleUnitArc_pole_bound {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) {p : ℝ} (hp : (saddleContour a p).im = z.im) :
    ‖saddleLocalPole a (p - 1) (p + 1) z‖ ≤ 30 * (|p| + 2) + 2 * Real.pi := by
  have h1 : 6 * a ≤ ‖saddleContour a (p - 1) - z‖ := by
    simpa only [sub_sub_cancel_left, abs_neg, abs_one, mul_one] using
      saddleHorizontal_denominator ha hp (p - 1)
  have h2 : 6 * a ≤ ‖saddleContour a (p + 1) - z‖ := by
    simpa only [add_sub_cancel_left, abs_one, mul_one] using
      saddleHorizontal_denominator ha hp (p + 1)
  have hbound (v w : ℂ) (hv : 6 * a ≤ ‖v‖) (hw : 6 * a ≤ ‖w‖)
      (hvw : ‖v - w‖ ≤ 180 * a * (|p| + 2)) :
      ‖log v - log w‖ ≤ 30 * (|p| + 2) + 2 * Real.pi := by
    apply (complex_log_difference_bound (by positivity) hv hw).trans
    gcongr
    exact (div_le_iff₀ (by positivity : 0 < 6 * a)).mpr (by nlinarith)
  have hside := saddleSides_partition ha
  have hzs : z ∈ saddlePlusSide a ∪ saddleMinusSide a := by rwa [hside.1]
  rcases hzs with hplus | hminus
  · rw [saddleLocalPole_plus ha hplus]
    apply hbound (z - saddleContour a (p + 1)) (z - saddleContour a (p - 1))
      (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
    have he : z - saddleContour a (p + 1) - (z - saddleContour a (p - 1)) =
        -(saddleContour a (p + 1) - saddleContour a (p - 1)) := by ring
    rw [he, norm_neg]
    exact saddleUnitArc_chord_bound ha p
  · rw [saddleLocalPole_minus ha hminus]
    apply hbound (saddleContour a (p + 1) - z) (saddleContour a (p - 1) - z) h2 h1
    have he : saddleContour a (p + 1) - z - (saddleContour a (p - 1) - z) =
        saddleContour a (p + 1) - saddleContour a (p - 1) := by ring
    rw [he]
    exact saddleUnitArc_chord_bound ha p

/-- Subtract the true density at the unique same-height curve point. -/
def saddleHorizontalRegular (a p : ℝ) (z : ℂ) (q : ℝ) : ℂ :=
  (saddleCurveDensity a q - saddleCurveDensity a p) /
    (saddleContour a q - z) * saddleContourDeriv a q

lemma saddleHorizontalRegular_bound {a p : ℝ} (ha : 0 < a) (hp2 : 2 ≤ |p|) {z : ℂ}
    (hp : (saddleContour a p).im = z.im) {q : ℝ} (hq : |q - p| ≤ 1) :
    ‖saddleHorizontalRegular a p z q‖ ≤
      15 * saddleLocalDensityBound a p * (|p| + 2) := by
  have hqU : |q| ≤ |p| + 1 := by
    have hh := abs_sub_le q p 0
    simp only [sub_zero] at hh
    linarith
  have hD : ‖saddleContourDeriv a q‖ ≤ 90 * a * (|p| + 2) :=
    (saddleContourDeriv_bound ha q).trans (by nlinarith)
  have hn : ‖saddleCurveDensity a q - saddleCurveDensity a p‖ /
      ‖saddleContour a q - z‖ ≤ saddleLocalDensityBound a p / (6 * a) := by
    by_cases he : q = p
    · subst q
      simp only [sub_self, norm_zero, zero_div]
      positivity [saddleLocalDensityBound_nonneg ha p]
    · have hqp : 0 < |q - p| := abs_pos.mpr (sub_ne_zero.mpr he)
      have hden := saddleHorizontal_denominator ha hp q
      have hd0 : 0 < ‖saddleContour a q - z‖ := lt_of_lt_of_le (by positivity) hden
      apply (div_le_iff₀ hd0).mpr
      have hb := saddleCurveDensity_local_sub_bound ha hp2 hq
      have hB := saddleLocalDensityBound_nonneg ha p
      calc
        _ ≤ saddleLocalDensityBound a p * |q - p| := hb
        _ = (saddleLocalDensityBound a p / (6 * a)) * (6 * a * |q - p|) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  rw [saddleHorizontalRegular, norm_mul, norm_div]
  calc
    _ ≤ (saddleLocalDensityBound a p / (6 * a)) * (90 * a * (|p| + 2)) := by
      apply mul_le_mul hn hD (norm_nonneg _)
      positivity [saddleLocalDensityBound_nonneg ha p]
    _ = _ := by field_simp; ring

lemma saddleHorizontalRegular_integral_bound {a p : ℝ} (ha : 0 < a) (hp2 : 2 ≤ |p|)
    {z : ℂ} (hp : (saddleContour a p).im = z.im) :
    ‖∫ q in (p - 1)..(p + 1), saddleHorizontalRegular a p z q‖ ≤
      30 * saddleLocalDensityBound a p * (|p| + 2) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := saddleHorizontalRegular a p z)
    (C := 15 * saddleLocalDensityBound a p * (|p| + 2)) (fun q
    (hq : q ∈ uIoc (p - 1) (p + 1)) => saddleHorizontalRegular_bound (q := q) ha hp2 hp
      (by
        rw [uIoc_of_le (by linarith : p - 1 ≤ p + 1)] at hq
        exact abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩))
  norm_num at hh
  nlinarith

/-- Integrable moving majorant for the original outside-arc kernel. -/
def saddleHorizontalTailMajorant (a p q : ℝ) : ℝ :=
  ‖actualSaddleIntegrand a q‖ / (6 * a * max 1 |q - p|)

def saddleHorizontalTailBound (a p : ℝ) : ℝ := ∫ q : ℝ, saddleHorizontalTailMajorant a p q

lemma saddleHorizontalTailMajorant_continuous {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Continuous (saddleHorizontalTailMajorant a p) := by
  unfold saddleHorizontalTailMajorant
  exact (actualSaddleIntegrand_continuous ha).norm.div
    (continuous_const.mul (continuous_const.max (continuous_abs.comp
      (continuous_id.sub continuous_const)))) (fun q => by positivity)

lemma saddleHorizontalTailMajorant_bound {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    |saddleHorizontalTailMajorant a p q| ≤ ‖actualSaddleIntegrand a q‖ / (6 * a) := by
  have hd : (0 : ℝ) < 6 * a * max 1 |q - p| := by positivity
  rw [saddleHorizontalTailMajorant, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (by nlinarith [le_max_left (1 : ℝ) |q - p|])

lemma saddleHorizontalTailMajorant_integrable {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Integrable (saddleHorizontalTailMajorant a p) := by
  apply ((actualSaddleIntegrand_integrable ha).norm.div_const (6 * a)).mono'
    (saddleHorizontalTailMajorant_continuous ha p).aestronglyMeasurable
  exact ae_of_all _ (fun q => by simpa only [Real.norm_eq_abs] using
    saddleHorizontalTailMajorant_bound ha p q)

lemma saddleHorizontalTailBound_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (saddleHorizontalTailBound a) (cocompact ℝ) (𝓝 0) := by
  have hlim (q : ℝ) : Tendsto (fun p => saddleHorizontalTailMajorant a p q)
      (cocompact ℝ) (𝓝 0) := by
    have hd : Tendsto (fun p : ℝ => |q - p|) (cocompact ℝ) atTop := by
      simpa only [Real.dist_eq, abs_sub_comm] using tendsto_dist_right_cocompact_atTop q
    have hm : Tendsto (fun p : ℝ => max 1 |q - p|) (cocompact ℝ) atTop :=
      tendsto_atTop_mono (fun _ => le_max_right _ _) hd
    have hi := (tendsto_inv_atTop_zero.comp (hm.const_mul_atTop (by positivity : 0 < 6 * a)))
      |>.const_mul ‖actualSaddleIntegrand a q‖
    simpa only [saddleHorizontalTailMajorant, mul_zero, div_eq_mul_inv, Function.comp_def] using
      hi
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [← cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖actualSaddleIntegrand a q‖ / (6 * a))
    (Eventually.of_forall (fun p => (saddleHorizontalTailMajorant_integrable ha
      p).aestronglyMeasurable))
    (Eventually.of_forall (fun p => ae_of_all _ (fun q => by simpa only [Real.norm_eq_abs] using
      (saddleHorizontalTailMajorant_bound ha p q))))
    ((actualSaddleIntegrand_integrable ha).norm.div_const (6 * a)) (ae_of_all _ hlim)
  convert! hh using 1
  simp only [integral_zero]

lemma saddleHorizontalTailCauchy_bound {a : ℝ} (ha : 0 < a) {z : ℂ} {p : ℝ}
    (hp : (saddleContour a p).im = z.im) :
    ‖saddleTailCauchy a (p - 1) (p + 1) z‖ ≤ saddleHorizontalTailBound a p := by
  apply (norm_integral_le_of_norm_le
    (saddleHorizontalTailMajorant_integrable ha p).integrableOn _).trans
  · exact setIntegral_le_integral (saddleHorizontalTailMajorant_integrable ha p)
      (ae_of_all _ (fun q => by unfold saddleHorizontalTailMajorant; positivity))
  · apply (ae_restrict_iff' measurableSet_Ioc.compl).mpr
    refine ae_of_all _ (fun q hq => ?_)
    have hqp : 1 ≤ |q - p| := by
      by_contra hh
      have hb := abs_lt.mp (lt_of_not_ge hh)
      exact hq ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [saddleKernel, norm_div, saddleHorizontalTailMajorant, max_eq_right hqp]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (saddleHorizontal_denominator ha hp q)

lemma saddleHorizontalRegular_intervalIntegrable {a : ℝ} (ha : 0 < a) (p : ℝ) {z : ℂ}
    (hz : z ∈ saddleOffContour a) :
    IntervalIntegrable (saddleHorizontalRegular a p z) volume (p - 1) (p + 1) := by
  apply ContinuousOn.intervalIntegrable
  exact (((saddleCurveDensity_continuous ha).sub continuous_const).continuousOn.div
    ((saddleContour_continuous a).sub continuous_const).continuousOn (fun q _ => by
      intro he
      exact hz ⟨q, sub_eq_zero.mp he⟩)).mul (saddleContourDeriv_continuous a).continuousOn

lemma actualSaddleCauchy_horizontal_decomposition {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) (p : ℝ) :
    actualSaddleCauchy a z =
      (∫ q in (p - 1)..(p + 1), saddleHorizontalRegular a p z q) +
      saddleCurveDensity a p * saddleLocalPole a (p - 1) (p + 1) z +
      saddleTailCauchy a (p - 1) (p + 1) z := by
  have he : (fun q => saddleKernel a z q) = fun q => saddleHorizontalRegular a p z q +
      saddleCurveDensity a p * (saddleContourDeriv a q / (saddleContour a q - z)) := by
    funext q
    rw [saddleKernel, saddleHorizontalRegular, actualSaddleIntegrand_density]
    dsimp [saddleCurveDensity]
    ring
  have hs := integral_add_compl (s := Ioc (p - 1) (p + 1)) measurableSet_Ioc
    (saddleKernel_integrable ha hz)
  rw [← intervalIntegral.integral_of_le (by linarith : p - 1 ≤ p + 1)] at hs
  have hloc : (∫ q in (p - 1)..(p + 1), saddleKernel a z q) =
      (∫ q in (p - 1)..(p + 1), saddleHorizontalRegular a p z q) +
        saddleCurveDensity a p * saddleLocalPole a (p - 1) (p + 1) z := by
    rw [he, intervalIntegral.integral_add (saddleHorizontalRegular_intervalIntegrable ha p hz)
      ((saddleLocalPole_integrable ha hz _ _).const_mul (saddleCurveDensity a p)),
      intervalIntegral.integral_const_mul]
    rfl
  rw [hloc] at hs
  exact hs.symm

/-- Actual horizontal bound, uniform in the entire horizontal displacement of z. -/
theorem actualSaddleCauchy_horizontal_bound {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) {p : ℝ} (hp : (saddleContour a p).im = z.im)
    (hp2 : 2 ≤ |p|) : ‖actualSaddleCauchy a z‖ ≤
      30 * saddleLocalDensityBound a p * (|p| + 2) +
      ‖saddleCurveDensity a p‖ * (30 * (|p| + 2) + 2 * Real.pi) + saddleHorizontalTailBound a p
        := by
  rw [actualSaddleCauchy_horizontal_decomposition ha hz p]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (saddleHorizontalTailCauchy_bound ha hp)
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (saddleHorizontalRegular_integral_bound ha hp2 hp)
    (mul_le_mul_of_nonneg_left (saddleUnitArc_pole_bound ha hz hp) (norm_nonneg _))

lemma saddleCurveDensity_pole_weight_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ => ‖saddleCurveDensity a p‖ * (30 * (|p| + 2) + 2 * Real.pi))
      (cocompact ℝ) (𝓝 0) := by
  have hn : Tendsto (fun p : ℝ => |p|) (cocompact ℝ) atTop := by
    convert! tendsto_norm_cocompact_atTop (E := ℝ) using 1
  have hh := ((polynomialGaussian_shift_tendsto (saddleDensityRate_pos ha) 1).comp hn)
    |>.const_mul (saddleDensityAmplitude a * (30 + Real.pi))
  have hlim : Tendsto (fun p : ℝ => saddleDensityAmplitude a * (30 + Real.pi) *
      ((|p| + 2) * Real.exp (-saddleDensityRate a * (|p| - 1) ^ 2)))
        (cocompact ℝ) (𝓝 0) := by simpa only [pow_one, mul_zero, Function.comp_def] using hh
  apply squeeze_zero' (Eventually.of_forall (fun p => by positivity)) _ hlim
  filter_upwards [hn.eventually_ge_atTop 2] with p hp
  have he : Real.exp (-saddleDensityRate a * p ^ 2) ≤
      Real.exp (-saddleDensityRate a * (|p| - 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hc := saddleDensityRate_pos ha
    nlinarith [sq_abs p, abs_nonneg p]
  have hb := saddleCurveDensity_bound ha p
  have hw : 30 * (|p| + 2) + 2 * Real.pi ≤ (30 + Real.pi) * (|p| + 2) := by
    nlinarith [Real.pi_pos, abs_nonneg p]
  calc
    _ ≤ (saddleDensityAmplitude a * Real.exp (-saddleDensityRate a * (|p| - 1) ^ 2)) *
        ((30 + Real.pi) * (|p| + 2)) := by
      apply mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left he (saddleDensityAmplitude_pos a).le))
        hw (by positivity) (by positivity [saddleDensityAmplitude_pos a])
    _ = _ := by ring

/-- Far-height convergence is genuinely uniform over every horizontal line. -/
theorem actualSaddleCauchy_far_height {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ, 2 ≤ Q ∧ ∀ p : ℝ, Q ≤ |p| → ∀ z ∈ saddleOffContour a,
      (saddleContour a p).im = z.im → ‖actualSaddleCauchy a z‖ < ε := by
  have hh := (((saddleLocalDensityBound_weighted_tendsto ha).const_mul 30).add
    (saddleCurveDensity_pole_weight_tendsto ha)).add (saddleHorizontalTailBound_tendsto ha)
  have he : ∀ᶠ p : ℝ in cocompact ℝ,
      30 * saddleLocalDensityBound a p * (|p| + 2) +
      ‖saddleCurveDensity a p‖ * (30 * (|p| + 2) + 2 * Real.pi) + saddleHorizontalTailBound a p
        < ε := by
    convert! hh.eventually (gt_mem_nhds (by simpa only [mul_zero, add_zero] using hε)) using 1
    simp only [mul_assoc]
  obtain ⟨Q, hQ⟩ := (hasBasis_cobounded_norm.mem_iff.mp
    (show {p : ℝ | 30 * saddleLocalDensityBound a p * (|p| + 2) +
      ‖saddleCurveDensity a p‖ * (30 * (|p| + 2) + 2 * Real.pi) + saddleHorizontalTailBound a p
        < ε}
      ∈ cobounded ℝ by rwa [cobounded_eq_cocompact]))
  refine ⟨max 2 Q, le_max_left _ _, ?_⟩
  intro p hp z hz hheight
  apply (actualSaddleCauchy_horizontal_bound ha hz hheight (le_trans (le_max_left _ _)
    hp)).trans_lt
  apply hQ.2
  simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using le_trans (le_max_right _ _) hp

end WP.Analysis.PainleveKapaevSaddleActual
