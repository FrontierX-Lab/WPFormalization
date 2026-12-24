import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleCauchyAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! True sides of the SAME downward contour and its Cauchy boundary calculation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveKapaevSaddleActual
open Complex Set Filter Metric MeasureTheory Matrix
open PainleveSpectralActual PainleveKapaevActual
open scoped Topology NNReal Matrix.Norms.Elementwise

/-- The left side of the downward oriented graph (horizontally to its right). -/
def saddlePlusSide (a : ℝ) : Set ℂ :=
  {z | ∀ q : ℝ, (saddleContour a q).im = z.im → (saddleContour a q).re < z.re}

/-- The right side of the downward oriented graph. -/
def saddleMinusSide (a : ℝ) : Set ℂ :=
  {z | ∀ q : ℝ, (saddleContour a q).im = z.im → z.re < (saddleContour a q).re}

lemma saddlePlusSide_off (a : ℝ) : saddlePlusSide a ⊆ saddleOffContour a := by
  rintro z hz ⟨q, rfl⟩
  exact (lt_irrefl _ (hz q rfl))

lemma saddleMinusSide_off (a : ℝ) : saddleMinusSide a ⊆ saddleOffContour a := by
  rintro z hz ⟨q, rfl⟩
  exact (lt_irrefl _ (hz q rfl))

lemma saddlePlusSide_slit {a : ℝ} {z : ℂ} (hz : z ∈ saddlePlusSide a) (q : ℝ) :
    z - saddleContour a q ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases he : (saddleContour a q).im = z.im
  · exact Or.inl (by simpa only [sub_re] using sub_pos.mpr (hz q he))
  · exact Or.inr (by simpa only [sub_im, sub_ne_zero] using Ne.symm he)

lemma saddleMinusSide_slit {a : ℝ} {z : ℂ} (hz : z ∈ saddleMinusSide a) (q : ℝ) :
    saddleContour a q - z ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases he : (saddleContour a q).im = z.im
  · exact Or.inl (by simpa only [sub_re] using sub_pos.mpr (hz q he))
  · exact Or.inr (by simpa only [sub_im, sub_ne_zero] using he)

lemma saddlePlusSide_horizontal {a : ℝ} (ha : 0 < a) (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    saddleContour a q + (ε : ℂ) ∈ saddlePlusSide a := by
  intro t ht
  have he : t = q := (saddleContour_im_strictAnti ha).injective (by simpa using ht)
  subst t
  simpa only [add_re, ofReal_re] using lt_add_of_pos_right (saddleContour a q).re hε

lemma saddleMinusSide_horizontal {a : ℝ} (ha : 0 < a) (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    saddleContour a q - (ε : ℂ) ∈ saddleMinusSide a := by
  intro t ht
  have he : t = q := (saddleContour_im_strictAnti ha).injective (by simpa using ht)
  subst t
  simpa only [sub_re, ofReal_re] using sub_lt_self (saddleContour a q).re hε

/-- Finite arc Cauchy integral with constant density, on the actual curve. -/
def saddleLocalPole (a l u : ℝ) (z : ℂ) : ℂ :=
  ∫ q in l..u, saddleContourDeriv a q / (saddleContour a q - z)

lemma saddleLocalPole_integrable {a : ℝ} (_ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) (l u : ℝ) :
    IntervalIntegrable (fun q => saddleContourDeriv a q / (saddleContour a q - z)) volume l u := by
  apply ContinuousOn.intervalIntegrable (a := l) (b := u)
  exact (saddleContourDeriv_continuous a).continuousOn.div
    ((saddleContour_continuous a).sub continuous_const).continuousOn (fun q _ => by
      intro he
      exact hz ⟨q, sub_eq_zero.mp he⟩)

lemma saddleLocalPole_minus {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ saddleMinusSide a)
    (l u : ℝ) : saddleLocalPole a l u z =
      log (saddleContour a u - z) - log (saddleContour a l - z) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (saddleLocalPole_integrable ha (saddleMinusSide_off a hz) l u)
  intro q _
  exact ((saddleContour_hasDerivAt a q).sub_const z).clog_real (saddleMinusSide_slit hz q)

lemma saddleLocalPole_plus {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ saddlePlusSide a)
    (l u : ℝ) : saddleLocalPole a l u z =
      log (z - saddleContour a u) - log (z - saddleContour a l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (saddleLocalPole_integrable ha (saddlePlusSide_off a hz) l u)
  intro q _
  apply ((saddleContour_hasDerivAt a q).const_sub z).clog_real (saddlePlusSide_slit hz q)
    |>.congr_deriv
  rw [show z - saddleContour a q = -(saddleContour a q - z) by ring]
  simp only [neg_div_neg_eq]

lemma saddleArc_end_slit {a q l u : ℝ} (ha : 0 < a) (hl : l < q) (hu : q < u) :
    saddleContour a l - saddleContour a q ∈ slitPlane ∧
    saddleContour a u - saddleContour a q ∈ slitPlane ∧
    saddleContour a q - saddleContour a l ∈ slitPlane ∧
    saddleContour a q - saddleContour a u ∈ slitPlane := by
  have h1 := saddleContour_im_strictAnti ha hl
  have h2 := saddleContour_im_strictAnti ha hu
  refine ⟨mem_slitPlane_iff.mpr (Or.inr ?_), mem_slitPlane_iff.mpr (Or.inr ?_),
    mem_slitPlane_iff.mpr (Or.inr ?_), mem_slitPlane_iff.mpr (Or.inr ?_)⟩ <;>
    simp only [sub_im, sub_ne_zero] <;> linarith

/-- Full-side finite-arc limit, not a single normal sequence. -/
theorem saddleLocalPole_minus_tendsto {a q l u : ℝ} (ha : 0 < a) (hl : l < q) (hu : q < u) :
    Tendsto (saddleLocalPole a l u) (𝓝[saddleMinusSide a] saddleContour a q)
      (𝓝 (log (saddleContour a u - saddleContour a q) -
        log (saddleContour a l - saddleContour a q))) := by
  have hs := saddleArc_end_slit ha hl hu
  have hh := ((continuousAt_const.sub continuousAt_id).clog hs.2.1).sub
    ((continuousAt_const.sub continuousAt_id).clog hs.1)
  exact (hh.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        exact (saddleLocalPole_minus ha hz l u).symm)

theorem saddleLocalPole_plus_tendsto {a q l u : ℝ} (ha : 0 < a) (hl : l < q) (hu : q < u) :
    Tendsto (saddleLocalPole a l u) (𝓝[saddlePlusSide a] saddleContour a q)
      (𝓝 (log (saddleContour a q - saddleContour a u) -
        log (saddleContour a q - saddleContour a l))) := by
  have hs := saddleArc_end_slit ha hl hu
  have hh := ((continuousAt_id.sub continuousAt_const).clog hs.2.2.2).sub
    ((continuousAt_id.sub continuousAt_const).clog hs.2.2.1)
  exact (hh.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with z hz
        exact (saddleLocalPole_plus ha hz l u).symm)

lemma log_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) : log (-v) = log v - Real.pi * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hv, ofReal_sub]
  ring

lemma log_neg_of_im_neg {v : ℂ} (hv : v.im < 0) : log (-v) = log v + Real.pi * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hv, ofReal_add]
  ring

/-- Actual downward-arc residue sign: the plus trace minus the minus trace is +2πi. -/
theorem saddleLocalPole_trace_difference {a q l u : ℝ} (ha : 0 < a) (hl : l < q) (hu : q < u) :
    (log (saddleContour a q - saddleContour a u) -
      log (saddleContour a q - saddleContour a l)) -
    (log (saddleContour a u - saddleContour a q) -
      log (saddleContour a l - saddleContour a q)) = 2 * Real.pi * I := by
  have h1 : 0 < (saddleContour a l - saddleContour a q).im := by
    simpa only [sub_im] using sub_pos.mpr (saddleContour_im_strictAnti ha hl)
  have h2 : (saddleContour a u - saddleContour a q).im < 0 := by
    simpa only [sub_im] using sub_neg.mpr (saddleContour_im_strictAnti ha hu)
  rw [← neg_sub (saddleContour a u), ← neg_sub (saddleContour a l),
    log_neg_of_im_neg h2, log_neg_of_im_pos h1]
  ring

/-- The original analytic exponential density, without the curve derivative. -/
def saddleDensity (a : ℝ) (z : ℂ) : ℂ := exp (2 * kapaevG a z)

lemma saddleDensity_hasStrictDerivAt {a : ℝ} {z : ℂ} (hz : z + 2 * a ∈ slitPlane) :
    ∃ d : ℂ, HasStrictDerivAt (saddleDensity a) d z := by
  have hb := (hasStrictDerivAt_id z).add_const (2 * (a : ℂ))
  exact ⟨_, (((hb.cpow_const (c := (5 / 2 : ℂ)) hz).const_mul (4 / 5 : ℂ) |>.sub
    ((hb.cpow_const (c := (3 / 2 : ℂ)) hz).const_mul (4 * (a : ℂ)))).const_mul 2).cexp⟩

lemma saddleDensity_continuousAt_curve {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ContinuousAt (saddleDensity a) (saddleContour a q) := by
  obtain ⟨d, hd⟩ := saddleDensity_hasStrictDerivAt (a := a) (z := saddleContour a q)
    (mem_slitPlane_iff.mpr (Or.inl (by
      norm_num [Complex.add_re, Complex.mul_re]
      linarith [saddleContour_re_lower ha q])))
  exact hd.hasDerivAt.continuousAt

lemma saddleDensity_continuous_curve {a : ℝ} (ha : 0 < a) :
    Continuous (fun q => saddleDensity a (saddleContour a q)) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact (saddleDensity_continuousAt_curve ha q).comp (saddleContour_continuous a).continuousAt

lemma actualSaddleIntegrand_density (a q : ℝ) :
    actualSaddleIntegrand a q = saddleDensity a (saddleContour a q) * saddleContourDeriv a q := by
  unfold actualSaddleIntegrand saddleDensity
  rw [(saddleContour_hasDerivAt a q).deriv]

/-- The removable density difference; its diagonal value is harmless for integration. -/
def saddleRegularKernel (a : ℝ) (z : ℂ) (q : ℝ) : ℂ :=
  (saddleDensity a (saddleContour a q) - saddleDensity a z) /
    (saddleContour a q - z) * saddleContourDeriv a q

lemma saddleRegularKernel_measurable {a : ℝ} (ha : 0 < a) (z : ℂ) :
    AEStronglyMeasurable (saddleRegularKernel a z) := by
  exact (((saddleDensity_continuous_curve ha).measurable.sub_const _).div
    ((saddleContour_continuous a).measurable.sub_const z)).mul
      (saddleContourDeriv_continuous a).measurable |>.aestronglyMeasurable

lemma saddleRegularKernel_bound {a : ℝ} {K : ℝ≥0} {U : Set ℂ}
    (hK : LipschitzOnWith K (saddleDensity a) U) {z : ℂ} (hz : z ∈ U) {q : ℝ}
    (hq : saddleContour a q ∈ U) :
    ‖saddleRegularKernel a z q‖ ≤ (K : ℝ) * ‖saddleContourDeriv a q‖ := by
  rw [saddleRegularKernel, norm_mul, norm_div]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases he : saddleContour a q - z = 0
  · simp only [he, norm_zero, div_zero, NNReal.coe_nonneg]
  · apply (div_le_iff₀ (norm_pos_iff.mpr he)).mpr
    exact hK.norm_sub_le hq hz

lemma saddleRegularIntegral_continuousAt {a q l u : ℝ} (ha : 0 < a) {K : ℝ≥0}
    {U : Set ℂ} (hU : U ∈ 𝓝 (saddleContour a q)) (hK : LipschitzOnWith K (saddleDensity a) U)
    (hΓ : ∀ t ∈ uIcc l u, saddleContour a t ∈ U) :
    ContinuousAt (fun z => ∫ t in l..u, saddleRegularKernel a z t) (saddleContour a q) := by
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun t => (K : ℝ) * ‖saddleContourDeriv a t‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun z => (saddleRegularKernel_measurable ha z).restrict)
  · filter_upwards [hU] with z hz
    exact ae_of_all _ (fun t ht => saddleRegularKernel_bound hK hz (hΓ t (uIoc_subset_uIcc ht)))
  · exact ((saddleContourDeriv_continuous a).norm.const_mul (K : ℝ)).intervalIntegrable l u
  · filter_upwards [show ∀ᵐ t : ℝ, t ≠ q from volume.ae_ne q] with t ht
    intro _
    have hn : saddleContour a t - saddleContour a q ≠ 0 :=
      sub_ne_zero.mpr (fun he => ht ((saddleContour_injective ha) he))
    exact (((continuousAt_const.sub (saddleDensity_continuousAt_curve ha q)).div
      (continuousAt_const.sub continuousAt_id) hn).mul continuousAt_const)

/-- A genuine common arc and Lipschitz neighborhood, derived from the actual density. -/
lemma saddleDensity_local_data {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ (r : ℝ) (K : ℝ≥0) (U : Set ℂ), 0 < r ∧ U ∈ 𝓝 (saddleContour a q) ∧
      LipschitzOnWith K (saddleDensity a) U ∧
      ∀ t ∈ uIcc (q - r) (q + r), saddleContour a t ∈ U := by
  have hslit : saddleContour a q + 2 * a ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by
      norm_num [Complex.add_re, Complex.mul_re]
      linarith [saddleContour_re_lower ha q]))
  obtain ⟨d, hd⟩ := saddleDensity_hasStrictDerivAt hslit
  obtain ⟨K, U, hU, hK⟩ := hd.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp
    ((saddleContour_continuous a).continuousAt.preimage_mem_nhds hU)
  refine ⟨δ / 2, K, U, by positivity, hU, hK, ?_⟩
  intro t ht
  apply hδU
  rw [uIcc_of_le (by linarith : q - δ / 2 ≤ q + δ / 2)] at ht
  rw [mem_ball, Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith [ht.1, ht.2]

/-- The outside closed arc image stays a true positive distance from its interior point. -/
lemma saddleTail_distance_pos {a q l u : ℝ} (ha : 0 < a) (hl : l < q) (hu : q < u) :
    0 < infDist (saddleContour a q) (saddleContour a '' (Ioo l u)ᶜ) := by
  have hs : IsClosed (saddleContour a '' (Ioo l u)ᶜ) :=
    (saddleContour_isProperMap ha).isClosedMap _ isOpen_Ioo.isClosed_compl
  apply hs.notMem_iff_infDist_pos (by exact ⟨saddleContour a l, l, by simp, rfl⟩) |>.mp
  rintro ⟨t, ht, he⟩
  have heq := (saddleContour_injective ha) he
  subst t
  exact ht ⟨hl, hu⟩

/-- The original Cauchy integral on the complement of a finite parameter arc. -/
def saddleTailCauchy (a l u : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (Ioc l u)ᶜ, saddleKernel a z t

lemma saddleTailCauchy_continuousAt {a q l u : ℝ} (ha : 0 < a) (hl : l < q) (hu : q < u) :
    ContinuousAt (saddleTailCauchy a l u) (saddleContour a q) := by
  let z₀ := saddleContour a q
  let d := infDist z₀ (saddleContour a '' (Ioo l u)ᶜ)
  have hd : 0 < d := saddleTail_distance_pos ha hl hu
  have hden : ∀ t ∈ (Ioc l u)ᶜ, d ≤ ‖saddleContour a t - z₀‖ := by
    intro t ht
    have ht' : t ∈ (Ioo l u)ᶜ := fun hh => ht ⟨hh.1, hh.2.le⟩
    simpa only [d, dist_eq_norm, norm_sub_rev] using
      infDist_le_dist_of_mem (x := z₀) (show saddleContour a t ∈
        saddleContour a '' (Ioo l u)ᶜ from ⟨t, ht', rfl⟩)
  have hlocal : ∀ z ∈ ball z₀ (d / 2), ∀ t ∈ (Ioc l u)ᶜ,
      d / 2 ≤ ‖saddleContour a t - z‖ := by
    intro z hz t ht
    have ht1 := hden t ht
    have ht2 := norm_sub_le (saddleContour a t - z) (z₀ - z)
    have he : saddleContour a t - z - (z₀ - z) = saddleContour a t - z₀ := by ring
    rw [he] at ht2
    have hz' : ‖z₀ - z‖ < d / 2 := by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖actualSaddleIntegrand a t‖ / (d / 2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun z => (saddleKernel_measurable ha z).restrict)
  · filter_upwards [ball_mem_nhds z₀ (by positivity : (0 : ℝ) < d / 2)] with z hz
    apply (ae_restrict_iff' measurableSet_Ioc.compl).mpr
    exact ae_of_all _ (fun t ht => by
      rw [saddleKernel, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hlocal z hz t ht))
  · exact ((actualSaddleIntegrand_integrable ha).norm.div_const (d / 2)).integrableOn
  · apply (ae_restrict_iff' measurableSet_Ioc.compl).mpr
    refine ae_of_all _ (fun t ht => ?_)
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (norm_pos_iff.mp (lt_of_lt_of_le hd (hden t ht)))).tendsto

lemma saddleRegularKernel_intervalIntegrable {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) (l u : ℝ) :
    IntervalIntegrable (saddleRegularKernel a z) volume l u := by
  apply ContinuousOn.intervalIntegrable
  exact (((saddleDensity_continuous_curve ha).sub continuous_const).continuousOn.div
    ((saddleContour_continuous a).sub continuous_const).continuousOn (fun t _ => by
      intro he
      exact hz ⟨t, sub_eq_zero.mp he⟩)).mul (saddleContourDeriv_continuous a).continuousOn

lemma actualSaddleCauchy_local_decomposition {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ saddleOffContour a) {l u : ℝ} (hlu : l ≤ u) :
    actualSaddleCauchy a z = (∫ t in l..u, saddleRegularKernel a z t) +
      saddleDensity a z * saddleLocalPole a l u z + saddleTailCauchy a l u z := by
  have he : (fun t => saddleKernel a z t) = fun t =>
      saddleRegularKernel a z t + saddleDensity a z *
        (saddleContourDeriv a t / (saddleContour a t - z)) := by
    funext t
    have hn : saddleContour a t - z ≠ 0 := fun hh => hz ⟨t, sub_eq_zero.mp hh⟩
    rw [saddleKernel, saddleRegularKernel, actualSaddleIntegrand_density]
    field_simp
    ring
  have hs := integral_add_compl (s := Ioc l u) measurableSet_Ioc (saddleKernel_integrable ha hz)
  rw [← intervalIntegral.integral_of_le hlu] at hs
  have hloc : (∫ t in l..u, saddleKernel a z t) =
      (∫ t in l..u, saddleRegularKernel a z t) + saddleDensity a z * saddleLocalPole a l u z := by
    rw [he, intervalIntegral.integral_add (saddleRegularKernel_intervalIntegrable ha hz l u)
      ((saddleLocalPole_integrable ha hz l u).const_mul (saddleDensity a z)),
      intervalIntegral.integral_const_mul]
    rfl
  rw [hloc] at hs
  exact hs.symm

lemma saddlePlusSide_nhds_neBot {a : ℝ} (ha : 0 < a) (q : ℝ) :
    NeBot (𝓝[saddlePlusSide a] saddleContour a q) := by
  have ht : Tendsto (fun ε : ℝ => saddleContour a q + (ε : ℂ)) (𝓝[>] 0)
      (𝓝[saddlePlusSide a] saddleContour a q) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hz : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using tendsto_const_nhds.add hz
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact saddlePlusSide_horizontal ha q hε
  exact ht.neBot

lemma saddleMinusSide_nhds_neBot {a : ℝ} (ha : 0 < a) (q : ℝ) :
    NeBot (𝓝[saddleMinusSide a] saddleContour a q) := by
  have ht : Tendsto (fun ε : ℝ => saddleContour a q - (ε : ℂ)) (𝓝[>] 0)
      (𝓝[saddleMinusSide a] saddleContour a q) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hz : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [ofReal_zero] using
          (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [sub_zero] using tendsto_const_nhds.sub hz
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact saddleMinusSide_horizontal ha q hε
  exact ht.neBot

/-- Plemelj traces of the SAME original integral, at every actual point of Γ.
The limits are on the full sides and the residue sign follows the downward orientation. -/
theorem actualSaddleCauchy_boundary_traces {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ cm cp : ℂ,
      Tendsto (actualSaddleCauchy a) (𝓝[saddleMinusSide a] saddleContour a q) (𝓝 cm) ∧
      Tendsto (actualSaddleCauchy a) (𝓝[saddlePlusSide a] saddleContour a q) (𝓝 cp) ∧
      cp - cm = 2 * Real.pi * I * exp (2 * kapaevG a (saddleContour a q)) := by
  obtain ⟨r, K, U, hr, hU, hK, hΓ⟩ := saddleDensity_local_data ha q
  have hl : q - r < q := by linarith
  have hu : q < q + r := by linarith
  let Lm := log (saddleContour a (q + r) - saddleContour a q) -
    log (saddleContour a (q - r) - saddleContour a q)
  let Lp := log (saddleContour a q - saddleContour a (q + r)) -
    log (saddleContour a q - saddleContour a (q - r))
  let R := (∫ t in (q - r)..(q + r), saddleRegularKernel a (saddleContour a q) t) +
    saddleTailCauchy a (q - r) (q + r) (saddleContour a q)
  refine ⟨R + saddleDensity a (saddleContour a q) * Lm,
    R + saddleDensity a (saddleContour a q) * Lp, ?_, ?_, ?_⟩
  · have hlim := (((saddleRegularIntegral_continuousAt ha hU hK hΓ).tendsto.mono_left
        nhdsWithin_le_nhds).add
      (((saddleDensity_continuousAt_curve ha q).tendsto.mono_left nhdsWithin_le_nhds).mul
        (saddleLocalPole_minus_tendsto ha hl hu))).add
          ((saddleTailCauchy_continuousAt ha hl hu).tendsto.mono_left nhdsWithin_le_nhds)
    have he : R + saddleDensity a (saddleContour a q) * Lm =
        ((∫ t in (q - r)..(q + r), saddleRegularKernel a (saddleContour a q) t) +
          saddleDensity a (saddleContour a q) * Lm) +
          saddleTailCauchy a (q - r) (q + r) (saddleContour a q) := by dsimp [R]; ring
    rw [he]
    exact hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (actualSaddleCauchy_local_decomposition ha (saddleMinusSide_off a hz)
        (by linarith : q - r ≤ q + r)).symm)
  · have hlim := (((saddleRegularIntegral_continuousAt ha hU hK hΓ).tendsto.mono_left
        nhdsWithin_le_nhds).add
      (((saddleDensity_continuousAt_curve ha q).tendsto.mono_left nhdsWithin_le_nhds).mul
        (saddleLocalPole_plus_tendsto ha hl hu))).add
          ((saddleTailCauchy_continuousAt ha hl hu).tendsto.mono_left nhdsWithin_le_nhds)
    have he : R + saddleDensity a (saddleContour a q) * Lp =
        ((∫ t in (q - r)..(q + r), saddleRegularKernel a (saddleContour a q) t) +
          saddleDensity a (saddleContour a q) * Lp) +
          saddleTailCauchy a (q - r) (q + r) (saddleContour a q) := by dsimp [R]; ring
    rw [he]
    exact hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (actualSaddleCauchy_local_decomposition ha (saddlePlusSide_off a hz)
        (by linarith : q - r ≤ q + r)).symm)
  · have hd : Lp - Lm = 2 * Real.pi * I := saddleLocalPole_trace_difference ha hl hu
    calc
      _ = saddleDensity a (saddleContour a q) * (Lp - Lm) := by ring
      _ = _ := by rw [hd]; exact mul_comm _ _

/-- Genuine actual nilpotent model jump, with the original s/(4πi) and hence s/2. -/
theorem actualSaddleModel_boundary_jump {a : ℝ} (ha : 0 < a) (q : ℝ) (s : ℂ) :
    ∃ Pm Pp : Mat2,
      Tendsto (actualSaddleModel a s) (𝓝[saddleMinusSide a] saddleContour a q) (𝓝 Pm) ∧
      Tendsto (actualSaddleModel a s) (𝓝[saddlePlusSide a] saddleContour a q) (𝓝 Pp) ∧
      Pp = Pm * (1 + (s / 2 * exp (2 * kapaevG a (saddleContour a q))) • saddleModelMatrix a) := by
  obtain ⟨cm, cp, hmn, hpl, hc⟩ := actualSaddleCauchy_boundary_traces ha q
  let b := s / ((4 : ℂ) * (Real.pi : ℂ) * I)
  let d := exp (2 * kapaevG a (saddleContour a q))
  refine ⟨1 + (b * cm) • saddleModelMatrix a, 1 + (b * cp) • saddleModelMatrix a, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.add ((hmn.const_mul b).smul_const (saddleModelMatrix a))
  · exact tendsto_const_nhds.add ((hpl.const_mul b).smul_const (saddleModelMatrix a))
  · have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hb : b * cp = b * cm + s / 2 * d := by
      dsimp [b, d]
      have he : cp = cm + 2 * Real.pi * I * exp (2 * kapaevG a (saddleContour a q)) := by
        linear_combination hc
      rw [he]
      field_simp
      ring
    have hm : ((b * cm) • saddleModelMatrix a) *
        ((s / 2 * d) • saddleModelMatrix a) = 0 := by
      rw [smul_mul_assoc, mul_smul_comm, saddleModelMatrix_sq ha, smul_zero, smul_zero]
    rw [hb, add_smul]
    change 1 + ((b * cm) • saddleModelMatrix a + (s / 2 * d) • saddleModelMatrix a) =
      (1 + (b * cm) • saddleModelMatrix a) * (1 + (s / 2 * d) • saddleModelMatrix a)
    have hprod (N Q : Mat2) (hNQ : N * Q = 0) :
        (1 + N) * (1 + Q) = 1 + (N + Q) := by
      calc
        _ = 1 + N + Q + N * Q := by noncomm_ring
        _ = _ := by rw [hNQ]; abel
    exact (hprod _ _ hm).symm

/-- Every horizontal line meets the actual simple curve in exactly one point. -/
lemma saddleContour_height_surjective {a : ℝ} (ha : 0 < a) :
    Function.Surjective (fun q => (saddleContour a q).im) := by
  have hodd (q : ℝ) : (saddleContour a (-q)).im = -(saddleContour a q).im := by
    rw [saddleContour_conj]
    simp only [conj_im]
  have hbot := (saddleContour_im_tendsto ha).comp tendsto_neg_atBot_atTop
  simp only [Function.comp_def, hodd, neg_neg] at hbot
  have htop : Tendsto (fun q => (saddleContour a q).im) atTop atBot := by
    simpa only [Function.comp_def, neg_neg] using
      tendsto_neg_atTop_atBot.comp (saddleContour_im_tendsto ha)
  exact (continuous_im.comp (saddleContour_continuous a)).surjective' hbot htop

/-- The explicit true sides exhaust the entire off-curve domain and are disjoint. -/
lemma saddleSides_partition {a : ℝ} (ha : 0 < a) :
    saddlePlusSide a ∪ saddleMinusSide a = saddleOffContour a ∧
      Disjoint (saddlePlusSide a) (saddleMinusSide a) := by
  constructor
  · apply Subset.antisymm
    · exact union_subset (saddlePlusSide_off a) (saddleMinusSide_off a)
    · intro z hz
      obtain ⟨q, hq⟩ := saddleContour_height_surjective ha z.im
      have hn : (saddleContour a q).re ≠ z.re := by
        intro he
        exact hz ⟨q, Complex.ext he hq⟩
      rcases lt_or_gt_of_ne hn with hp | hm
      · left
        intro t ht
        have he := (saddleContour_im_strictAnti ha).injective (ht.trans hq.symm)
        simpa only [he] using hp
      · right
        intro t ht
        have he := (saddleContour_im_strictAnti ha).injective (ht.trans hq.symm)
        simpa only [he] using hm
  · apply disjoint_left.mpr
    intro z hp hm
    obtain ⟨q, hq⟩ := saddleContour_height_surjective ha z.im
    exact (not_lt_of_ge (hm q hq).le) (hp q hq)

/-- The graph sides used by the full trace filters are actual open domains. -/
lemma saddleSides_isOpen {a : ℝ} (ha : 0 < a) :
    IsOpen (saddlePlusSide a) ∧ IsOpen (saddleMinusSide a) := by
  let f : ℝ → ℝ := fun q => -(saddleContour a q).im
  have hmono : StrictMono f := fun x y hxy => neg_lt_neg (saddleContour_im_strictAnti ha hxy)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨q, hq⟩ := saddleContour_height_surjective ha (-y)
    exact ⟨q, by dsimp [f]; dsimp only at hq; rw [hq, neg_neg]⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective f hsurj
  let h : ℂ → ℝ := fun z => (saddleContour a (e.symm (-z.im))).re
  have hh : Continuous h := (continuous_re.comp (saddleContour_continuous a)).comp
    (e.symm.continuous.comp continuous_im.neg)
  have hi (z : ℂ) : (saddleContour a (e.symm (-z.im))).im = z.im := by
    have he := e.apply_symm_apply (-z.im)
    change -(saddleContour a (e.symm (-z.im))).im = -z.im at he
    linarith
  have heq (z : ℂ) (q : ℝ) (hq : (saddleContour a q).im = z.im) :
      q = e.symm (-z.im) := (saddleContour_im_strictAnti ha).injective (hq.trans (hi z).symm)
  have hp : saddlePlusSide a = {z : ℂ | h z < z.re} := by
    ext z
    exact ⟨fun hz => hz _ (hi z), fun hz q hq => by
      simpa only [Set.mem_ofPred_eq, h, heq z q hq] using hz⟩
  have hm : saddleMinusSide a = {z : ℂ | z.re < h z} := by
    ext z
    exact ⟨fun hz => hz _ (hi z), fun hz q hq => by
      simpa only [Set.mem_ofPred_eq, h, heq z q hq] using hz⟩
  rw [hp, hm]
  exact ⟨isOpen_lt hh continuous_re, isOpen_lt continuous_re hh⟩

end WP.Analysis.PainleveKapaevSaddleActual
