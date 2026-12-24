import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheeger

/-! Normal slice estimates for the intrinsic metric slope and the relative
relaxed perimeter of an interval jump. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace WP.Spectral.RelativeGeodesic

open WP.Analysis.MetricRelaxation

private theorem normal_localSlope_le {X : Type*} [MetricSpace X]
    (f : X → ℝ) {γ : ℝ → X} {K : ℝ≥0} (hK : 0 < K)
    (hγ : LipschitzWith K γ) (t : ℝ) :
    localSlope (f ∘ γ) t ≤ (K : ℝ≥0∞) * localSlope f (γ t) := by
  let : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, zero_lt_one⟩⟩
  have hKR : (0 : ℝ) < K := NNReal.coe_pos.mpr hK
  unfold localSlope
  rw [ENNReal.mul_iInf (by simp)]
  refine le_iInf fun r => (iInf_le _ ⟨r.val / K, div_pos r.property hKR⟩).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  by_cases hs : γ s.val = γ t
  · simp [hs]
  have hd0 : 0 < dist (γ s.val) (γ t) := dist_pos.2 hs
  have hd : dist (γ s.val) (γ t) ≤ (K : ℝ) * dist s.val t := hγ.dist_le_mul _ _
  have hltr : dist (γ s.val) (γ t) < r.val := by
    calc
      _ ≤ (K : ℝ) * dist s.val t := hd
      _ < (K : ℝ) * (r.val / K) := mul_lt_mul_of_pos_left s.property.2 hKR
      _ = _ := by field_simp
  refine le_trans ?_ (le_iSup_of_le ⟨γ s.val, hs, hltr⟩ le_rfl)
  have hden : 0 < dist s.val t := dist_pos.2 s.property.1
  have hratio : |f (γ s.val) - f (γ t)| / dist s.val t ≤
      (K : ℝ) * (|f (γ s.val) - f (γ t)| / dist (γ s.val) (γ t)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hden hd0]
    calc
      _ ≤ |f (γ s.val) - f (γ t)| * ((K : ℝ) * dist s.val t) :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = _ := by ring
  exact (ENNReal.ofReal_le_ofReal hratio).trans_eq
    (by rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal])

private theorem ofReal_abs_deriv_le_localSlope {u : ℝ → ℝ} {t D : ℝ}
    (h : HasDerivAt u D t) : ENNReal.ofReal |D| ≤ localSlope u t := by
  have hdir : Tendsto (fun s : ℝ => ENNReal.ofReal |slope u t s|)
      (𝓝[≠] t) (𝓝 (ENNReal.ofReal |D|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp h))
  unfold localSlope
  refine le_iInf fun r => le_of_tendsto hdir ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t r.property)] with s hs hdist
  refine le_iSup_of_le ⟨s, hs, hdist⟩ ?_
  change ENNReal.ofReal |slope u t s| ≤ ENNReal.ofReal (|u s - u t| / dist s t)
  rw [slope_def_field, abs_div, Real.dist_eq]

/-- Normal derivatives on a metric chart are bounded by its Lipschitz speed times
the metric slope, with the exact unit-speed factor when K = 1. -/
theorem abs_normal_deriv_le_metric_slope {X : Type*} [MetricSpace X]
    (f : X → ℝ) {γ : ℝ → X} {K : ℝ≥0} (hK : 0 < K) (hγ : LipschitzWith K γ)
    {t D : ℝ} (h : HasDerivAt (f ∘ γ) D t) :
    ENNReal.ofReal |D| ≤ (K : ℝ≥0∞) * localSlope f (γ t) :=
  (ofReal_abs_deriv_le_localSlope h).trans (normal_localSlope_le f hK hγ t)


/-- Integrated normal flux of a Lipschitz test function along a metric slice. -/
theorem abs_normal_endpoint_diff_le_slope_integral {X : Type*} [MetricSpace X]
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {γ : ℝ → X} {K : ℝ≥0} (hK : 0 < K) (hγ : LipschitzWith K γ)
    {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal |f (γ b) - f (γ a)| ≤
      (K : ℝ≥0∞) * (∫⁻ t in Ioc a b, localSlope f (γ t)) := by
  let u := f ∘ γ
  have hLip : LipschitzWith (L * K) u := hf.comp hγ
  have hAC : AbsolutelyContinuousOnInterval u a b :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  calc
    ENNReal.ofReal |f (γ b) - f (γ a)| =
        ENNReal.ofReal |∫ t in a..b, deriv u t| := by
      rw [hAC.integral_deriv_eq_sub]
      rfl
    _ ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal |deriv u t| := by
      rw [intervalIntegral.integral_of_le hab, ← Real.enorm_eq_ofReal_abs]
      simp_rw [← Real.enorm_eq_ofReal_abs]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t in Ioc a b, (K : ℝ≥0∞) * localSlope f (γ t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hLip.ae_differentiableAt_real] with t ht
      exact abs_normal_deriv_le_metric_slope f hK hγ ht.hasDerivAt
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

end WP.Spectral.RelativeGeodesic

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace WP.Spectral.RelativeGeodesic

open WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger

private theorem exists_point_of_lintegral_lt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ≥0∞) {A : Set X} (hA : MeasurableSet A)
    {r : ℝ≥0∞} (h : (∫⁻ x, g x ∂μ) < r * μ A) :
    ∃ x ∈ A, g x < r := by
  by_contra! hnone
  have haux : (∫⁻ x, A.indicator (fun _ => r) x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ A
    · simpa [hx] using hnone x hx
    · simp [hx]
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ] at haux
  exact h.not_ge haux

private theorem interval_measure_ne_top (a b : ℝ) (A : Set ℝ) :
    volume.restrict (Icc a b) A ≠ ⊤ := by
  have hfin : volume.restrict (Icc a b) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin (measure_mono (subset_univ A))

/-- On a bounded interval, a unit jump at an interior point costs at least one
unit of relative relaxed perimeter. -/
theorem relative_interval_jump_perimeter_ge_one {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    let μ := volume.restrict (Icc a b)
    1 ≤ perimeter μ (Ioi c) measurableSet_Ioi (interval_measure_ne_top a b (Ioi c)) := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (interval_measure_ne_top a b univ)⟩
  change 1 ≤ perimeter μ (Ioi c) measurableSet_Ioi (measure_ne_top μ _)
  unfold perimeter totalVariation
  refine le_iInf fun seq => le_iInf fun hconv => ?_
  let step : ℝ → ℝ := (Ioi c).indicator (fun _ => 1)
  let err (n : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal |(seq n).val x - step x|
  have hL1 : Tendsto (fun n => ∫⁻ x, err n x ∂μ) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hconv
    have heq (n : ℕ) :
        eLpNorm (⇑(seq n).toL1 - ⇑(indicatorConstLp 1 measurableSet_Ioi
          (measure_ne_top μ (Ioi c)) (1 : ℝ))) 1 μ = ∫⁻ x, err n x ∂μ := by
      have hseqMem := (seq n).property.2.2
      have hstepMeas : AEStronglyMeasurable step μ :=
        (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
      have he :
          (⇑(seq n).toL1 - ⇑(indicatorConstLp 1 measurableSet_Ioi
            (measure_ne_top μ (Ioi c)) (1 : ℝ))) =ᵐ[μ] (seq n).val - step :=
        hseqMem.coeFn_toLp.sub indicatorConstLp_coeFn
      rw [eLpNorm_congr_ae he, eLpNorm_one_eq_lintegral_enorm
        (hseqMem.aestronglyMeasurable.sub hstepMeas)]
      simp only [Pi.sub_apply, Real.enorm_eq_ofReal_abs, err]
    simpa only [heq] using h
  have hleftSub : Ioo a c ⊆ Icc a b := fun _ hx => ⟨hx.1.le, hx.2.le.trans hcb.le⟩
  have hrightSub : Ioo c b ⊆ Icc a b := fun _ hx => ⟨hac.le.trans hx.1.le, hx.2.le⟩
  have hleft : 0 < μ (Ioo a c) := by
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hleftSub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)
  have hright : 0 < μ (Ioo c b) := by
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hrightSub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)
  let B := liminf (fun n => compactLipschitzVariation μ (seq n)) atTop
  have hevent {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ENNReal.ofReal (1 - 2 * ε) ≤ compactLipschitzVariation μ (seq n) := by
    have hεENN := ENNReal.ofReal_pos.mpr hε
    have hprodL : 0 < ENNReal.ofReal ε * μ (Ioo a c) :=
      bot_lt_iff_ne_bot.mpr (mul_ne_zero hεENN.ne' hleft.ne')
    have hprodR : 0 < ENNReal.ofReal ε * μ (Ioo c b) :=
      bot_lt_iff_ne_bot.mpr (mul_ne_zero hεENN.ne' hright.ne')
    have hsmallL := (tendsto_order.1 hL1).2 _ hprodL
    have hsmallR := (tendsto_order.1 hL1).2 _ hprodR
    filter_upwards [hsmallL, hsmallR] with n hL hR
    obtain ⟨s, hs, hsErr⟩ := exists_point_of_lintegral_lt μ (err n) measurableSet_Ioo hL
    obtain ⟨t, ht, htErr⟩ := exists_point_of_lintegral_lt μ (err n) measurableSet_Ioo hR
    have hsStep : step s = 0 :=
      indicator_of_notMem (show s ∉ Ioi c from not_lt.mpr hs.2.le) _
    have htStep : step t = 1 :=
      indicator_of_mem (show t ∈ Ioi c from ht.1) _
    have hsAbs : |(seq n).val s| < ε := by
      simpa only [err, hsStep, sub_zero] using (ENNReal.ofReal_lt_ofReal_iff hε).mp hsErr
    have htAbs : |(seq n).val t - 1| < ε := by
      simpa only [err, htStep] using (ENNReal.ofReal_lt_ofReal_iff hε).mp htErr
    have hdiff : 1 - 2 * ε ≤ (seq n).val t - (seq n).val s := by
      linarith only [(abs_lt.mp hsAbs).2, (abs_lt.mp htAbs).1]
    have hst : s ≤ t := hs.2.le.trans ht.1.le
    obtain ⟨L, hLips⟩ := (seq n).property.2.1
    have hsub : Ioc s t ⊆ Icc a b :=
      fun _ hx => ⟨hs.1.le.trans hx.1.le, hx.2.trans ht.2.le⟩
    have hflux := abs_normal_endpoint_diff_le_slope_integral hLips
      (γ := id) (K := 1) zero_lt_one LipschitzWith.id hst
    calc
      _ ≤ ENNReal.ofReal |(seq n).val t - (seq n).val s| :=
        ENNReal.ofReal_le_ofReal (hdiff.trans (le_abs_self _))
      _ ≤ ∫⁻ x in Ioc s t, localSlope (seq n).val x := by simpa using hflux
      _ ≤ _ := lintegral_mono_set hsub
  change 1 ≤ B
  by_contra! hB
  have hBtop : B ≠ ⊤ := ne_of_lt (hB.trans ENNReal.one_lt_top)
  have hBr : B.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hBtop ENNReal.one_ne_top).mpr hB
  let ε : ℝ := (1 - B.toReal) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hliminf : ENNReal.ofReal (1 - 2 * ε) ≤ B :=
    le_liminf_of_le (by isBoundedDefault) (hevent hε)
  have hdiff : B < ENNReal.ofReal (1 - 2 * ε) := by
    rw [← ENNReal.ofReal_toReal hBtop]
    have hB₀ : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hpos : 0 < 1 - 2 * ε := by dsimp [ε]; linarith only [hB₀]
    apply (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
    dsimp [ε]
    linarith
  exact hdiff.not_ge hliminf

end WP.Spectral.RelativeGeodesic
