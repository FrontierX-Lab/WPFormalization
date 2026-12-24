import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCorrection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveTailSelfTrace

/-! Analytic reconstruction and the oriented coefficient including the finite positive segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual
open scoped Topology

private def positiveTailOrientedDensity (a ρ : ℝ) (f : KapaevPositiveAiryTailL2 ρ) (s : ℝ) : ℂ :=
  (a : ℂ) * (kapaevPositiveAiryTailHalfPhase a ρ s * f s)

private lemma continuous_kapaevPositiveAiryTailPoint (a ρ : ℝ) :
    Continuous (kapaevPositiveAiryTailPoint a ρ) := by
  unfold kapaevPositiveAiryTailPoint
  fun_prop

theorem integrable_positiveTailOrientedDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    Integrable (positiveTailOrientedDensity a ρ f) (kapaevPositiveAiryTailMeasure ρ) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hP : Measurable (kapaevPositiveAiryTailHalfPhase a ρ) := by
    unfold kapaevPositiveAiryTailHalfPhase kapaevG
    have := (continuous_kapaevPositiveAiryTailPoint a ρ).measurable
    fun_prop
  have hM : Measurable (positiveTailOrientedDensity a ρ f) :=
    measurable_const.mul (hP.mul hf)
  refine (((Lp.memLp f).integrable (by norm_num)).norm.const_mul a).mono'
    hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := 0) (b := 3 - ρ))] with s hs
  unfold positiveTailOrientedDensity
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h.positiveScale]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (norm_kapaevPositiveAiryTailHalfPhase_le_one h hs))
    h.positiveScale.le

/-- The finite positive component including both junction endpoints. -/
def kapaevClosedPositiveTail (a ρ : ℝ) : Set ℂ :=
  kapaevPositiveAiryTailPoint a ρ '' Icc 0 (3 - ρ)

theorem isCompact_kapaevClosedPositiveTail (a ρ : ℝ) : IsCompact (kapaevClosedPositiveTail a ρ) :=
  isCompact_Icc.image (continuous_kapaevPositiveAiryTailPoint a ρ)

/-- The original straight contour with the finite positive component attached. -/
def kapaevFiveComponentContour (a ρ : ℝ) : Set ℂ :=
  kapaevMixedContour a ρ ∪ kapaevClosedPositiveTail a ρ

theorem isClosed_kapaevFiveComponentContour (a ρ : ℝ) :
    IsClosed (kapaevFiveComponentContour a ρ) :=
  (kapaevMixedContour_isClosed a ρ).union (isCompact_kapaevClosedPositiveTail a ρ).isClosed

/-- The analytic Cauchy reconstruction on the full original contour. -/
def kapaevFiveComponentCauchy (a ρ : ℝ) (f : KapaevFiveComponentDensity ρ) (z : ℂ) : ℂ :=
  kapaevMixedPhysicalCauchy a ρ f.1 z + kapaevPositiveTailCauchy a ρ f.2 z

theorem kapaevPositiveTailCauchy_analytic {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    AnalyticOnNhd ℂ (kapaevPositiveTailCauchy a ρ f) (kapaevClosedPositiveTail a ρ)ᶜ := by
  have hA := offContourCauchyIntegral_analytic
    (continuous_kapaevPositiveAiryTailPoint a ρ).measurable (integrable_positiveTailOrientedDensity h f)
    (isCompact_kapaevClosedPositiveTail a ρ).isClosed
    ((ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := 3 - ρ))).mono
      fun s hs => ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  intro z hz
  exact analyticAt_const.mul (hA z hz)

theorem kapaevFiveComponentCauchy_analytic {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentDensity ρ) :
    AnalyticOnNhd ℂ (kapaevFiveComponentCauchy a ρ f) (kapaevFiveComponentContour a ρ)ᶜ := by
  intro z hz
  exact (kapaevMixedPhysicalCauchy_analytic h f.1 z (fun hz₀ => hz (Or.inl hz₀))).add
    (kapaevPositiveTailCauchy_analytic h f.2 z (fun hz₀ => hz (Or.inr hz₀)))

private lemma norm_kapaevPositiveAiryTailPoint_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    {s : ℝ} (hs : s ∈ Icc 0 (3 - ρ)) : ‖kapaevPositiveAiryTailPoint a ρ s‖ ≤ 2 * a := by
  have hA := h.positiveScale
  have hL := mul_nonneg hA.le (add_nonneg h.positiveRadius.le hs.1)
  have hU : a * (ρ + s) ≤ a * 3 :=
    mul_le_mul_of_nonneg_left (by linarith only [hs.2]) hA.le
  rw [kapaevPositiveAiryTailPoint, norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hL], by linarith only [hU, hA]⟩

/-- The contribution of the positive segment to the original first Laurent coefficient. -/
def kapaevPositiveTailCauchyCoefficient (a ρ : ℝ) (f : KapaevPositiveAiryTailL2 ρ) : ℂ :=
  -cauchyFactor⁻¹ * ∫ s, positiveTailOrientedDensity a ρ f s ∂kapaevPositiveAiryTailMeasure ρ

theorem tendsto_kapaevPositiveTailCauchy_coefficient {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) {L : Filter ℂ} [L.IsCountablyGenerated]
    (hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop) :
    Tendsto (fun z => z * kapaevPositiveTailCauchy a ρ f z) L
      (𝓝 (kapaevPositiveTailCauchyCoefficient a ρ f)) := by
  have hLarge := hInf.eventually_ge_atTop (4 * a)
  have hS : ∀ᶠ z in L, ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      (1 / 2 : ℝ) * ‖z‖ ≤ ‖kapaevPositiveAiryTailPoint a ρ s - z‖ := by
    filter_upwards [hLarge] with z hz
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioo (a := 0) (b := 3 - ρ))] with s hs
    have hB := norm_kapaevPositiveAiryTailPoint_le h (Ioo_subset_Icc_self hs)
    have hD := norm_sub_norm_le z (kapaevPositiveAiryTailPoint a ρ s)
    rw [norm_sub_rev] at hD
    linarith only [hB, hD, hz]
  have hP := (tendsto_mul_offContourCauchyIntegral (continuous_kapaevPositiveAiryTailPoint a ρ).measurable
    (integrable_positiveTailOrientedDensity h f) hInf (by norm_num : 0 < (1 / 2 : ℝ)) hS).const_mul
      cauchyFactor⁻¹
  have hC : cauchyFactor⁻¹ * (-∫ s, positiveTailOrientedDensity a ρ f s
      ∂kapaevPositiveAiryTailMeasure ρ) = kapaevPositiveTailCauchyCoefficient a ρ f := by
    rw [kapaevPositiveTailCauchyCoefficient, mul_neg, neg_mul]
  rw [hC] at hP
  apply hP.congr
  intro z
  unfold kapaevPositiveTailCauchy positiveTailOrientedDensity
  ring

/-- All five oriented masses give the first coefficient at the original negative end. -/
theorem tendsto_kapaevFiveComponentCauchy_coefficient_near_negative {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentDensity ρ)
    {L : Filter ℂ} [L.IsCountablyGenerated] (hInf : Tendsto (fun z : ℂ => ‖z‖) L atTop)
    (hNear : ∀ᶠ z in L, ‖z - (-(‖z‖ : ℂ))‖ ≤ ‖z‖ / 8) :
    Tendsto (fun z => z * kapaevFiveComponentCauchy a ρ f z) L
      (𝓝 (kapaevMixedPhysicalCauchyCoefficient a ρ f.1 +
        kapaevPositiveTailCauchyCoefficient a ρ f.2)) := by
  have hm := tendsto_kapaevMixedPhysicalCauchy_coefficient_near_negative h f.1 hInf hNear
  have hp := tendsto_kapaevPositiveTailCauchy_coefficient h f.2 hInf
  simpa only [kapaevFiveComponentCauchy, mul_add] using hm.add hp

end WP.Analysis.PainleveKapaevSaddleActual
