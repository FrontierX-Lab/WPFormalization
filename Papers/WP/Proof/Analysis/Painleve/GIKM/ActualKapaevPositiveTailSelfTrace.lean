import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTailDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedAnalyticCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.HalfRayBoundaryCauchy

/-! Physical Cauchy integrals and diagonal traces on the positive Airy segment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set PainleveCauchyActual PainleveKapaevActual
open scoped Topology NNReal

theorem norm_kapaevPositiveAiryTailHalfPhase_le_one {a ρ s : ℝ}
    (h : KapaevMixedContourScale a ρ) (hs : s ∈ Ioo 0 (3 - ρ)) :
    ‖kapaevPositiveAiryTailHalfPhase a ρ s‖ ≤ 1 := by
  rw [kapaevPositiveAiryTailHalfPhase, Complex.norm_exp, Real.exp_le_one_iff]
  have hr : 0 < a * (ρ + s) := mul_pos h.positiveScale (add_pos h.positiveRadius hs.1)
  have hEnd : a * (ρ + s) ≤ 3 * a := by
    rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs.2]) h.positiveScale.le
  exact (kapaevG_re_on_positiveAiryTail_le hr hEnd).trans (by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      h.positiveScale.le) (pow_nonneg (Real.sqrt_nonneg _) _))

private lemma positiveTailHalfPhase_memLp {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    MemLp (kapaevPositiveAiryTailHalfPhase a ρ) 2 (kapaevPositiveAiryTailMeasure ρ) := by
  have hM : Measurable (kapaevPositiveAiryTailHalfPhase a ρ) := by
    unfold kapaevPositiveAiryTailHalfPhase kapaevG kapaevPositiveAiryTailPoint
    fun_prop
  exact MemLp.of_bound hM.aestronglyMeasurable 1
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs =>
      norm_kapaevPositiveAiryTailHalfPhase_le_one h hs)

/-- Restore the physical half phase on the positive segment. -/
def kapaevPositiveTailPhysicalDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) : KapaevPositiveAiryTailL2 ρ :=
  mulContourDensity (q := 1) f ((positiveTailHalfPhase_memLp h).toLp _)
    (by
      filter_upwards [(positiveTailHalfPhase_memLp h).coeFn_toLp,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := 3 - ρ))]
        with s hp hs
      rw [hp, NNReal.coe_one]
      exact norm_kapaevPositiveAiryTailHalfPhase_le_one h hs)

theorem kapaevPositiveTailPhysicalDensity_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    (kapaevPositiveTailPhysicalDensity h f : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun s => f s * kapaevPositiveAiryTailHalfPhase a ρ s := by
  unfold kapaevPositiveTailPhysicalDensity
  filter_upwards [mulContourDensity_ae f _ _, (positiveTailHalfPhase_memLp h).coeFn_toLp]
    with s hf hp
  rw [hf, hp]

theorem norm_kapaevPositiveTailPhysicalDensity_le {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) : ‖kapaevPositiveTailPhysicalDensity h f‖ ≤ ‖f‖ := by
  unfold kapaevPositiveTailPhysicalDensity
  simpa only [NNReal.coe_one, one_mul] using norm_mulContourDensity_le (q := 1) f _ _

theorem kapaevPositiveTailPhysicalDensity_sub {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f g : KapaevPositiveAiryTailL2 ρ) :
    kapaevPositiveTailPhysicalDensity h (f - g) =
      kapaevPositiveTailPhysicalDensity h f - kapaevPositiveTailPhysicalDensity h g := by
  simp only [kapaevPositiveTailPhysicalDensity, mulContourDensity_sub]

private lemma integrable_positiveTailPhysicalDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    Integrable (kapaevPositiveTailPhysicalDensity h f : ℝ → ℂ)
      (kapaevPositiveAiryTailMeasure ρ) :=
  ((Lp.memLp f).integrable_mul (positiveTailHalfPhase_memLp h)).congr
    (kapaevPositiveTailPhysicalDensity_ae h f).symm

/-- Affine continuation in the units used for the oriented physical segment. -/
def kapaevPositiveTailAffinePoint (a ρ : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * ((ρ : ℂ) + z - 2)

/-- The positive Airy term with its exact physical tangent and phase. -/
def kapaevPositiveTailCauchy (a ρ : ℝ) (f : KapaevPositiveAiryTailL2 ρ) (z : ℂ) : ℂ :=
  cauchyFactor⁻¹ * offContourCauchyIntegral (kapaevPositiveAiryTailMeasure ρ)
    (kapaevPositiveAiryTailPoint a ρ)
    (fun s => (a : ℂ) * (kapaevPositiveAiryTailHalfPhase a ρ s * f s)) z

private lemma kapaevPositiveTailCauchy_affine_eq {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) (z : ℂ) :
    kapaevPositiveTailCauchy a ρ f (kapaevPositiveTailAffinePoint a ρ z) =
      ∫ s, (kapaevPositiveTailPhysicalDensity h f) s * (cauchyFactor * ((s : ℂ) - z))⁻¹
        ∂kapaevPositiveAiryTailMeasure ρ := by
  rw [kapaevPositiveTailCauchy, offContourCauchyIntegral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [kapaevPositiveTailPhysicalDensity_ae h f] with s hs
  rw [hs]
  have hD : kapaevPositiveAiryTailPoint a ρ s - kapaevPositiveTailAffinePoint a ρ z =
      (a : ℂ) * ((s : ℂ) - z) := by
    rw [kapaevPositiveAiryTailPoint_eq, kapaevPositiveTailAffinePoint]
    push_cast
    ring
  have ha : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.positiveScale.ne'
  rw [hD, div_eq_mul_inv, mul_inv, mul_inv]
  calc
    _ = ((a : ℂ) * (a : ℂ)⁻¹) *
        (f s * kapaevPositiveAiryTailHalfPhase a ρ s * (cauchyFactor⁻¹ * ((s : ℂ) - z)⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]

private lemma integral_extendPositiveTail_eq {ρ : ℝ} (p : KapaevPositiveAiryTailL2 ρ)
    (k : ℝ → ℂ) :
    (∫ s, extendRestrictedLine measurableSet_Ioo p s * k s) =
      ∫ s, p s * k s ∂kapaevPositiveAiryTailMeasure ρ := by
  change _ = ∫ s in Ioo (0 : ℝ) (3 - ρ), p s * k s
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [extendRestrictedLine_ae measurableSet_Ioo p] with s hs
  rw [hs]
  by_cases hm : s ∈ Ioo (0 : ℝ) (3 - ρ)
  · simp only [indicator_of_mem hm]
  · simp only [indicator_of_notMem hm, zero_mul]

private lemma positiveTailExtension_integrable {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    Integrable (extendRestrictedLine measurableSet_Ioo (kapaevPositiveTailPhysicalDensity h f) :
      ℝ → ℂ) :=
  ((integrable_indicator_iff measurableSet_Ioo).mpr
    (integrable_positiveTailPhysicalDensity h f)).congr (extendRestrictedLine_ae _ _).symm

/-- The upper normal approach converges in L² to the positive segment's upper trace. -/
theorem kapaevPositiveTailCauchy_upper_trace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    let S := Ioo 0 (3 - ρ)
    let p := kapaevPositiveTailPhysicalDensity h f
    let e := extendRestrictedLine measurableSet_Ioo p
    Tendsto (fun y => restrictLine S (upperCauchyAtHeight y e)) (𝓝[>] (0 : ℝ))
      (𝓝 (upperRestrictedLineCauchyProjection measurableSet_Ioo p)) ∧
    ∀ {y : ℝ}, 0 < y →
      (restrictLine S (upperCauchyAtHeight y e) : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
        fun x => kapaevPositiveTailCauchy a ρ f
          (kapaevPositiveTailAffinePoint a ρ ((x : ℂ) + (y : ℂ) * I)) := by
  let S := Ioo 0 (3 - ρ)
  let e := extendRestrictedLine measurableSet_Ioo (kapaevPositiveTailPhysicalDensity h f)
  refine ⟨(lipschitz_restrictLine S).continuous.continuousAt.tendsto.comp
    ((upperCauchyAtHeight_tendsto e).mono_left nhdsWithin_le_nhds), ?_⟩
  intro y hy
  filter_upwards [restrictLine_ae S (upperCauchyAtHeight y e), ae_mono Measure.restrict_le_self
    (upperCauchyAtHeight_ae_eq_integral_of_integrable e (positiveTailExtension_integrable h f) hy)]
    with x h₁ h₂
  exact h₁.trans (h₂.trans ((integral_extendPositiveTail_eq _ _).trans
    (kapaevPositiveTailCauchy_affine_eq h f ((x : ℂ) + (y : ℂ) * I)).symm))

/-- The lower normal approach converges in L² to the positive segment's lower trace. -/
theorem kapaevPositiveTailCauchy_lower_trace {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevPositiveAiryTailL2 ρ) :
    let S := Ioo 0 (3 - ρ)
    let p := kapaevPositiveTailPhysicalDensity h f
    let e := extendRestrictedLine measurableSet_Ioo p
    Tendsto (fun y => restrictLine S (lowerCauchyAtDepth y e)) (𝓝[>] (0 : ℝ))
      (𝓝 (lowerRestrictedLineCauchyProjection measurableSet_Ioo p)) ∧
    ∀ {y : ℝ}, 0 < y →
      (restrictLine S (lowerCauchyAtDepth y e) : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
        fun x => kapaevPositiveTailCauchy a ρ f
          (kapaevPositiveTailAffinePoint a ρ ((x : ℂ) - (y : ℂ) * I)) := by
  let S := Ioo 0 (3 - ρ)
  let e := extendRestrictedLine measurableSet_Ioo (kapaevPositiveTailPhysicalDensity h f)
  refine ⟨(lipschitz_restrictLine S).continuous.continuousAt.tendsto.comp
    ((lowerCauchyAtDepth_tendsto e).mono_left nhdsWithin_le_nhds), ?_⟩
  intro y hy
  filter_upwards [restrictLine_ae S (lowerCauchyAtDepth y e), ae_mono Measure.restrict_le_self
    (lowerCauchyAtDepth_ae_eq_integral_of_integrable e (positiveTailExtension_integrable h f) hy)]
    with x h₁ h₂
  exact h₁.trans (h₂.trans ((integral_extendPositiveTail_eq _ _).trans
    (kapaevPositiveTailCauchy_affine_eq h f ((x : ℂ) - (y : ℂ) * I)).symm))

end WP.Analysis.PainleveKapaevSaddleActual
