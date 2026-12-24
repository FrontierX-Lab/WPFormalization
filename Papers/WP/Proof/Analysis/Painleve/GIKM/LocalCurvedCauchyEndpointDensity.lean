import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCauchyEndpoint

/-! Local integrals with an analytic density have slower growth than a pole
at the first endpoint of an analytic contour segment. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

private theorem tendsto_mul_localCurvedAnalyticCauchy_of_log {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    {a b q ε : ℝ} {k c : ℂ} {r R : ℝ} (hab : a < b) (hq : q ∈ [[a, b]])
    (hArc : ∀ t ∈ [[a, b]], (t : ℂ) ∈ U) (hBall : ∀ t ∈ [[a, b]], φ (t : ℂ) ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hLog : Tendsto (fun z : ℂ => (z - (q : ℂ)) * localCurvedCauchyLog φ k a b ε z)
      (𝓝 (q : ℂ)) (𝓝 0)) :
    Tendsto (fun z : ℂ => (z - (q : ℂ)) * localCurvedAnalyticCauchy φ k a b ε f z)
      (𝓝 (q : ℂ)) (𝓝 0) := by
  have hqU := hArc q hq
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let σ (t : ℝ) := φ (t : ℂ)
  let w (t : ℝ) := deriv φ (t : ℂ)
  have hw : Integrable w μ :=
    (((hφ.analyticOnNhd hU).deriv.continuousOn).comp continuous_ofReal.continuousOn
      hArc).intervalIntegrable.1
  have hσ : ∀ᵐ t ∂μ, σ t ∈ ball c r := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))]
      with t ht
    exact hBall t (uIcc_of_le hab.le ▸ Ioc_subset_Icc_self ht)
  have hz := hBall q hq
  have hφa := hφ.analyticOnNhd hU (q : ℂ) hqU
  have hF : AnalyticAt ℂ (f ∘ φ) (q : ℂ) := (hf _ ((mem_ball.mp hz).trans hr)).comp hφa
  let D (z : ℂ) := ∫ t in a..b, w t * dslope f (σ t) (φ z)
  have hD : AnalyticAt ℂ D (q : ℂ) := by
    have hInner := localCauchyDividedDifference_differentiableOn
      (hφm.comp continuous_ofReal.measurable) hw hfm hr hf hσ
    simpa only [D, intervalIntegral.integral_of_le hab.le, Function.comp_def, μ] using
      ((hInner.analyticOnNhd isOpen_ball _ hz).comp hφa)
  have hId : Tendsto (fun z : ℂ => z) (𝓝 (q : ℂ)) (𝓝 (q : ℂ)) := tendsto_id
  have hZ : Tendsto (fun z : ℂ => z - (q : ℂ)) (𝓝 (q : ℂ)) (𝓝 0) := by
    simpa only [sub_self] using hId.sub_const (q : ℂ)
  have hMain := hF.continuousAt.tendsto.mul hLog
  have hRest := hZ.mul hD.continuousAt.tendsto
  rw [mul_zero] at hMain
  rw [zero_mul] at hRest
  have h := hMain.add hRest
  rw [add_zero] at h
  refine h.congr fun z => ?_
  simp only [localCurvedAnalyticCauchy, Function.comp_apply, D, w, σ, mul_add]
  ring

/-- Endpoint control including the holomorphic divided-difference term of the exact arc integral. -/
theorem tendsto_mul_localCurvedAnalyticCauchy_start {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    {a b ε : ℝ} {k c : ℂ} {r R : ℝ} (hab : a < b) (hε : ε ≠ 0)
    (hArc : ∀ t ∈ [[a, b]], (t : ℂ) ∈ U) (hBall : ∀ t ∈ [[a, b]], φ (t : ℂ) ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hA : dslope φ (a : ℂ) (a : ℂ) / k ≠ 0)
    (hB : dslope φ (b : ℂ) (a : ℂ) / k ≠ 0) :
    Tendsto (fun z : ℂ => (z - (a : ℂ)) * localCurvedAnalyticCauchy φ k a b ε f z)
      (𝓝 (a : ℂ)) (𝓝 0) :=
  tendsto_mul_localCurvedAnalyticCauchy_of_log hU hφ hφm hab left_mem_uIcc hArc hBall hr hfm hf
    (tendsto_mul_localCurvedCauchyLog_start hU hφ (hArc a left_mem_uIcc)
      (hArc b right_mem_uIcc) hab.ne hε hA hB)

/-- Endpoint control for the same exact oriented integral at its last endpoint. -/
theorem tendsto_mul_localCurvedAnalyticCauchy_end {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    {a b ε : ℝ} {k c : ℂ} {r R : ℝ} (hab : a < b) (hε : ε ≠ 0)
    (hArc : ∀ t ∈ [[a, b]], (t : ℂ) ∈ U) (hBall : ∀ t ∈ [[a, b]], φ (t : ℂ) ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hA : dslope φ (a : ℂ) (b : ℂ) / k ≠ 0)
    (hB : dslope φ (b : ℂ) (b : ℂ) / k ≠ 0) :
    Tendsto (fun z : ℂ => (z - (b : ℂ)) * localCurvedAnalyticCauchy φ k a b ε f z)
      (𝓝 (b : ℂ)) (𝓝 0) :=
  tendsto_mul_localCurvedAnalyticCauchy_of_log hU hφ hφm hab right_mem_uIcc hArc hBall hr hfm hf
    (tendsto_mul_localCurvedCauchyLog_end hU hφ (hArc a left_mem_uIcc) (hArc b right_mem_uIcc)
      hab.ne hε hA hB)

/-- On either original side the endpoint estimate is for the literal oriented contour integral. -/
theorem tendsto_mul_localCurvedActualCauchy_start {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    {a b ε : ℝ} {k c : ℂ} {r R : ℝ} (hab : a < b) (hε : ε ≠ 0)
    (hArc : ∀ t ∈ [[a, b]], (t : ℂ) ∈ U) (hBall : ∀ t ∈ [[a, b]], φ (t : ℂ) ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hA : dslope φ (a : ℂ) (a : ℂ) / k ≠ 0)
    (hB : dslope φ (b : ℂ) (a : ℂ) / k ≠ 0)
    (hNear : ∀ᶠ z in 𝓝 (a : ℂ),
      ∀ t ∈ [[a, b]], dslope φ z (t : ℂ) / k ∈ slitPlane) :
    Tendsto (fun z : ℂ => (z - (a : ℂ)) * ∫ t in a..b,
        deriv φ (t : ℂ) * f (φ (t : ℂ)) / (φ (t : ℂ) - φ z))
      (𝓝[{z | 0 < ε * z.im}] (a : ℂ)) (𝓝 0) := by
  have hZ : ∀ᶠ z in 𝓝 (a : ℂ), φ z ∈ ball c r :=
    (hφ.differentiableAt (hU.mem_nhds (hArc a left_mem_uIcc))).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (hBall a left_mem_uIcc))
  have h := (tendsto_mul_localCurvedAnalyticCauchy_start hU hφ hφm hab hε hArc hBall hr
    hfm hf hA hB).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 < ε * z.im}))
  apply h.congr'
  filter_upwards [(hNear.and hZ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hs
  rw [localCurvedAnalyticCauchy_eq_integral hU hφ hφm hArc hab hs hz.1 hBall hz.2 hr hfm hf]

/-- The literal integral with analytic arc density has slower-than-pole growth at either
endpoint when approaching through its nonreal parameter values. -/
theorem tendsto_mul_localCurvedActualCauchy_endpoint {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    {a b q : ℝ} {k c : ℂ} {r R : ℝ} (hab : a < b) (hq : q = a ∨ q = b)
    (hArc : ∀ t ∈ [[a, b]], (t : ℂ) ∈ U) (hBall : ∀ t ∈ [[a, b]], φ (t : ℂ) ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hA : dslope φ (a : ℂ) (q : ℂ) / k ≠ 0)
    (hB : dslope φ (b : ℂ) (q : ℂ) / k ≠ 0)
    (hNear : ∀ᶠ z in 𝓝 (q : ℂ),
      ∀ t ∈ [[a, b]], dslope φ z (t : ℂ) / k ∈ slitPlane) :
    Tendsto (fun z : ℂ => (z - (q : ℂ)) * ∫ t in a..b,
        deriv φ (t : ℂ) * f (φ (t : ℂ)) / (φ (t : ℂ) - φ z))
      (𝓝[{z : ℂ | z.im ≠ 0}] (q : ℂ)) (𝓝 0) := by
  let T (z : ℂ) := (z - (q : ℂ)) * ∫ t in a..b,
      deriv φ (t : ℂ) * f (φ (t : ℂ)) / (φ (t : ℂ) - φ z)
  have hqI : q ∈ [[a, b]] := by
    rcases hq with rfl | rfl
    · exact left_mem_uIcc
    · exact right_mem_uIcc
  have hLimit (ε : ℝ) (hε : ε ≠ 0) :
      Tendsto T (𝓝[{z : ℂ | 0 < ε * z.im}] (q : ℂ)) (𝓝 0) := by
    have hZ : ∀ᶠ z in 𝓝 (q : ℂ), φ z ∈ ball c r :=
      (hφ.differentiableAt (hU.mem_nhds (hArc q hqI))).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (hBall q hqI))
    have hLog : Tendsto (fun z : ℂ => (z - (q : ℂ)) * localCurvedCauchyLog φ k a b ε z)
        (𝓝 (q : ℂ)) (𝓝 0) := by
      rcases hq with he | he
      · subst q
        exact tendsto_mul_localCurvedCauchyLog_start hU hφ (hArc a left_mem_uIcc)
          (hArc b right_mem_uIcc) hab.ne hε hA hB
      · subst q
        exact tendsto_mul_localCurvedCauchyLog_end hU hφ (hArc a left_mem_uIcc)
          (hArc b right_mem_uIcc) hab.ne hε hA hB
    have h := (tendsto_mul_localCurvedAnalyticCauchy_of_log hU hφ hφm hab hqI hArc hBall
      hr hfm hf hLog).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 < ε * z.im}))
    apply h.congr'
    filter_upwards [(hNear.and hZ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hs
    rw [localCurvedAnalyticCauchy_eq_integral hU hφ hφm hArc hab hs hz.1 hBall hz.2 hr hfm hf]
  have hSets : {z : ℂ | z.im ≠ 0} = {z : ℂ | 0 < (-1 : ℝ) * z.im} ∪
      {z : ℂ | 0 < (1 : ℝ) * z.im} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, neg_mul, one_mul, neg_pos]
    exact ne_iff_lt_or_gt
  rw [hSets, nhdsWithin_union, tendsto_sup]
  exact ⟨hLimit (-1) (by norm_num), hLimit 1 one_ne_zero⟩

end WP.Analysis
