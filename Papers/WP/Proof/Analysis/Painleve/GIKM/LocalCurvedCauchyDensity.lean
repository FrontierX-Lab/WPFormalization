import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCurvedCauchyLog

/-! Exact holomorphic side extensions for an analytic density on an analytic arc. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Metric MeasureTheory Set
open scoped Topology Interval

/-- The actual weighted arc Cauchy sides, including the holomorphic divided difference. -/
def localCurvedAnalyticCauchy (φ : ℂ → ℂ) (k : ℂ) (a b ε : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (φ z) * localCurvedCauchyLog φ k a b ε z +
    ∫ s in a..b, deriv φ (s : ℂ) * dslope f (φ (s : ℂ)) (φ z)

private lemma intervalIntegrable_arc_deriv {φ : ℂ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hArc : ∀ s ∈ [[a, b]], (s : ℂ) ∈ U) :
    IntervalIntegrable (fun s : ℝ => deriv φ (s : ℂ)) volume a b := by
  exact (((hφ.analyticOnNhd hU).deriv.continuousOn).comp continuous_ofReal.continuousOn
    hArc).intervalIntegrable

private lemma ae_arcPoint_mem_ball {φ : ℂ → ℂ} {a b : ℝ} {c : ℂ} {r : ℝ}
    (hArc : ∀ s ∈ [[a, b]], φ (s : ℂ) ∈ ball c r) (hab : a ≤ b) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc a b)), φ ((s : ℝ) : ℂ) ∈ ball c r := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := a) (b := b))] with s hs
  exact hArc s (uIcc_of_le hab ▸ Ioc_subset_Icc_self hs)

private lemma arcPoint_ne {φ : ℂ → ℂ} {k z : ℂ} {a b ε : ℝ}
    (hSide : 0 < ε * z.im)
    (hCut : ∀ s ∈ [[a, b]], dslope φ z (s : ℂ) / k ∈ slitPlane) :
    ∀ s ∈ [[a, b]], φ (s : ℂ) - φ z ≠ 0 := by
  intro s hs
  have h1 : (s : ℂ) - z ≠ 0 := by
    intro he
    have hz : z.im = 0 := by rw [← sub_eq_zero.mp he, ofReal_im]
    simp [hz] at hSide
  have h2 : dslope φ z (s : ℂ) ≠ 0 := by
    intro he
    simpa [he] using slitPlane_ne_zero (hCut s hs)
  rw [← sub_smul_dslope φ z (s : ℂ), smul_eq_mul]
  exact mul_ne_zero h1 h2

/-- The weighted side extends holomorphically in the straightened parameter. -/
theorem localCurvedAnalyticCauchy_analyticAt {φ : ℂ → ℂ} {U : Set ℂ} {k z c : ℂ}
    {a b ε r R : ℝ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    (hArc : ∀ s ∈ [[a, b]], (s : ℂ) ∈ U) (hz : z ∈ U)
    (he : ε ≠ 0) (hAZ : a < z.re) (hBZ : z.re < b)
    (hA : dslope φ (a : ℂ) z / k ∈ slitPlane) (hB : dslope φ (b : ℂ) z / k ∈ slitPlane)
    (hBall : ∀ s ∈ [[a, b]], φ (s : ℂ) ∈ ball c r) (hzBall : φ z ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R)) :
    AnalyticAt ℂ (localCurvedAnalyticCauchy φ k a b ε f) z := by
  have hab := hAZ.trans hBZ
  have hLog := localCurvedCauchyLog_analyticAt hU hφ (hArc a left_mem_uIcc)
    (hArc b right_mem_uIcc) hz he hAZ hBZ hA hB
  have hPhi := hφ.analyticOnNhd hU z hz
  have hF := (hf (φ z) ((mem_ball.mp hzBall).trans hr)).comp hPhi
  have hD := localCauchyDividedDifference_differentiableOn
    (hφm.comp continuous_ofReal.measurable) (intervalIntegrable_arc_deriv hU hφ hArc).1
    hfm hr hf (ae_arcPoint_mem_ball hBall hab.le)
  have hDD : DifferentiableOn ℂ (fun w => ∫ s in a..b,
      deriv φ (s : ℂ) * dslope f (φ (s : ℂ)) w) (ball c r) := by
    simpa only [intervalIntegral.integral_of_le hab.le, Function.comp_def] using hD
  have hComp := (hDD.analyticOnNhd isOpen_ball (φ z) hzBall).comp hPhi
  exact (hF.mul hLog).add hComp

/-- On the respective side the holomorphic extension is the literal oriented arc integral. -/
theorem localCurvedAnalyticCauchy_eq_integral {φ : ℂ → ℂ} {U : Set ℂ} {k z c : ℂ}
    {a b ε r R : ℝ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hφm : Measurable φ)
    (hArc : ∀ s ∈ [[a, b]], (s : ℂ) ∈ U) (hab : a < b) (hSide : 0 < ε * z.im)
    (hCut : ∀ s ∈ [[a, b]], dslope φ z (s : ℂ) / k ∈ slitPlane)
    (hBall : ∀ s ∈ [[a, b]], φ (s : ℂ) ∈ ball c r) (hzBall : φ z ∈ ball c r)
    (hr : r < R) {f : ℂ → ℂ} (hfm : Measurable f) (hf : AnalyticOnNhd ℂ f (ball c R)) :
    localCurvedAnalyticCauchy φ k a b ε f z =
      ∫ s in a..b, deriv φ (s : ℂ) * f (φ (s : ℂ)) / (φ (s : ℂ) - φ z) := by
  have hne := arcPoint_ne hSide hCut
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hKernel : Integrable (fun s : ℝ => deriv φ (s : ℂ) / (φ (s : ℂ) - φ z)) μ := by
    have hD := (hφ.analyticOnNhd hU).deriv.continuousOn.comp continuous_ofReal.continuousOn hArc
    have hP := hφ.continuousOn.comp continuous_ofReal.continuousOn hArc
    have hc : ContinuousOn (fun s : ℝ => deriv φ (s : ℂ) / (φ (s : ℂ) - φ z)) [[a, b]] :=
      hD.div (hP.sub continuousOn_const) hne
    exact hc.intervalIntegrable.1
  have hEq := localCauchy_subtract_analyticDensity (hφm.comp continuous_ofReal.measurable)
    (intervalIntegrable_arc_deriv hU hφ hArc).1 hfm hr hf (ae_arcPoint_mem_ball hBall hab.le)
    hzBall (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := a) (b := b))] with s hs
      exact sub_ne_zero.mp (hne s (uIcc_of_le hab.le ▸ Ioc_subset_Icc_self hs))) hKernel
  rw [localCurvedAnalyticCauchy, ← integral_localCurvedConstantCauchy hU hφ hArc hCut hSide]
  simpa only [intervalIntegral.integral_of_le hab.le, μ, Function.comp_def] using hEq.symm

/-- The exact curved density multiplies the oriented upper-minus-lower jump. -/
theorem localCurvedAnalyticCauchy_jump (φ : ℂ → ℂ) (k : ℂ) {a x b : ℝ} {f : ℂ → ℂ}
    (ha : a < x) (hb : x < b) :
    localCurvedAnalyticCauchy φ k a b 1 f x - localCurvedAnalyticCauchy φ k a b (-1) f x =
      (2 * (Real.pi : ℂ) * I) * f (φ x) := by
  simp only [localCurvedAnalyticCauchy, add_sub_add_right_eq_sub, ← mul_sub]
  rw [localCurvedCauchyLog_jump φ k ha hb, mul_comm]

end WP.Analysis
