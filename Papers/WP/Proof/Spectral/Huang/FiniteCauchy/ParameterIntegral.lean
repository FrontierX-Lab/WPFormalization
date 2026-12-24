import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.OriginalTailBound

/-! A small actual-contour parameter lemma. Its hypotheses are discharged
by compact finite pieces or the ORIGINAL tail bound, never a new source field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter Metric CriticalCountProof ShiftedFourier ZetaSplit
open scoped _root_.Topology

def cauchyIntegralOn (s : Set ℝ) (F N : ℝ → ℂ) (v : ℂ) : ℂ :=
  ∫ r : ℝ, s.indicator (fun r => N r/(v-F r)) r

/-- Holomorphy follows from a true L1 numerator and the proved smallness of
F ON the chosen contour. No bound on an infinite H strip occurs. -/
theorem cauchy_integral_on_analytic (s : Set ℝ) (hs : MeasurableSet s)
    (F N : ℝ → ℂ) (hF : Measurable F) (hN : Measurable N)
    (hiN : Integrable (s.indicator N)) (q : ℝ)
    (hsmall : ∀ r ∈ s, ‖F r‖ < q) :
    AnalyticOnNhd ℂ (cauchyIntegralOn s F N) {v : ℂ | q < ‖v‖} := by
  let U : Set ℂ := {v : ℂ | q < ‖v‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hne (r : ℝ) (hr : r ∈ s) (v : ℂ) (hv : v ∈ U) : v-F r ≠ 0 := by
    intro he
    have heq : v=F r := sub_eq_zero.mp he
    have hbad := (hsmall r hr).trans hv
    rw [heq] at hbad
    exact (lt_irrefl _) hbad
  unfold cauchyIntegralOn
  apply analytic_integral_of_local_majorant volume _ U hU
  · intro v
    exact ((hN.div (measurable_const.sub hF)).indicator hs).aestronglyMeasurable
  · intro r
    by_cases hr : r ∈ s
    · have hden : AnalyticOnNhd ℂ (fun v : ℂ => v-F r) U :=
        analyticOnNhd_id.sub analyticOnNhd_const
      have hval : AnalyticOnNhd ℂ (fun v : ℂ => N r/(v-F r)) U :=
        analyticOnNhd_const.div hden (hne r hr)
      simpa only [indicator_of_mem hr] using hval
    · simpa only [indicator_of_notMem hr] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U)
  · intro v0 hv0
    let d : ℝ := (‖v0‖-q)/4
    have hd : 0 < d := by dsimp [d]; exact div_pos (sub_pos.mpr hv0) (by norm_num)
    have heq : 4*d=‖v0‖-q := by dsimp [d]; ring
    have hlower (v : ℂ) (hv : v ∈ closedBall v0 (2*d)) : ‖v0‖-2*d ≤ ‖v‖ := by
      have hh := mem_closedBall.mp hv
      rw [dist_eq_norm] at hh
      have ht := norm_sub_norm_le v0 v
      rw [norm_sub_rev v0 v] at ht
      linarith
    have hK : closedBall v0 (2*d) ⊆ U := by
      intro v hv
      change q < ‖v‖
      linarith [hlower v hv]
    let H : ℝ → ℝ := fun r => ‖s.indicator N r‖/(2*d)
    refine ⟨d, hd, hK, H, hiN.norm.div_const (2*d), ?_⟩
    filter_upwards [] with r
    intro v hv
    by_cases hr : r ∈ s
    · dsimp only [H]
      rw [indicator_of_mem hr, indicator_of_mem hr, norm_div]
      have hden : 2*d ≤ ‖v-F r‖ := by
        have hh := norm_sub_norm_le v (F r)
        have hb := hlower v hv
        have hf := hsmall r hr
        linarith
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
    · simp only [indicator_of_notMem hr, norm_zero, H, zero_div, le_refl]


/-- A Borel zero extension only for parameter bookkeeping. It is EXACTLY H
on the original right half-plane; no geometric waist-zero value is assigned. -/
def rightExtension (a : ℝ) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  if a<z.re then H z else 0

lemma right_extension_eq (a : ℝ) (H : ℂ → ℂ) (z : ℂ) (hz : a<z.re) :
    rightExtension a H z=H z := ite_eq_left hz

lemma right_extension_measurable (a : ℝ) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ModelZeta.rightHalfPlane a)) : Measurable (rightExtension a H) := by
  classical
  have hm := hH.continuousOn.measurable_piecewise continuous_zero.continuousOn
    (ModelZeta.rightHalfPlane_isOpen a).measurableSet
  exact hm

def curveNumerator (b : HuangBump) (a : ℝ) (H : ℂ → ℂ) (curve : ℝ → ℂ) (r : ℝ) : ℂ :=
  sourceMultiplierF b (curve r)*rightExtension a H (curve r)

lemma curve_numerator_measurable (b : HuangBump) (a : ℝ) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ModelZeta.rightHalfPlane a))
    (curve : ℝ → ℂ) (hc : Continuous curve) : Measurable (curveNumerator b a H curve) := by
  have hf : Continuous (fun r : ℝ => sourceMultiplierF b (curve r)) :=
    (source_multiplier_entire b).continuousOn.comp_continuous hc (fun _ => mem_univ _)
  exact hf.measurable.mul ((right_extension_measurable a H hH).comp hc.measurable)

lemma actual_finite_piece_analytic (b : HuangBump) (a : ℝ) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ModelZeta.rightHalfPlane a)) (curve : ℝ → ℂ)
    (hc : Continuous curve) (l u q : ℝ)
    (hmaps : ∀ r ∈ Icc l u, a<(curve r).re)
    (hsmall : ∀ r ∈ Icc l u, ‖sourceMultiplierF b (curve r)‖<q) :
    AnalyticOnNhd ℂ (cauchyIntegralOn (Icc l u)
      (fun r => sourceMultiplierF b (curve r)) (curveNumerator b a H curve)) {v : ℂ | q<‖v‖} := by
  have hF : Continuous (fun r : ℝ => sourceMultiplierF b (curve r)) :=
    (source_multiplier_entire b).continuousOn.comp_continuous hc (fun _ => mem_univ _)
  have hHC : ContinuousOn (fun r : ℝ => H (curve r)) (Icc l u) :=
    hH.continuousOn.comp hc.continuousOn hmaps
  have hext : ContinuousOn (fun r : ℝ => rightExtension a H (curve r)) (Icc l u) :=
    hHC.congr (fun r hr => right_extension_eq a H (curve r) (hmaps r hr))
  have hNC : ContinuousOn (curveNumerator b a H curve) (Icc l u) := hF.continuousOn.fun_mul hext
  have hiN : Integrable ((Icc l u).indicator (curveNumerator b a H curve)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hNC.integrableOn_Icc
  exact cauchy_integral_on_analytic (Icc l u) measurableSet_Icc _ _ hF.measurable
    (curve_numerator_measurable b a H hH curve hc) hiN q hsmall

lemma actual_original_tail_piece_analytic (b : HuangBump) (a sigma R q : ℝ) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ModelZeta.rightHalfPlane a)) (ha : a<sigma)
    (K : ℝ) (hK : ∀ r : ℝ, ‖H ((sigma : ℂ)-Complex.I*(r : ℂ))‖≤K)
    (hsmall : ∀ r ∈ (Icc (-R) R)ᶜ,
      ‖sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))‖<q) :
    AnalyticOnNhd ℂ (cauchyIntegralOn ((Icc (-R) R)ᶜ)
      (fun r => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)))
      (curveNumerator b a H (fun r => (sigma : ℂ)-Complex.I*(r : ℂ)))) {v : ℂ | q<‖v‖} := by
  let curve : ℝ → ℂ := fun r => (sigma : ℂ)-Complex.I*(r : ℂ)
  have hc : Continuous curve := by dsimp [curve]; fun_prop
  have hre (r : ℝ) : a<(curve r).re := by
    simpa only [curve, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] using ha
  have hf := (ActualResolvent.actual_source_multiplier_vertical_bound b sigma).2.2.1
  have hNm := curve_numerator_measurable b a H hH curve hc
  have hNi : Integrable (curveNumerator b a H curve) := by
    apply (hf.norm.mul_const K).mono' hNm.aestronglyMeasurable
    filter_upwards [] with r
    dsimp only [curveNumerator]
    rw [norm_mul, right_extension_eq a H (curve r) (hre r)]
    exact mul_le_mul_of_nonneg_left (hK r) (norm_nonneg _)
  have htail : MeasurableSet ((Icc (-R) R)ᶜ) := measurableSet_Icc.compl
  have hiN := hNi.indicator htail
  have hFc : Continuous (fun r : ℝ => sourceMultiplierF b (curve r)) :=
    (source_multiplier_entire b).continuousOn.comp_continuous hc (fun _ => mem_univ _)
  exact cauchy_integral_on_analytic ((Icc (-R) R)ᶜ) measurableSet_Icc.compl _ _ hFc.measurable hNm hiN q hsmall

end WP.V5.Spectral.FiniteCauchy
