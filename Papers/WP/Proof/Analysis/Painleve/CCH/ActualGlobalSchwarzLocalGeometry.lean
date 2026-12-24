import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalPeriodEquations

/-! The same actual global period pair is nonvanishing and has a local Schwarz
inverse. Compatibility is on Omega and incoming boundary germs, not a false
identity of the old total functions everywhere. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveGlobalPeriods
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveSchwarzMiddle
open scoped Topology

theorem globalOriginalJ_norm_lower {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (1 / 32 : ℝ) ≤ ‖globalOriginalJ s‖ := rootSegmentPeriod_norm_lower hs

theorem globalOriginalJ_ne_zero {s : ℂ} (hs : s ∈ upperParameterDomain) :
    globalOriginalJ s ≠ 0 := by
  intro he
  have hh := globalOriginalJ_norm_lower hs
  rw [he, norm_zero] at hh
  norm_num at hh

lemma globalHatIntegral_re_pos {s : ℂ} (hs : s ∈ upperParameterDomain) :
    0 < (globalNormalizedIntegral true s).re := by
  have hF : ContinuousOn (globalNormalizedKernel true s) (Icc (0 : ℝ) 1) :=
    (globalNormalizedKernel_joint true).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hs, ht⟩)
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < (sqrt (hatSegmentPoint s t - nativeRoot1 s)).re :=
    lowerSqrt_re_pos_of_re_pos (sub_pos.mpr (hatSegmentPoint_right_of_r1 hs ht))
  have hNon (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ (globalNormalizedKernel true s t).re := by
    simpa [globalNormalizedKernel, globalRadicand, Complex.mul_re] using
      mul_nonneg (segmentWeight_nonneg t) (hR t ht).le
  have hpos : 0 < (globalNormalizedKernel true s (1 / 2)).re := by
    have hq : 0 < segmentWeight (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    simpa [globalNormalizedKernel, globalRadicand, Complex.mul_re] using
      mul_pos hq (hR (1 / 2) (by norm_num))
  have hh : 0 < ∫ t : ℝ in (0 : ℝ)..1, (globalNormalizedKernel true s t).re := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      (Complex.continuous_re.comp_continuousOn hF)
    · intro t ht
      exact hNon t (Ioc_subset_Icc_self ht)
    · exact ⟨1 / 2, by norm_num, hpos⟩
  have he : (globalNormalizedIntegral true s).re =
      ∫ t : ℝ in (0 : ℝ)..1, (globalNormalizedKernel true s t).re :=
    (intervalIntegral.intervalIntegral_re (hF.intervalIntegrable_of_Icc (by norm_num))).symm
  rwa [he]

/-- No global positive lower bound for Jhat is asserted near its zero boundary germ. -/
theorem globalOriginalHat_ne_zero {s : ℂ} (hs : s ∈ upperParameterDomain) :
    globalOriginalHat s ≠ 0 := by
  have hI : globalNormalizedIntegral true s ≠ 0 := by
    intro he
    have hh := globalHatIntegral_re_pos hs
    rw [he, zero_re] at hh
    exact lt_irrefl _ hh
  rw [globalOriginalHat_normalized]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    native_vertical_scale_ne_zero) (pow_ne_zero 2 (hatSegmentScale_ne_zero hs))) hI

def globalOriginalSchwarz (s : ℂ) : ℂ := globalOriginalHat s / globalOriginalJ s

theorem globalOriginalSchwarz_analytic :
    AnalyticOnNhd ℂ globalOriginalSchwarz upperParameterDomain :=
  fun s hs => (globalOriginalHat_analytic s hs).div (globalOriginalJ_analytic s hs)
    (globalOriginalJ_ne_zero hs)

theorem globalOriginalSchwarz_eq_local {s : ℂ} (hs : s ∈ note9FullDomain) :
    globalOriginalSchwarz s = originalSchwarzMap s := by
  rw [globalOriginalSchwarz, originalSchwarzMap,
    (globalOriginal_pair_eq_local hs).1, (globalOriginal_pair_eq_local hs).2]

theorem globalOriginalSchwarz_hasDerivAt {s : ℂ} (hs : s ∈ upperParameterDomain) :
    HasDerivAt globalOriginalSchwarz
      (-24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ s ^ 2)) s := by
  have hJ := (globalOriginalJ_analytic s hs).differentiableAt.hasDerivAt
  have hH := (globalOriginalHat_analytic s hs).differentiableAt.hasDerivAt
  have hw := globalOriginalWronskian_value hs
  unfold globalOriginalWronskian at hw
  have he : deriv globalOriginalHat s * globalOriginalJ s -
      globalOriginalHat s * deriv globalOriginalJ s = -24 * (Real.pi : ℂ) * I / 5 := by
    linear_combination hw
  convert hH.div hJ (globalOriginalJ_ne_zero hs) using 1
  · rfl
  · rw [he]
    field_simp

theorem globalOriginalSchwarz_deriv_ne_zero {s : ℂ} (hs : s ∈ upperParameterDomain) :
    deriv globalOriginalSchwarz s ≠ 0 := by
  rw [(globalOriginalSchwarz_hasDerivAt hs).deriv]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (globalOriginalJ_ne_zero hs)))

theorem globalOriginalSchwarz_local_inverse {s : ℂ} (hs : s ∈ upperParameterDomain) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (globalOriginalSchwarz s) ∧
      (∀ᶠ z in 𝓝 s, g (globalOriginalSchwarz z) = z) ∧
      (∀ᶠ w in 𝓝 (globalOriginalSchwarz s), globalOriginalSchwarz (g w) = w) := by
  let h := globalOriginalSchwarz_analytic s hs
  let hn := globalOriginalSchwarz_deriv_ne_zero hs
  let g := h.hasStrictDerivAt.localInverse globalOriginalSchwarz
    (deriv globalOriginalSchwarz s) s hn
  refine ⟨g, h.analyticAt_localInverse hn, ?_, ?_⟩
  · exact HasStrictDerivAt.eventually_left_inverse h.hasStrictDerivAt hn
  · exact HasStrictDerivAt.eventually_right_inverse h.hasStrictDerivAt hn

/-- This records necessary common realization, without claiming old=global off Omega. -/
theorem globalOriginal_pair_unique_extension {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperParameterDomain)
    (hg : AnalyticOnNhd ℂ g upperParameterDomain)
    (hJ : EqOn f positiveNote9Period note9FullDomain)
    (hH : EqOn g actualHatPeriod note9FullDomain) :
    EqOn f globalOriginalJ upperParameterDomain ∧
      EqOn g globalOriginalHat upperParameterDomain := by
  have hb : (I / 12 : ℂ) ∈ note9FullDomain := note9Small_subset_full note9Full_base_mem
  constructor
  · apply hf.eqOn_of_preconnected_of_eventuallyEq globalOriginalJ_analytic
      globalH_convex.isPreconnected hb.1
    filter_upwards [note9FullDomain_open.mem_nhds hb] with q hq
    exact (hJ hq).trans (globalOriginal_pair_eq_local hq).1.symm
  · apply hg.eqOn_of_preconnected_of_eventuallyEq globalOriginalHat_analytic
      globalH_convex.isPreconnected hb.1
    filter_upwards [note9FullDomain_open.mem_nhds hb] with q hq
    exact (hH hq).trans (globalOriginal_pair_eq_local hq).2.symm

theorem globalOriginalSchwarz_middle_upper_trace {x : ℝ} (hx : x ∈ middleClosed) :
    Tendsto globalOriginalSchwarz (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
      (𝓝 (middleSchwarzBoundary x)) := by
  apply (middleSchwarz_upper_trace hx).congr'
  filter_upwards [middle_eventually_full hx] with s hs
  exact (globalOriginalSchwarz_eq_local hs).symm

theorem globalOriginalSchwarz_zero_normalized_upper :
    Tendsto (fun s : ℂ => globalOriginalSchwarz s / s)
      (𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ)) (𝓝 (-5 * (Real.pi : ℂ) * I / 24)) := by
  have hΩ : ∀ᶠ s : ℂ in 𝓝[{s : ℂ | 0 < s.im}] (0 : ℂ), s ∈ note9FullDomain := by
    simpa only [ofReal_zero] using
      middle_eventually_full (by norm_num [middleClosed] : (0 : ℝ) ∈ middleClosed)
  apply originalSchwarz_zero_normalized_upper.congr'
  filter_upwards [hΩ] with s hs
  rw [globalOriginalSchwarz_eq_local hs]

theorem globalOriginalSchwarz_minus_normalized_upper :
    Tendsto (fun s : ℂ => (globalOriginalSchwarz s - 1) / (s + 4 / 3))
      (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ)) (𝓝 (5 * (Real.pi : ℂ) * I / 24)) := by
  apply originalSchwarz_minus_normalized_upper.congr'
  filter_upwards [reflectionLens_eventually_minus] with s hs
  rw [globalOriginalSchwarz_eq_local hs.1]

theorem globalOriginalSchwarz_minus_upper_limit :
    Tendsto globalOriginalSchwarz (𝓝[{s : ℂ | 0 < s.im}] (-4 / 3 : ℂ)) (𝓝 (1 : ℂ)) := by
  apply originalSchwarz_minus_upper_limit.congr'
  filter_upwards [reflectionLens_eventually_minus] with s hs
  exact (globalOriginalSchwarz_eq_local hs.1).symm

end WP.Analysis.PainleveGlobalPeriods
