import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalClockCorridor

/-! The genuine reflection axis fixes the negative period phase at the real clock midpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRealClockPhase
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalSlowFlow PainleveClockDomain PainleveGlobalPeriods PainleveGlobalUnivalence
open PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz PainleveCardano
open PainleveNote9FullDomain PainleveNativeElliptic
open scoped _root_.Topology

def reflectionAxisPoint (y : ℝ) : ℂ := -2 / 3 + (y : ℂ) * I

lemma reflectionAxisPoint_im (y : ℝ) : (reflectionAxisPoint y).im = y := by
  simp [reflectionAxisPoint]

lemma reflectionAxisPoint_fixed (y : ℝ) :
    periodReflection (reflectionAxisPoint y) = reflectionAxisPoint y := by
  apply Complex.ext <;> simp [reflectionAxisPoint, periodReflection]
  ring

lemma reflectionAxisPoint_continuous : Continuous reflectionAxisPoint := by
  unfold reflectionAxisPoint
  fun_prop

lemma globalJ_axis_equal_components {y : ℝ} (hy : 0 < y) :
    (globalOriginalJ (reflectionAxisPoint y)).im =
      (globalOriginalJ (reflectionAxisPoint y)).re := by
  have hs : 0 < (reflectionAxisPoint y).im := by rwa [reflectionAxisPoint_im]
  have hh := reflected_rootSegmentPeriod hs
  rw [reflectionAxisPoint_fixed] at hh
  change globalOriginalJ (reflectionAxisPoint y) =
    I * star (globalOriginalJ (reflectionAxisPoint y)) at hh
  simpa only [mul_im, I_re, I_im, Complex.star_def, conj_re, conj_im,
    zero_mul, one_mul, zero_add] using congrArg Complex.im hh

lemma globalJ_axis_re_ne_zero {y : ℝ} (hy : 0 < y) :
    (globalOriginalJ (reflectionAxisPoint y)).re ≠ 0 := by
  intro he
  apply globalOriginalJ_ne_zero (show 0 < (reflectionAxisPoint y).im by
    rwa [reflectionAxisPoint_im])
  apply Complex.ext
  · exact he
  · rw [globalJ_axis_equal_components hy, he]
    rfl

lemma globalJ_axis_re_continuousOn :
    ContinuousOn (fun y => (globalOriginalJ (reflectionAxisPoint y)).re) (Ioi (0 : ℝ)) := by
  apply Complex.continuous_re.comp_continuousOn
  apply globalOriginalJ_analytic.continuousOn.comp reflectionAxisPoint_continuous.continuousOn
  intro y hy
  change 0 < (reflectionAxisPoint y).im
  simpa only [reflectionAxisPoint_im, mem_Ioi] using hy

lemma globalJ_axis_upper_trace :
    Tendsto (fun y => globalOriginalJ (reflectionAxisPoint y)) (𝓝[>] (0 : ℝ))
      (𝓝 (positiveNote9Period (-2 / 3))) := by
  have hx : (-2 / 3 : ℝ) ∈ middleClosed := by norm_num [middleClosed]
  have hh : Tendsto globalOriginalJ (𝓝[{s : ℂ | 0 < s.im}] (-2 / 3 : ℂ))
      (𝓝 (positiveNote9Period (-2 / 3))) := by
    have ht := originalJ_upper_middle_trace hx
    norm_num only [ofReal_div, ofReal_neg, ofReal_ofNat] at ht
    simp only [neg_div] at ht ⊢
    apply ht.congr'
    have hΩ := middle_eventually_full hx
    norm_num only [ofReal_div, ofReal_neg, ofReal_ofNat, neg_div] at hΩ
    filter_upwards [hΩ] with s hs
    exact (globalOriginal_pair_eq_local hs).1.symm
  apply hh.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [reflectionAxisPoint, ofReal_zero, zero_mul, add_zero] using
      reflectionAxisPoint_continuous.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [reflectionAxisPoint_im, mem_Ioi] using hy

/-- The sign comes from the actual middle quadrature and cannot change without a period zero. -/
theorem globalJ_axis_negative {y : ℝ} (hy : 0 < y) :
    (globalOriginalJ (reflectionAxisPoint y)).re < 0 ∧
      (globalOriginalJ (reflectionAxisPoint y)).im < 0 := by
  have hx : (-2 / 3 : ℝ) ∈ middleOpen := by norm_num [middleOpen]
  have hbase : (positiveNote9Period (-2 / 3)).re < 0 := by
    rw [show (-2 / 3 : ℂ) = ((-2 / 3 : ℝ) : ℂ) by norm_num,
      originalJ_middle_quadratures (by norm_num [middleClosed])]
    simpa using neg_neg_of_pos (middleQuadrature_positive hx).1
  have ht := Complex.continuous_re.continuousAt.tendsto.comp globalJ_axis_upper_trace
  have hevent : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨a, ha, hneg⟩ := (hevent.and (ht.eventually (gt_mem_nhds hbase))).exists
  have hn : (globalOriginalJ (reflectionAxisPoint y)).re < 0 := by
    by_contra! hp
    obtain ⟨b, hb, he⟩ := isPreconnected_Ioi.intermediate_value ha hy
      globalJ_axis_re_continuousOn ⟨hneg.le, hp⟩
    exact globalJ_axis_re_ne_zero hb he
  exact ⟨hn, by rwa [globalJ_axis_equal_components hy]⟩

lemma inverse_midpoint_on_axis :
    schwarzInverse (1 / 2) =
      reflectionAxisPoint (schwarzInverse (1 / 2)).im := by
  have hD : (1 / 2 : ℂ) ∈ schwarzImage :=
    by
      have hh := actual_real_clock_mem_image (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
      norm_num only [ofReal_div, ofReal_ofNat] at hh
      exact hh
  have hs := schwarzInverse_memH hD
  have hφ : 0 < (periodReflection (schwarzInverse (1 / 2))).im := by
    rwa [periodReflection_im]
  have hk := globalSchwarz_static_reflection hs
  rw [schwarzInverse_right hD] at hk
  have he : globalOriginalSchwarz (periodReflection (schwarzInverse (1 / 2))) = 1 / 2 := by
    have hr := congrArg Complex.re hk
    have hi := congrArg Complex.im hk
    apply Complex.ext
    · norm_num at hr ⊢
      linarith
    · norm_num at hi ⊢
      linarith
  have hf := globalOriginalSchwarz_injOn hφ hs (he.trans (schwarzInverse_right hD).symm)
  have hr := congrArg Complex.re hf
  apply Complex.ext
  · norm_num [periodReflection] at hr
    norm_num [reflectionAxisPoint]
    linarith
  · simp [reflectionAxisPoint]

/-- This is an actual interior clock point, not a presumed phase on every inverse real point. -/
theorem actual_inverse_midpoint_negative_phase :
    (globalOriginalJ (schwarzInverse (1 / 2))).re < 0 ∧
      (globalOriginalJ (schwarzInverse (1 / 2))).im =
        (globalOriginalJ (schwarzInverse (1 / 2))).re := by
  have hD : (1 / 2 : ℂ) ∈ schwarzImage := by
    have hh := actual_real_clock_mem_image (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    norm_num only [ofReal_div, ofReal_ofNat] at hh
    exact hh
  have hs := schwarzInverse_memH hD
  change 0 < (schwarzInverse (1 / 2)).im at hs
  have hn := globalJ_axis_negative hs
  have he := globalJ_axis_equal_components hs
  rw [← inverse_midpoint_on_axis] at hn he
  exact ⟨hn.1, he⟩

end WP.Analysis.PainleveRealClockPhase
