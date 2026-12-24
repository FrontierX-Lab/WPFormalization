import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalCentralPhase
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! The original incoming Hat-period traces have nonpositive real part on the real boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveMiddleClockPhase
open Complex Set Filter Metric MeasureTheory
open PainleveRealClockPhase PainleveGlobalSlowFlow PainleveClockDomain PainleveGlobalPeriods
open PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz
open PainleveCardano PainleveNote9FullDomain PainleveNativeElliptic
open scoped _root_.Topology

lemma globalHat_reflected_formula {s : ℂ} (hs : 0 < s.im) :
    globalOriginalHat s = I * star (globalOriginalJ (periodReflection s)) -
      I * star (globalOriginalHat (periodReflection s)) := by
  have hφ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  have hJ := reflected_rootSegmentPeriod hφ
  rw [periodReflection_involution] at hJ
  change globalOriginalJ s = I * star (globalOriginalJ (periodReflection s)) at hJ
  linear_combination globalOriginalHat_reflection hs + hJ

/-- Every finite boundary trace is supplied by the original kernels and reflection. -/
theorem globalHat_upper_trace_nonpositive (x : ℝ) :
    ∃ v : ℂ, Tendsto globalOriginalHat (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 v) ∧
      v.re ≤ 0 := by
  by_cases hn : x < -4 / 3
  · let y : ℝ := -4 / 3 - x
    have hy : 0 < y := by dsimp [y]; linarith
    have hφ : Tendsto periodReflection (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
        (𝓝[{s : ℂ | 0 < s.im}] (y : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Continuous periodReflection := by unfold periodReflection; fun_prop
        have he : periodReflection (x : ℂ) = (y : ℂ) := by simp [periodReflection, y]
        have ht : Tendsto periodReflection (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ))
            (𝓝 (periodReflection (x : ℂ))) :=
          (hc.continuousAt (x := (x : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa only [he] using ht
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa only [periodReflection_im] using hs
    have hJ := (positiveJ_upper_trace hy).comp hφ
    have hH := (positiveHat_upper_trace hy).comp hφ
    have hh := (((continuous_star.tendsto _).comp hJ).const_mul I).sub
      (((continuous_star.tendsto _).comp hH).const_mul I)
    refine ⟨I * star (positiveJ y) - I * star (positiveHat y), ?_, ?_⟩
    · apply hh.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (globalHat_reflected_formula hs).symm
    · rw [positiveHat_pure_imaginary hy]
      simp only [sub_re, mul_re, Complex.star_def, conj_re, conj_im, I_re, I_im,
        zero_mul, one_mul, zero_sub, mul_im, ofReal_re, ofReal_im, mul_one,
        mul_zero, neg_neg]
      linarith [positiveJ_im_pos hy]
  · by_cases hp : x ≤ 0
    · have hm : x ∈ middleClosed := ⟨le_of_not_gt hn, hp⟩
      refine ⟨middleHatTrace x, ?_, ?_⟩
      · apply (actualHatPeriod_upper_middle_trace hm).congr'
        filter_upwards [middle_eventually_full hm] with s hs
        exact (globalOriginal_pair_eq_local hs).2.symm
      · simp [middleHatTrace, mul_re]
    · refine ⟨positiveHat x, positiveHat_upper_trace (lt_of_not_ge hp), ?_⟩
      rw [positiveHat_pure_imaginary (lt_of_not_ge hp)]
      simp [mul_re]

/-- Only a continuous extension is new; its actual interior period is proved identical below. -/
def closedGlobalHat : ℂ → ℂ := extendFrom upperParameterDomain globalOriginalHat

lemma globalH_closure : closure upperParameterDomain = {s : ℂ | 0 ≤ s.im} :=
  Complex.closure_setOfPred_lt_im 0

lemma closedGlobalHat_interior {s : ℂ} (hs : s ∈ upperParameterDomain) :
    closedGlobalHat s = globalOriginalHat s :=
  extendFrom_extends globalOriginalHat_analytic.continuousOn s hs

lemma closedGlobalHat_continuousOn :
    ContinuousOn closedGlobalHat (closure upperParameterDomain) := by
  apply continuousOn_extendFrom Subset.rfl
  intro s hs
  by_cases hp : 0 < s.im
  · exact ⟨globalOriginalHat s,
      (globalOriginalHat_analytic.continuousOn s hp).tendsto⟩
  · have h0 : s.im = 0 := by
      rw [globalH_closure] at hs
      exact le_antisymm (le_of_not_gt hp) hs
    have he : s = (s.re : ℂ) := by apply Complex.ext <;> simp [h0]
    rw [he]
    exact (globalHat_upper_trace_nonpositive s.re).imp (fun _ hv => hv.1)

lemma closedGlobalHat_real_re_nonpositive (x : ℝ) : (closedGlobalHat (x : ℂ)).re ≤ 0 := by
  obtain ⟨v, hv, hRe⟩ := globalHat_upper_trace_nonpositive x
  have he : closedGlobalHat (x : ℂ) = v := by
    apply extendFrom_eq ?_ hv
    change (x : ℂ) ∈ closure upperParameterDomain
    rw [globalH_closure]
    simp
  rwa [he]

lemma closedGlobalHat_diffContOnCl : DiffContOnCl ℂ closedGlobalHat upperParameterDomain := by
  refine ⟨?_, closedGlobalHat_continuousOn⟩
  exact globalOriginalHat_analytic.differentiableOn.congr
    (fun s hs => closedGlobalHat_interior hs)

end WP.Analysis.PainleveMiddleClockPhase
