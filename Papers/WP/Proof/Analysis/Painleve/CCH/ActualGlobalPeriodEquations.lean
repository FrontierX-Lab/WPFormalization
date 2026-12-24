import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalPeriodAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! Global identities of the same actual integral pair. Whole-Omega matching,
not a PF solution chosen from one value, fixes the normalization. -/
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

lemma global_pair_eventuallyEq_local {s : ℂ} (hs : s ∈ note9FullDomain) :
    globalOriginalJ =ᶠ[𝓝 s] positiveNote9Period ∧ globalOriginalHat =ᶠ[𝓝 s] actualHatPeriod := by
  constructor
  · filter_upwards [note9FullDomain_open.mem_nhds hs] with q hq
    exact (globalOriginal_pair_eq_local hq).1
  · filter_upwards [note9FullDomain_open.mem_nhds hs] with q hq
    exact (globalOriginal_pair_eq_local hq).2

lemma global_pair_deriv_eq_local {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv globalOriginalJ s = deriv positiveNote9Period s ∧
      deriv globalOriginalHat s = deriv actualHatPeriod s :=
  ⟨(global_pair_eventuallyEq_local hs).1.deriv_eq, (global_pair_eventuallyEq_local hs).2.deriv_eq⟩

lemma global_pair_second_deriv_eq_local {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv (deriv globalOriginalJ) s = deriv (deriv positiveNote9Period) s ∧
      deriv (deriv globalOriginalHat) s = deriv (deriv actualHatPeriod) s := by
  have hJ : deriv globalOriginalJ =ᶠ[𝓝 s] deriv positiveNote9Period := by
    filter_upwards [note9FullDomain_open.mem_nhds hs] with q hq
    exact (global_pair_deriv_eq_local hq).1
  have hH : deriv globalOriginalHat =ᶠ[𝓝 s] deriv actualHatPeriod := by
    filter_upwards [note9FullDomain_open.mem_nhds hs] with q hq
    exact (global_pair_deriv_eq_local hq).2
  exact ⟨hJ.deriv_eq, hH.deriv_eq⟩

private lemma actual_global_eq_of_whole_Omega {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperParameterDomain) (hg : AnalyticOnNhd ℂ g upperParameterDomain)
    (hΩ : EqOn f g note9FullDomain) : EqOn f g upperParameterDomain := by
  have hbΩ : (I / 12 : ℂ) ∈ note9FullDomain := note9Small_subset_full note9Full_base_mem
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg globalH_convex.isPreconnected hbΩ.1
  filter_upwards [note9FullDomain_open.mem_nhds hbΩ] with q hq
  exact hΩ hq

def globalPFResidual (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  (12 * s * (3 * s + 4)) * deriv (deriv f) s + 5 * f s

lemma globalPFResidual_analytic {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperParameterDomain) :
    AnalyticOnNhd ℂ (globalPFResidual f) upperParameterDomain := by
  have hp : AnalyticOnNhd ℂ (fun s : ℂ => 12 * s * (3 * s + 4)) upperParameterDomain := by
    intro s _hs
    fun_prop
  exact (hp.mul hf.deriv.deriv).add (analyticOnNhd_const.mul hf)

lemma globalPF_den_ne_zero {s : ℂ} (hs : s ∈ upperParameterDomain) :
    12 * s * (3 * s + 4) ≠ 0 := by
  have h0 : s ≠ 0 := by
    intro he
    change 0 < s.im at hs
    simp [he] at hs
  have h4 : 3 * s + 4 ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    norm_num [mul_im] at hi
    change 0 < s.im at hs
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) h0) h4

private lemma actualPF_denominator_iff {d : ℂ} (hd : d ≠ 0) (a b : ℂ) :
    a + (5 / d) * b = 0 ↔ d * a + 5 * b = 0 := by
  have he : a + (5 / d) * b = (d * a + 5 * b) / d := by field_simp [hd]
  rw [he, div_eq_zero_iff]
  simp [hd]

theorem globalOriginalJ_PFResidual_zero {s : ℂ} (hs : s ∈ upperParameterDomain) :
    globalPFResidual globalOriginalJ s = 0 := by
  apply actual_global_eq_of_whole_Omega (globalPFResidual_analytic globalOriginalJ_analytic)
    analyticOnNhd_const ?_ hs
  intro q hq
  have hh := originalJ_picard_fuchs hq
  rw [← (globalOriginal_pair_eq_local hq).1,
    ← (global_pair_second_deriv_eq_local hq).1] at hh
  have hn := globalPF_den_ne_zero hq.1
  exact (actualPF_denominator_iff hn _ _).mp hh

theorem globalOriginalHat_PFResidual_zero {s : ℂ} (hs : s ∈ upperParameterDomain) :
    globalPFResidual globalOriginalHat s = 0 := by
  apply actual_global_eq_of_whole_Omega (globalPFResidual_analytic globalOriginalHat_analytic)
    analyticOnNhd_const ?_ hs
  intro q hq
  have hh := actualHatPeriod_picard_fuchs hq
  rw [← (globalOriginal_pair_eq_local hq).2,
    ← (global_pair_second_deriv_eq_local hq).2] at hh
  have hn := globalPF_den_ne_zero hq.1
  exact (actualPF_denominator_iff hn _ _).mp hh

theorem globalOriginalJ_picard_fuchs {s : ℂ} (hs : s ∈ upperParameterDomain) :
    deriv (deriv globalOriginalJ) s +
      (5 / (12 * s * (3 * s + 4))) * globalOriginalJ s = 0 := by
  have hh := globalOriginalJ_PFResidual_zero hs
  exact (actualPF_denominator_iff (globalPF_den_ne_zero hs) _ _).mpr hh

theorem globalOriginalHat_picard_fuchs {s : ℂ} (hs : s ∈ upperParameterDomain) :
    deriv (deriv globalOriginalHat) s +
      (5 / (12 * s * (3 * s + 4))) * globalOriginalHat s = 0 := by
  have hh := globalOriginalHat_PFResidual_zero hs
  exact (actualPF_denominator_iff (globalPF_den_ne_zero hs) _ _).mpr hh

def globalOriginalWronskian (s : ℂ) : ℂ :=
  globalOriginalJ s * deriv globalOriginalHat s - deriv globalOriginalJ s * globalOriginalHat s

lemma globalOriginalWronskian_analytic :
    AnalyticOnNhd ℂ globalOriginalWronskian upperParameterDomain :=
  (globalOriginalJ_analytic.mul globalOriginalHat_analytic.deriv).sub
    (globalOriginalJ_analytic.deriv.mul globalOriginalHat_analytic)

theorem globalOriginalWronskian_value {s : ℂ} (hs : s ∈ upperParameterDomain) :
    globalOriginalWronskian s = -24 * (Real.pi : ℂ) * I / 5 := by
  apply actual_global_eq_of_whole_Omega globalOriginalWronskian_analytic analyticOnNhd_const ?_ hs
  intro q hq
  have he : globalOriginalWronskian q = originalHatWronskian q := by
    rw [globalOriginalWronskian, originalHatWronskian,
      (globalOriginal_pair_eq_local hq).1, (globalOriginal_pair_eq_local hq).2,
      (global_pair_deriv_eq_local hq).1, (global_pair_deriv_eq_local hq).2]
  rw [he]
  exact originalHatWronskian_value hq

end WP.Analysis.PainleveGlobalPeriods
