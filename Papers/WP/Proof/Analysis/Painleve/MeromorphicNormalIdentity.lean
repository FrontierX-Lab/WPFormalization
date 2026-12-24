import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace WP.Analysis.MeromorphicContinuation
open Set Filter
open scoped Topology

/-- A meromorphic normal form is determined on a connected domain by its germ
at one point. Normal form is essential: arbitrary totalized values at isolated
points would make literal pointwise equality false. -/
theorem eqOn_of_germ {f g : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    (hU : IsPreconnected U) (hp : p ∈ U) (he : f =ᶠ[𝓝 p] g) : EqOn f g U := by
  have hd : MeromorphicOn (f - g) U := hf.meromorphicOn.sub hg.meromorphicOn
  have htop : meromorphicOrderAt (f - g) p = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
    simp [Pi.sub_apply, hz]
  intro z hz
  have hzTop := hd.meromorphicOrderAt_eq_top_of_isPreconnected hU hp hz htop
  have hzEq : f =ᶠ[𝓝[≠] z] g := by
    rw [meromorphicOrderAt_eq_top_iff] at hzTop
    filter_upwards [hzTop] with w hw
    exact sub_eq_zero.mp hw
  exact ((hf hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hz) |>.mp hzEq).eq_of_nhds

/-- Canonical normalization preserves the full germ at every genuinely analytic
point of the original meromorphic function. -/
theorem normalize_eq_germ_at_analytic {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hf : MeromorphicOn f U) (hp : p ∈ U) (ha : AnalyticAt ℂ f p) :
    toMeromorphicNFOn f U =ᶠ[𝓝 p] f := by
  have h := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf hp
  rwa [toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt] at h

/-- Canonical normal-form values are zero at poles, and actual analytic values
at all non-poles; there is no independent choice of pole values. -/
theorem normal_form_zero_at_pole {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicNFAt f p) (hp : meromorphicOrderAt f p < 0) : f p = 0 := by
  by_contra hn
  have ho := hf.meromorphicOrderAt_eq_zero_iff.mpr hn
  rw [ho] at hp
  exact (lt_irrefl (0 : WithTop ℤ)) hp

end WP.Analysis.MeromorphicContinuation
