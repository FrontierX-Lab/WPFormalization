import Papers.WP.Proof.Analysis.Painleve.MeromorphicNormalIdentity
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
namespace WP.Analysis.MeromorphicContinuation
open Set Filter
open scoped Topology

/-- The original PI differential equation extends across a removable point of
a meromorphic representative after canonical normalization. -/
theorem normalize_pi_ode {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U)
    (hode : ∀ z ∈ U, AnalyticAt ℂ f z → deriv (deriv f) z = 6 * f z ^ 2 - 6 * z)
    {p : ℂ} (hp : p ∈ U) (ha : AnalyticAt ℂ (toMeromorphicNFOn f U) p) :
    deriv (deriv (toMeromorphicNFOn f U)) p =
      6 * toMeromorphicNFOn f U p ^ 2 - 6 * p := by
  let F := toMeromorphicNFOn f U
  have he : F =ᶠ[𝓝[≠] p] f := hf.toMeromorphicNFOn_eq_self_on_nhdsNE hp
  have hmem : ∀ᶠ z in 𝓝 p, z ∈ U := hU.mem_nhds hp
  have hzero : (fun z => deriv (deriv F) z - (6 * F z ^ 2 - 6*z)) =ᶠ[𝓝[≠] p] 0 := by
    filter_upwards [he, he.nhdsNE_deriv.nhdsNE_deriv, (hf p hp).eventually_analyticAt,
      hmem.filter_mono nhdsWithin_le_nhds] with z hz hdz haz hzU
    simp only [Pi.zero_apply]
    rw [hdz, hz, hode z hzU haz]
    ring
  have hc : ContinuousAt (fun z => deriv (deriv F) z - (6 * F z ^ 2 - 6*z)) p :=
    (ha.deriv.deriv.sub ((analyticAt_const.mul (ha.pow 2)).sub
      (analyticAt_const.mul analyticAt_id))).continuousAt
  have heq := (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hzero
  exact sub_eq_zero.mp heq.eq_of_nhds

/-- Normalization supplies a canonical actual meromorphic function, retains
all analytic germs, and preserves the actual normalized PI equation. -/
theorem canonical_pi_representative {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U)
    (hode : ∀ z ∈ U, AnalyticAt ℂ f z → deriv (deriv f) z = 6 * f z ^ 2 - 6*z) :
    MeromorphicNFOn (toMeromorphicNFOn f U) U ∧
    (∀ p ∈ U, AnalyticAt ℂ f p → toMeromorphicNFOn f U =ᶠ[𝓝 p] f) ∧
    (∀ p ∈ U, AnalyticAt ℂ (toMeromorphicNFOn f U) p →
      deriv (deriv (toMeromorphicNFOn f U)) p = 6 * toMeromorphicNFOn f U p ^ 2 - 6*p) :=
  ⟨meromorphicNFOn_toMeromorphicNFOn f U,
    fun _ hp ha => normalize_eq_germ_at_analytic hf hp ha,
    fun _ hp ha => normalize_pi_ode hU hf hode hp ha⟩

end WP.Analysis.MeromorphicContinuation
