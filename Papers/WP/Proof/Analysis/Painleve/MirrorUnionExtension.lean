import Papers.WP.Proof.Analysis.Painleve.MirrorNormalDisk
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace WP.Analysis.PainleveMirror
open Set Filter
open scoped Topology

/-- Uniform actual extension of a canonical meromorphic PI solution on an open
convex old domain. The old function is preserved at every point, including poles,
and the entire returning circle consists of analytic points with smaller norm. -/
theorem exists_uniform_union_extension (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (D : Set ℂ) (u : ℂ → ℂ) (p : ℂ),
      IsOpen D → Convex ℝ D → p ∈ D → MeromorphicNFOn u D →
      (∀ z ∈ D, AnalyticAt ℂ u z → deriv (deriv u) z = 6*u z^2-6*z) →
      ‖p‖ ≤ B → AnalyticAt ℂ u p → ‖u p‖ = (s^2)⁻¹ →
      ‖energy p (u p) (deriv u p)‖ * s^2 ≤ E →
      ∃ U : ℂ → ℂ,
        MeromorphicNFOn U (D ∪ Metric.ball p (4*s)) ∧ EqOn U u D ∧
        (∀ z ∈ D ∪ Metric.ball p (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6*U z^2-6*z) ∧
        ∀ z : ℂ, dist z p = 3*s → AnalyticAt ℂ U z ∧ ‖U z‖ < ‖u p‖ := by
  obtain ⟨s₀, hs₀, hlocal⟩ := exists_uniform_normal_continuation_of_germ B E hB hE
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hsmall D u p hD hDc hp hu hode hpB hau hnorm henergy
  have hode' : ∀ᶠ z in 𝓝 p, deriv (deriv u) z = 6*u z^2-6*z := by
    filter_upwards [hD.mem_nhds hp, hau.eventually_analyticAt] with z hz haz
    exact hode z hz haz
  obtain ⟨v, hv, _hav, he, hvode, hcircle⟩ :=
    hlocal s hs hsmall p u hpB hau hode' hnorm henergy
  have hpball : p ∈ Metric.ball p (4*s) := Metric.mem_ball_self (by positivity)
  have hglue := MeromorphicContinuation.glue_from_common_germ hD Metric.isOpen_ball
    (hDc.inter (convex_ball p (4*s))).isPreconnected ⟨hp,hpball⟩ hu hv he.symm hode hvode
  refine ⟨MeromorphicContinuation.glue D u v, hglue.1, hglue.2.1, hglue.2.2.2, ?_⟩
  intro z hz
  have hzball : z ∈ Metric.ball p (4*s) := by simp only [Metric.mem_ball, hz]; linarith
  have hfg : EqOn u v (D ∩ Metric.ball p (4*s)) :=
    MeromorphicContinuation.eqOn_of_germ (fun _ hw => hu hw.1) (fun _ hw => hv hw.2)
      (hDc.inter (convex_ball p (4*s))).isPreconnected ⟨hp,hpball⟩ he.symm
  have hgerm := MeromorphicContinuation.glue_germ_right Metric.isOpen_ball hfg hzball
  refine ⟨(analyticAt_congr hgerm).mpr (hcircle z hz).1, ?_⟩
  rw [hgerm.eq_of_nhds]
  exact (hcircle z hz).2

/-- The same exact union extension with the natural finite-path energy bound.
This does not posit any previously unconstructed continuation path. -/
theorem exists_uniform_union_extension_of_path_energy (B K L : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (D : Set ℂ) (u : ℂ → ℂ) (p : ℂ),
      IsOpen D → Convex ℝ D → p ∈ D → MeromorphicNFOn u D →
      (∀ z ∈ D, AnalyticAt ℂ u z → deriv (deriv u) z = 6*u z^2-6*z) →
      ‖p‖ ≤ B → AnalyticAt ℂ u p → ‖u p‖ = (s^2)⁻¹ →
      ‖energy p (u p) (deriv u p)‖ ≤ K + 12*L*‖u p‖ →
      ∃ U : ℂ → ℂ,
        MeromorphicNFOn U (D ∪ Metric.ball p (4*s)) ∧ EqOn U u D ∧
        (∀ z ∈ D ∪ Metric.ball p (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6*U z^2-6*z) ∧
        ∀ z : ℂ, dist z p = 3*s → AnalyticAt ℂ U z ∧ ‖U z‖ < ‖u p‖ := by
  obtain ⟨s₁, hs₁, h⟩ := exists_uniform_union_extension B (K+12*L) hB (by positivity)
  refine ⟨min s₁ 1, lt_min hs₁ (by norm_num), ?_⟩
  intro s hs hsmall D u p hD hDc hp hu hode hpB hau hnorm henergy
  exact h s hs (hsmall.trans (min_le_left _ _)) D u p hD hDc hp hu hode hpB hau hnorm
    (scaled_energy_of_path_bound hs (hsmall.trans (min_le_right _ _)) hK hnorm henergy)

end WP.Analysis.PainleveMirror
