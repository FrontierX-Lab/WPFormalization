import Papers.WP.Proof.Analysis.Painleve.MirrorEnergyContinuation

noncomputable section
namespace WP.Analysis.PainleveMirror
open Filter
open scoped Topology

/-- The energy bound obtained by integrating H'=12u along a path of length at
most L gives the scale-invariant bound used by the mirror construction. -/
theorem scaled_energy_of_path_bound {z a v : ℂ} {s K L : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hK : 0 ≤ K)
    (ha : ‖a‖ = (s ^ 2)⁻¹)
    (henergy : ‖energy z a v‖ ≤ K + 12 * L * ‖a‖) :
    ‖energy z a v‖ * s ^ 2 ≤ K + 12 * L := by
  have hsq : s ^ 2 ≤ 1 := by nlinarith
  calc
    _ ≤ (K + 12 * L * ‖a‖) * s ^ 2 := by gcongr
    _ = K * s ^ 2 + 12 * L := by rw [ha]; field_simp
    _ ≤ K + 12 * L := by nlinarith

/-- The actual meromorphic continuation of a PI germ under the natural
energy control supplied by a bounded finite path. L is an ordinary numerical
bound here; no analytic continuation along an unconstructed path is assumed. -/
theorem exists_uniform_continuation_of_path_energy (B K L : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (p : ℂ) (u : ℂ → ℂ),
      ‖p‖ ≤ B → AnalyticAt ℂ u p →
      (∀ᶠ z in 𝓝 p, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) →
      ‖u p‖ = (s ^ 2)⁻¹ →
      ‖energy p (u p) (deriv u p)‖ ≤ K + 12 * L * ‖u p‖ →
      ∃ U : ℂ → ℂ,
        MeromorphicOn U (Metric.ball p (4*s)) ∧ AnalyticAt ℂ U p ∧
        U =ᶠ[𝓝 p] u ∧
        (∀ z ∈ Metric.ball p (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6 * U z ^ 2 - 6 * z) ∧
        ∀ z : ℂ, dist z p = 3*s → ‖U z‖ < ‖u p‖ := by
  obtain ⟨s₁, hp, h⟩ := exists_uniform_meromorphic_continuation_of_germ B (K+12*L) hB (by positivity)
  refine ⟨min s₁ 1, lt_min hp (by norm_num), ?_⟩
  intro s hs hsmall p u hpB hu hode hnorm henergy
  exact h s hs (hsmall.trans (min_le_left _ _)) p u hpB hu hode hnorm
    (scaled_energy_of_path_bound hs (hsmall.trans (min_le_right _ _)) hK hnorm henergy)

end WP.Analysis.PainleveMirror
