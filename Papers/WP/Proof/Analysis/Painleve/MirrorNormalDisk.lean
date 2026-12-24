import Papers.WP.Proof.Analysis.Painleve.MeromorphicPiGluing
import Papers.WP.Proof.Analysis.Painleve.MirrorEnergyPathBound

noncomputable section
namespace WP.Analysis.PainleveMirror
open Filter
open scoped Topology

/-- Energy-controlled original PI Cauchy data admit a uniformly sized actual
meromorphic solution, with the same two Cauchy data and a strict returning bound
on the complete inner circle. -/
theorem exists_normal_form_disk_of_scaled_energy (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z₀ a v : ℂ,
      ‖z₀‖ ≤ B → ‖a‖ = (s ^ 2)⁻¹ → ‖energy z₀ a v‖ * s ^ 2 ≤ E →
      ∃ U : ℂ → ℂ,
        MeromorphicNFOn U (Metric.ball z₀ (4*s)) ∧ AnalyticAt ℂ U z₀ ∧
        U z₀ = a ∧ deriv U z₀ = v ∧
        (∀ z ∈ Metric.ball z₀ (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6 * U z ^ 2 - 6 * z) ∧
        ∀ z : ℂ, dist z z₀ = 3*s → AnalyticAt ℂ U z ∧ ‖U z‖ < (s ^ 2)⁻¹ := by
  have hC : 0 ≤ 9 * B + E / 2 + 3 := by positivity
  obtain ⟨s₁, hs₁, hsolution⟩ := exists_uniform_meromorphic_disk B (9*B+E/2+3) hB hC
  obtain ⟨s₂, hs₂, hscaled⟩ := exists_uniform_scaled_solution B (9*B+E/2+3) hB hC
  refine ⟨min (min s₁ s₂) 1, lt_min (lt_min hs₁ hs₂) (by norm_num), ?_⟩
  intro s hs hsmall z₀ a v hz₀ ha henergy
  have hs₁' : s ≤ 1 := hsmall.trans (min_le_right _ _)
  obtain ⟨w₀, hT, hQ, hvalue, hvelocity⟩ :=
    exists_scaled_initial_data hs hs₁' ha hz₀ henergy
  obtain ⟨ht, _hq, hi, hd, _hqd, _hmer, hode, hcircle⟩ :=
    hsolution s hs (((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _))) z₀ hz₀ w₀ hT.le hQ
  have hTcircle := (hscaled s hs
    ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)) z₀ hz₀ w₀ hT.le hQ).2.2.2.2.2
  have hz : z₀ ∈ Metric.ball z₀ (4*s) := Metric.mem_ball_self (by positivity)
  have htn : physicalTheta s z₀ (scaledSolution s z₀ w₀) z₀ ≠ 0 := by
    rw [hi.1]
    apply mul_ne_zero
    · exact_mod_cast hs.ne'
    · exact norm_ne_zero_iff.mp (by rw [hT]; norm_num)
  refine ⟨physicalSolution s z₀ w₀, ht.meromorphicNFOn.zpow, toPainleve_analytic (ht z₀ hz) htn,
    ?_, ?_, hode, ?_⟩
  · change physicalTheta s z₀ (scaledSolution s z₀ w₀) z₀ ^ (-2 : ℤ) = a
    rw [hi.1]
    exact hvalue
  · change deriv (toPainleve (physicalTheta s z₀ (scaledSolution s z₀ w₀))) z₀ = v
    rw [(hasDerivAt_toPainleve (hd z₀ hz) htn).deriv, hi.1, hi.2]
    exact hvelocity
  · intro z hzCircle
    refine ⟨?_, hcircle z hzCircle⟩
    apply toPainleve_analytic (ht z (by simp only [Metric.mem_ball, hzCircle]; linarith))
    change (s : ℂ) * (scaledSolution s z₀ w₀ (scaledCoordinate s z₀ z)).1 ≠ 0
    apply mul_ne_zero
    · exact_mod_cast hs.ne'
    · apply norm_ne_zero_iff.mp
      have hZ : ‖scaledCoordinate s z₀ z‖ = 3 := by
        rw [scaledCoordinate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
          ← dist_eq_norm, hzCircle]
        field_simp
      exact ne_of_gt (lt_trans (by norm_num) (hTcircle _ hZ))

/-- An actual energy-controlled PI germ continues to a uniformly sized
meromorphic disk and has smaller absolute value on its whole inner circle.
The continuation is identified with the original germ, rather than merely
constructing an unrelated solution of the same equation. -/
theorem exists_uniform_normal_continuation_of_germ (B E : ℝ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (p : ℂ) (u : ℂ → ℂ),
      ‖p‖ ≤ B → AnalyticAt ℂ u p →
      (∀ᶠ z in 𝓝 p, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) →
      ‖u p‖ = (s ^ 2)⁻¹ → ‖energy p (u p) (deriv u p)‖ * s ^ 2 ≤ E →
      ∃ U : ℂ → ℂ,
        MeromorphicNFOn U (Metric.ball p (4*s)) ∧ AnalyticAt ℂ U p ∧
        U =ᶠ[𝓝 p] u ∧
        (∀ z ∈ Metric.ball p (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6 * U z ^ 2 - 6 * z) ∧
        ∀ z : ℂ, dist z p = 3*s → AnalyticAt ℂ U z ∧ ‖U z‖ < ‖u p‖ := by
  obtain ⟨s₀, hp, hsolution⟩ := exists_normal_form_disk_of_scaled_energy B E hB hE
  refine ⟨s₀, hp, ?_⟩
  intro s hs hsmall p u hpB hu hode hnorm henergy
  obtain ⟨U, hmer, ha, hvalue, hvelocity, hUode, hcircle⟩ :=
    hsolution s hs hsmall p (u p) (deriv u p) hpB hnorm henergy
  have hUode' : ∀ᶠ z in 𝓝 p, deriv (deriv U) z = 6 * U z ^ 2 - 6 * z := by
    filter_upwards [Metric.ball_mem_nhds p (show 0 < 4*s by positivity),
      ha.eventually_analyticAt] with z hz haz
    exact hUode z hz haz
  refine ⟨U, hmer, ha, eq_germ_of_pi_cauchy_data ha hu hUode' hode hvalue hvelocity,
    hUode, ?_⟩
  intro z hz
  rw [hnorm]
  exact hcircle z hz


end WP.Analysis.PainleveMirror
