import Papers.WP.Proof.Analysis.Painleve.MirrorEnergyCoordinates
import Papers.WP.Proof.Analysis.Painleve.PhysicalMirrorSolution

noncomputable section
namespace WP.Analysis.PainleveMirror

/-- Energy-controlled original PI Cauchy data admit a uniformly sized actual
meromorphic solution, with the same two Cauchy data and a strict returning bound
on the complete inner circle. -/
theorem exists_meromorphic_disk_of_scaled_energy (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z₀ a v : ℂ,
      ‖z₀‖ ≤ B → ‖a‖ = (s ^ 2)⁻¹ → ‖energy z₀ a v‖ * s ^ 2 ≤ E →
      ∃ U : ℂ → ℂ,
        MeromorphicOn U (Metric.ball z₀ (4*s)) ∧ AnalyticAt ℂ U z₀ ∧
        U z₀ = a ∧ deriv U z₀ = v ∧
        (∀ z ∈ Metric.ball z₀ (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6 * U z ^ 2 - 6 * z) ∧
        ∀ z : ℂ, dist z z₀ = 3*s → ‖U z‖ < (s ^ 2)⁻¹ := by
  have hC : 0 ≤ 9 * B + E / 2 + 3 := by positivity
  obtain ⟨s₁, hs₁, hsolution⟩ := exists_uniform_meromorphic_disk B (9*B+E/2+3) hB hC
  refine ⟨min s₁ 1, lt_min hs₁ (by norm_num), ?_⟩
  intro s hs hsmall z₀ a v hz₀ ha henergy
  have hs₁' : s ≤ 1 := hsmall.trans (min_le_right _ _)
  obtain ⟨w₀, hT, hQ, hvalue, hvelocity⟩ :=
    exists_scaled_initial_data hs hs₁' ha hz₀ henergy
  obtain ⟨ht, _hq, hi, hd, _hqd, hmer, hode, hcircle⟩ :=
    hsolution s hs (hsmall.trans (min_le_left _ _)) z₀ hz₀ w₀ hT.le hQ
  have hz : z₀ ∈ Metric.ball z₀ (4*s) := Metric.mem_ball_self (by positivity)
  have htn : physicalTheta s z₀ (scaledSolution s z₀ w₀) z₀ ≠ 0 := by
    rw [hi.1]
    apply mul_ne_zero
    · exact_mod_cast hs.ne'
    · exact norm_ne_zero_iff.mp (by rw [hT]; norm_num)
  refine ⟨physicalSolution s z₀ w₀, hmer, toPainleve_analytic (ht z₀ hz) htn,
    ?_, ?_, hode, hcircle⟩
  · change physicalTheta s z₀ (scaledSolution s z₀ w₀) z₀ ^ (-2 : ℤ) = a
    rw [hi.1]
    exact hvalue
  · change deriv (toPainleve (physicalTheta s z₀ (scaledSolution s z₀ w₀))) z₀ = v
    rw [(hasDerivAt_toPainleve (hd z₀ hz) htn).deriv, hi.1, hi.2]
    exact hvelocity

end WP.Analysis.PainleveMirror
