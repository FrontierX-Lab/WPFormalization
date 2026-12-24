import Papers.WP.Proof.Analysis.Painleve.PhysicalMirrorCoordinates

noncomputable section
namespace WP.Analysis.PainleveMirror

/-- The actual local meromorphic PI function obtained from the scaled Picard sum. -/
def physicalSolution (s : ℝ) (z₀ : ℂ) (w₀ : MirrorState) : ℂ → ℂ :=
  toPainleve (physicalTheta s z₀ (scaledSolution s z₀ w₀))

/-- A uniform meromorphic disk for all bounded mirror initial data, with a
strictly smaller value on the inner circle. This is an actual local construction;
no global continuation or asymptotic sector is assumed or concluded. -/
theorem exists_uniform_meromorphic_disk (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z₀ : ℂ, ‖z₀‖ ≤ B →
      ∀ w₀ : MirrorState, ‖w₀.1‖ ≤ 1 → ‖w₀.2‖ ≤ C →
        let t := physicalTheta s z₀ (scaledSolution s z₀ w₀)
        let q := physicalXi s z₀ (scaledSolution s z₀ w₀)
        AnalyticOnNhd ℂ t (Metric.ball z₀ (4 * s)) ∧
        AnalyticOnNhd ℂ q (Metric.ball z₀ (4 * s)) ∧
        (t z₀ = (s : ℂ) * w₀.1 ∧ q z₀ = (s : ℂ) ^ (-2 : ℤ) * w₀.2) ∧
        (∀ z ∈ Metric.ball z₀ (4 * s), HasDerivAt t (thetaField z (t z) (q z)) z) ∧
        (∀ z ∈ Metric.ball z₀ (4 * s), HasDerivAt q (xiField z (t z) (q z)) z) ∧
        MeromorphicOn (physicalSolution s z₀ w₀) (Metric.ball z₀ (4 * s)) ∧
        (∀ z ∈ Metric.ball z₀ (4 * s), AnalyticAt ℂ (physicalSolution s z₀ w₀) z →
          deriv (deriv (physicalSolution s z₀ w₀)) z = 6 * physicalSolution s z₀ w₀ z ^ 2 - 6 * z) ∧
        ∀ z : ℂ, dist z z₀ = 3 * s → ‖physicalSolution s z₀ w₀ z‖ < (s ^ 2)⁻¹ := by
  obtain ⟨s₀, hs₀, hscaled⟩ := exists_uniform_scaled_solution B C hB hC
  refine ⟨s₀, hs₀, ?_⟩
  intro s hs hsmall z₀ hz₀ w₀ hT hQ
  obtain ⟨h₀, ha, _hm, hd, _hDrift, hcircle⟩ := hscaled s hs hsmall z₀ hz₀ w₀ hT hQ
  dsimp only
  have ht : AnalyticOnNhd ℂ (physicalTheta s z₀ (scaledSolution s z₀ w₀))
      (Metric.ball z₀ (4 * s)) := fun z hz =>
    physicalTheta_analytic (ha _ (scaledCoordinate_mem hs hz))
  have hq : AnalyticOnNhd ℂ (physicalXi s z₀ (scaledSolution s z₀ w₀))
      (Metric.ball z₀ (4 * s)) := fun z hz =>
    physicalXi_analytic (ha _ (scaledCoordinate_mem hs hz))
  have htd : ∀ z ∈ Metric.ball z₀ (4 * s),
      HasDerivAt (physicalTheta s z₀ (scaledSolution s z₀ w₀))
        (thetaField z (physicalTheta s z₀ (scaledSolution s z₀ w₀) z)
          (physicalXi s z₀ (scaledSolution s z₀ w₀) z)) z := fun z hz =>
    physicalTheta_hasDerivAt hs.ne' (hd _ (scaledCoordinate_mem hs hz))
  have hqd : ∀ z ∈ Metric.ball z₀ (4 * s),
      HasDerivAt (physicalXi s z₀ (scaledSolution s z₀ w₀))
        (xiField z (physicalTheta s z₀ (scaledSolution s z₀ w₀) z)
          (physicalXi s z₀ (scaledSolution s z₀ w₀) z)) z := fun z hz =>
    physicalXi_hasDerivAt hs.ne' (hd _ (scaledCoordinate_mem hs hz))
  refine ⟨ht, hq, ?_, htd, hqd, toPainleve_meromorphic ht, ?_, ?_⟩
  · simp only [physicalTheta, physicalXi, scaledCoordinate, sub_self, zero_div, h₀, and_self]
  · intro z hz hu
    by_cases htz : physicalTheta s z₀ (scaledSolution s z₀ w₀) z = 0
    · have ho := toPainleve_pole_order (ht z hz) htz (htd z hz)
      have hn := hu.meromorphicOrderAt_nonneg
      change 0 ≤ meromorphicOrderAt (toPainleve (physicalTheta s z₀ (scaledSolution s z₀ w₀))) z at hn
      rw [ho] at hn
      have : (0 : ℤ) ≤ -2 := by exact_mod_cast hn
      omega
    · exact toPainleve_ode Metric.isOpen_ball htd hqd hz htz
  · intro z hz
    have hZ : ‖scaledCoordinate s z₀ z‖ = 3 := by
      rw [scaledCoordinate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
        ← dist_eq_norm, hz]
      field_simp
    have hTbig := hcircle (scaledCoordinate s z₀ z) hZ
    have htbig : s < ‖physicalTheta s z₀ (scaledSolution s z₀ w₀) z‖ := by
      simp only [physicalTheta, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      nlinarith
    have hsq : s ^ 2 < ‖physicalTheta s z₀ (scaledSolution s z₀ w₀) z‖ ^ 2 := by nlinarith
    have hpos : 0 < ‖physicalTheta s z₀ (scaledSolution s z₀ w₀) z‖ := hs.trans htbig
    rw [physicalSolution, toPainleve, norm_zpow, zpow_neg, zpow_ofNat]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).2 hsq

end WP.Analysis.PainleveMirror
