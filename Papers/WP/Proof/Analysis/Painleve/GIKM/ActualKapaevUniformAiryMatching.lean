import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevUniformTurningChart
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAirySaddleAssembly

/-! Uniform matching at an original turning circle for the combined local piece. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set
open ActualAiry PainleveInfinityActual
open scoped Matrix.Norms.Elementwise

/-- A fixed scaled circumference lies in the actual turning chart, and the
combined saddle–Airy comparison has its original uniform first matching term. -/
theorem exists_kapaevAirySaddle_uniform_circle_matching :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a : ℝ, 1 / ρ ≤ a →
      ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = kapaevAiryCoordinate a ∧
        Metric.closedBall (0 : ℂ) (ρ * a) ⊆ e.source ∧
        ∀ (σ u : ℂ), ‖u‖ = ρ * a → u ∈ slitPlane →
          kapaevAiryCoordinate a u ∈ normalizedAiryDomain →
          ‖kapaevAirySaddleNormalizedLocalModel a σ u -
              (1 - kapaevAiryCoordinate a u ^ (-3 / 2 : ℂ) • airyFirstMatrixCoefficient)‖ ≤
            airySectorErrorConstant (Real.pi / 3) / (9 * ρ ^ 3 * a ^ 5) := by
  obtain ⟨r, hr, hrOne, hChart⟩ := exists_uniform_kapaevAiry_turning_chart
  let ρ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρOne : ρ ≤ 1 := by dsimp [ρ]; linarith
  refine ⟨ρ, hρ, hρOne, ?_⟩
  intro a hTail
  have hA : 0 < a := (by positivity : 0 < 1 / ρ).trans_le hTail
  have haOne : 1 ≤ a := ((one_le_div₀ hρ).mpr hρOne).trans hTail
  obtain ⟨e, he, hBall⟩ := hChart a hA
  refine ⟨e, he, ?_, ?_⟩
  · intro u hu
    apply hBall
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hu).trans_lt
      (mul_lt_mul_of_pos_right (by dsimp [ρ]; linarith) hA)
  · intro σ u hu hSlit hRay
    have hRadius : 1 ≤ ‖u‖ := by
      rw [hu, mul_comm]
      exact (div_le_iff₀ hρ).mp hTail
    have hDisk : ‖u‖ ≤ a := by
      rw [hu]
      exact mul_le_of_le_one_left hA.le hρOne
    have hLarge : 1 ≤ 9 * a ^ 2 * ‖u‖ ^ 3 := by
      have hA₂ : 1 ≤ a ^ 2 := one_le_pow₀ haOne
      have hU₃ : 1 ≤ ‖u‖ ^ 3 := one_le_pow₀ hRadius
      nlinarith only [mul_le_mul hA₂ hU₃ (by norm_num : 0 ≤ (1 : ℝ)) (sq_nonneg a)]
    refine (kapaevAirySaddleLocalModel_matching hA σ hSlit hDisk hLarge hRay).trans_eq ?_
    rw [hu]
    congr 1
    ring

end WP.Analysis.PainleveKapaevSaddleActual
