import Papers.WP.Proof.Analysis.V5CriticalOuterIntegral
import Papers.WP.Proof.Analysis.V5ActualMarkedGaussian

noncomputable section
namespace WP.Analysis.V5
open Set MeasureTheory

theorem critical_fourier_complete_proved (P : PsiTheory) :
    (∃ δ ε₀ Cδ : ℝ, 0 < δ ∧ δ < Real.pi ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 0 < Cδ ∧
      Cδ*Real.sqrt ε₀ < 1 ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, |θ| ≤ δ →
        actualPlanarCircleRatio P (xCritical*(1-ε)) θ ≤
          Real.rpow (1+θ^2/(4*ε^2)) (-1/8:ℝ)) ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
        actualPlanarCircleRatio P (xCritical*(1-ε)) θ ≤ Cδ*Real.sqrt ε) ∧
      (∀ h : ℕ, 16 ≤ h → ∀ t : ℝ,
        Real.rpow (1+t^2/(4*(h:ℝ))) (-(h:ℝ)/8) ≤
          Real.rpow (1+t^2/64) (-2:ℝ)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → 16 ≤ complexity g p →
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ t : ℝ,
          |ε*t/Real.sqrt (complexity g p:ℝ)| ≤ δ →
          actualMarkedCircleRatio P g p (xCritical*(1-ε))
            (ε*t/Real.sqrt (complexity g p:ℝ)) ≤ Real.rpow (1+t^2/64) (-2:ℝ)) ∧
      (∀ h : ℕ, 16 ≤ h → ∀ ε ∈ Ioc (0:ℝ) ε₀,
        IntegrableOn (fun θ : ℝ => actualPlanarCircleRatio P (xCritical*(1-ε)) θ^h)
          {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} ∧
        Real.sqrt (h:ℝ)/ε*
          (∫ θ in {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi},
            actualPlanarCircleRatio P (xCritical*(1-ε)) θ^h) ≤
          2*Real.pi*Real.sqrt (h:ℝ)*Cδ^h*Real.rpow ε ((h:ℝ)/2-1)) ∧
      (∀ ζ : ℝ, 0 < ζ → ∃ H : ℕ, 16 ≤ H ∧ ∀ h : ℕ, H ≤ h →
        ∀ ε ∈ Ioc (0:ℝ) ε₀,
          2*Real.pi*Real.sqrt (h:ℝ)*Cδ^h*Real.rpow ε ((h:ℝ)/2-1) ≤ ζ)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c : ℝ, 0 < c ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
        ∀ x ∈ Icc a b, ∀ θ : ℝ, |θ| ≤ Real.pi →
          actualMarkedCircleRatio P g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*θ^2)) ∧
    (∃ η c : ℝ, 0 < η ∧ η < xCritical ∧ 0 < c ∧
      ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ x ∈ Ioo (0:ℝ) η,
        ∀ θ : ℝ, |θ| ≤ Real.pi →
          actualMarkedCircleRatio P g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*x*θ^2)) := by
  refine ⟨?_,actual_marked_compact_gaussian P,actual_marked_origin_gaussian P⟩
  obtain ⟨δ,ε₀,C,hδ,hδπ,hε₀,hεhalf,hC,hq,hsmall,hout,hmarked⟩ := critical_fourier_common_arcs P
  refine ⟨δ,ε₀,C,hδ,hδπ,hε₀,hεhalf,hC,hq,hsmall,hout,critical_power_envelope,hmarked,?_,
    critical_outer_uniform_vanishing C ε₀ hC hε₀ hq⟩
  intro h _hh ε hε
  exact critical_outer_integral P δ ε C h hε.1 (hε.2.trans_lt hεhalf) hC
    (hout ε hε)

end WP.Analysis.V5
