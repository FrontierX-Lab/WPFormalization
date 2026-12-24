import Mathlib
import Papers.WP.Proof.HigherOrder.V5PoissonCentralTailComplete
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.PoissonTaylorRemainder
import Papers.WP.Proof.Statements.Volumes

/-! The retained Taylor remainder is an exact difference of actual coefficient
operators. Every inequality below is a theorem conclusion, not a bound assumed
for a free remainder. K may exceed the coefficient index k. -/
noncomputable section
open Set
namespace WP.V5.Task2.HigherOrder.Repr2
open WP WP.HigherOrder

/-- Remainder after retaining the Taylor terms of degrees 0 through 2K+1. -/
def actualPoissonTaylorTail (f : ℂ × ℂ → ℂ) (h k K : ℕ) : ℂ :=
  let ν : ℂ := (k:ℂ)/(h:ℂ)
  poissonCoefficientOperator h k (fun u => f (u,ν))-
    poissonCoefficientOperator h k
      (poissonTaylorPolynomial (fun u => f (u,ν)) ν (2*K+2))

/-- The explicit Fourier moment in the source remainder chain. -/
def poissonTailFourierMoment (k K : ℕ) (c : ℝ) : ℝ :=
  ∫ θ : ℝ in (-Real.pi)..Real.pi,
    |θ|^(2*K+2)*Real.exp (-c*(k:ℝ)*θ^2)

/-- Constants depend only on the fixed polydisk. No additional K<=k restriction
is introduced, and at k=0 the actual difference vanishes by evaluation. -/
theorem poisson_central_tail_complete (R : ℝ) (hR : 0 < R) :
    ∃ ν₀ r₀ c C C₁ C₂ : ℝ,
      0 < ν₀ ∧ 0 < r₀ ∧ r₀ < R/2 ∧ 2*ν₀ < r₀/2 ∧
      0 < c ∧ 0 < C ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ f : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ f (Metric.ball 0 R ×ˢ Metric.ball 0 R) →
        (∀ z ∈ Metric.ball 0 R ×ˢ Metric.ball 0 R, ‖f z‖ ≤ 1) →
        ∀ h k K : ℕ, 1 ≤ h → 2*K ≤ h → (k:ℝ)/(h:ℝ) ≤ ν₀ →
          (1 ≤ k →
            let ν : ℝ := (k:ℝ)/(h:ℝ)
            ‖actualPoissonTaylorTail f h k K‖ ≤
              C/r₀^(2*K+2)/(poissonCenter k)*ν^(2*K+2)*poissonTailFourierMoment k K c ∧
            C/r₀^(2*K+2)/(poissonCenter k)*ν^(2*K+2)*poissonTailFourierMoment k K c ≤
              C₁^(K+1)*((K+1).factorial:ℝ)*ν^(K+1)/(h:ℝ)^(K+1) ∧
            C₁^(K+1)*((K+1).factorial:ℝ)*ν^(K+1)/(h:ℝ)^(K+1) ≤
              C₂^(K+1)*((K+1).factorial:ℝ)/(h:ℝ)^(K+1)) ∧
          (k = 0 → actualPoissonTaylorTail f h k K = 0) := by
  exact WP.HigherOrder.V5.poisson_central_tail_complete_proved R hR

end WP.V5.Task2.HigherOrder.Repr2
