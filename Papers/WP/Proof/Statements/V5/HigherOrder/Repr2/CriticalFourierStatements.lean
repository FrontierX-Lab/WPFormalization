import Mathlib
import Papers.WP.Proof.Analysis.V5CriticalFourierComplete
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.ConvolutionDefinitions
import Papers.WP.Proof.Statements.Volumes

/-! The source's complete actual Fourier bounds. One common critical arc and
outer constant precede every epsilon and convolution power. The final two
clauses concern the actual marked generating functions, not a free law. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WP.V5.Task2.HigherOrder.Repr2
open WP

def planarCircleRatio (P : PsiTheory) (x θ : ℝ) : ℝ :=
  ‖universalV P ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))/universalV P (x:ℂ)‖

def markedCircleRatio (P : PsiTheory) (g p : ℕ) (x θ : ℝ) : ℝ :=
  ‖iteratedDeriv p (Phi P g) ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))/
    iteratedDeriv p (Phi P g) (x:ℂ)‖

/-- Exact critical rescaling, explicit outer integral and uniform vanishing,
plus compact/origin Gaussian bounds for the genuine marked characteristic law. -/
theorem critical_fourier_complete (P : PsiTheory) :
    (∃ δ ε₀ Cδ : ℝ, 0 < δ ∧ δ < Real.pi ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 0 < Cδ ∧
      Cδ*Real.sqrt ε₀ < 1 ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, |θ| ≤ δ →
        planarCircleRatio P (xCritical*(1-ε)) θ ≤
          Real.rpow (1+θ^2/(4*ε^2)) (-1/8:ℝ)) ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
        planarCircleRatio P (xCritical*(1-ε)) θ ≤ Cδ*Real.sqrt ε) ∧
      (∀ h : ℕ, 16 ≤ h → ∀ t : ℝ,
        Real.rpow (1+t^2/(4*(h:ℝ))) (-(h:ℝ)/8) ≤
          Real.rpow (1+t^2/64) (-2:ℝ)) ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p → 16 ≤ complexity g p →
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ t : ℝ,
          |ε*t/Real.sqrt (complexity g p:ℝ)| ≤ δ →
          markedCircleRatio P g p (xCritical*(1-ε))
            (ε*t/Real.sqrt (complexity g p:ℝ)) ≤ Real.rpow (1+t^2/64) (-2:ℝ)) ∧
      (∀ h : ℕ, 16 ≤ h → ∀ ε ∈ Ioc (0:ℝ) ε₀,
        IntegrableOn (fun θ : ℝ => planarCircleRatio P (xCritical*(1-ε)) θ^h)
          {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} ∧
        Real.sqrt (h:ℝ)/ε*
          (∫ θ in {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi},
            planarCircleRatio P (xCritical*(1-ε)) θ^h) ≤
          2*Real.pi*Real.sqrt (h:ℝ)*Cδ^h*Real.rpow ε ((h:ℝ)/2-1)) ∧
      (∀ ζ : ℝ, 0 < ζ → ∃ H : ℕ, 16 ≤ H ∧ ∀ h : ℕ, H ≤ h →
        ∀ ε ∈ Ioc (0:ℝ) ε₀,
          2*Real.pi*Real.sqrt (h:ℝ)*Cδ^h*Real.rpow ε ((h:ℝ)/2-1) ≤ ζ)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → b < xCritical →
      ∃ c : ℝ, 0 < c ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
        ∀ x ∈ Icc a b, ∀ θ : ℝ, |θ| ≤ Real.pi →
          markedCircleRatio P g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*θ^2)) ∧
    (∃ η c : ℝ, 0 < η ∧ η < xCritical ∧ 0 < c ∧
      ∀ g p : ℕ, 1 ≤ p → Stable g p → ∀ x ∈ Ioo (0:ℝ) η,
        ∀ θ : ℝ, |θ| ≤ Real.pi →
          markedCircleRatio P g p x θ ≤ Real.exp (-c*(complexity g p:ℝ)*x*θ^2)) := by
  exact WP.Analysis.V5.critical_fourier_complete_proved P

end WP.V5.Task2.HigherOrder.Repr2
