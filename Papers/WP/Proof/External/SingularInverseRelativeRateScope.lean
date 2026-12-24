import Mathlib

/-! Uninhabited universal source-review candidate ONLY. No theorem or admission.
No WP/BC/PsiTheory object, no assumed rate or Delta-domain conclusion as a field.
-/
noncomputable section
set_option autoImplicit false
namespace SingularInverseRelativeRateCandidate
open Set Filter
open scoped Topology

def ExactTarget : Prop :=
  ∀ (φ Y : ℂ → ℂ) (R τ : ℝ), 0 < τ → τ < R →
    AnalyticOnNhd ℂ φ (Metric.ball 0 R) →
    (∀ n : ℕ,
      (iteratedDeriv n φ 0 / (n.factorial : ℂ)).im = 0 ∧
      0 ≤ (iteratedDeriv n φ 0 / (n.factorial : ℂ)).re) →
    0 < (φ 0).re → 0 < (deriv φ 0).re → 0 < (iteratedDeriv 2 φ 0 / 2).re →
    φ (τ : ℂ) = (τ : ℂ) * deriv φ (τ : ℂ) →
    0 < (φ (τ : ℂ)).re → 0 < (iteratedDeriv 2 φ (τ : ℂ)).re →
    AnalyticAt ℂ Y 0 → Y 0 = 0 →
    (∀ᶠ z : ℂ in 𝓝 0, Y z = z * φ (Y z)) →
    ∀ ψ : ℂ → ℂ, Differentiable ℂ ψ → deriv ψ (τ : ℂ) ≠ 0 →
      let ρ : ℝ := τ / (φ (τ : ℂ)).re
      let A : ℂ := deriv ψ (τ : ℂ) *
        ((Real.sqrt (2 * (φ (τ : ℂ)).re / (iteratedDeriv 2 φ (τ : ℂ)).re) /
          (2 * Real.sqrt Real.pi) : ℝ) : ℂ)
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
        ‖(ρ : ℂ)^n * (iteratedDeriv n (fun z => ψ (Y z)) 0 / (n.factorial : ℂ)) /
          (A * (Real.rpow (n : ℝ) (-3 / 2 : ℝ) : ℂ)) - 1‖ ≤ C / (n : ℝ)

end SingularInverseRelativeRateCandidate
