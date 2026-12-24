import Papers.WP.Proof.Statements.Basic

/-! An ordinary analytic-combinatorics specification ONLY. This declaration is a
Prop definition, with no inhabitant and no admission. Root source review must
precede registering any classical theorem of this type. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP Set Filter
open scoped Topology

def OrdinarySingularInverseCompositionTarget : Prop :=
  ∀ (φ Y:ℂ→ℂ) (R τ:ℝ), 0<τ → τ<R →
    AnalyticOnNhd ℂ φ (Metric.ball 0 R) →
    (∀ n:ℕ, (WP.coeff φ n).im=0 ∧ 0≤(WP.coeff φ n).re) →
    0<(WP.coeff φ 0).re → 0<(WP.coeff φ 1).re → 0<(WP.coeff φ 2).re →
    φ (τ:ℂ)=(τ:ℂ)*deriv φ (τ:ℂ) →
    0<(φ (τ:ℂ)).re → 0<(iteratedDeriv 2 φ (τ:ℂ)).re →
    AnalyticAt ℂ Y 0 → Y 0=0 →
    (∀ᶠ z:ℂ in 𝓝 0, Y z=z*φ (Y z)) →
    ∀ ψ:ℂ→ℂ, Differentiable ℂ ψ → deriv ψ (τ:ℂ)≠0 →
      Tendsto (fun n:ℕ =>
        ((τ/(φ (τ:ℂ)).re:ℝ):ℂ)^n * WP.coeff (fun z=>ψ (Y z)) n /
          (deriv ψ (τ:ℂ) *
            ((Real.sqrt (2*(φ (τ:ℂ)).re/(iteratedDeriv 2 φ (τ:ℂ)).re)/
              (2*Real.sqrt Real.pi):ℝ):ℂ) *
            (((n:ℝ)^(-3/2:ℝ):ℝ):ℂ))) atTop (𝓝 1)

end WP.V5.Brownian.BC.CoefficientRoot
