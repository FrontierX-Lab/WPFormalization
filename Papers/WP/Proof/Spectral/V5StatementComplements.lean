import Papers.WP.Proof.Spectral.CriticalDeepCheck
import Papers.WP.Proof.Spectral.V5MultiplierStatements
import Papers.WP.Proof.Spectral.MultiplierExistence
import Papers.WP.Proof.Spectral.V5NumericalStatements
import Papers.WP.Proof.Spectral.Scalar.SeparatingTailDomain

/-! Statement complements from the short-curve review.
The multiplier and full numerical deep-check goals have direct proofs.
The separating-tail goal follows from the same uniform elementary budget. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalReviewFixes
open Set Filter Real
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- A normalized even smooth bump constructs the original admissible multiplier. -/
theorem huang_multiplier_exists : Nonempty HuangMultiplier := by
  exact WP.V5.Spectral.MultiplierExistence.huang_multiplier_nonempty

/-- Every component of source Equation J.34, including both separate summand
bounds, their limits and the common uniform eventual strict absorption bound.
The constants and quantifiers are precisely those of the critical envelope. -/
theorem critical_deep_check_full
    (M θ : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    Tendsto
      (fun g : ℝ => M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64))
      atTop (𝓝 0) ∧
    Tendsto
      (fun g : ℝ => M ^ 2 * (θ * log g + log 2) / log (64 * M * sqrt g))
      atTop (𝓝 (2 * M ^ 2 * θ)) ∧
    ∀ᶠ g : ℝ in atTop, ∀ s t : ℝ,
      1 ≤ s → s ≤ M * sqrt g → 1 ≤ t → t ≤ g ^ θ →
      s * WP.V5.Spectral.criticalDeepExponent g s t / (g * log (64 * s)) =
        s * (4 * t * log g + 3 * t * log 4) / (g * log (64 * s)) +
          s ^ 2 * log (2 * t) / (g * log (64 * s)) ∧
      s * (4 * t * log g + 3 * t * log 4) / (g * log (64 * s)) ≤
        M * sqrt g * g ^ θ * (4 * log g + 3 * log 4) / (g * log 64) ∧
      s ^ 2 * log (2 * t) / (g * log (64 * s)) ≤
        M ^ 2 * (θ * log g + log 2) / log (64 * M * sqrt g) ∧
      s * WP.V5.Spectral.criticalDeepExponent g s t / (g * log (64 * s)) < 1 / 128 := by
  exact WP.V5.CriticalDeepCheck.critical_deep_check_full_proved M θ hM hθ hquarter hsmall

/-- The independent source domain for the separating tail, for which t=r>=1
and D=r=t (appH lines265--274). It includes t=1. It does not introduce a
complexity-zero carrier. The companion frozen theorem keeps the carrier m>=1
scope and D=max(m,R+1). Both use the identical factorial index and cutoff. -/
theorem critical_tail_domain_separating
    (M θ : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∀ᶠ g : ℕ in atTop, 3 ≤ g ∧ ∀ n t : ℕ, 1 ≤ t →
      (n + 1 : ℝ) ≤ M * sqrt g → (t : ℝ) ≤ (g : ℝ) ^ θ →
      128 * t * (n + 1) ≤ g ∧
      g ≤ factorialIndex g n ∧ factorialIndex g n ≤ 3 * g ∧
      g ≤ factorialIndex g n - t + 1 ∧
      t ≤ tailCutoff g n ∧
      (factorialIndex g n : ℝ) / (128 * (n + 1 : ℝ)) ≤ (tailCutoff g n : ℝ) ∧
      tailCutoff g n ≤ factorialIndex g n / 2 := by
  exact WP.V5.Stage1.CriticalMovingNumerics.critical_separating_tail_domain_proved M θ hM hθ hquarter hsmall

end WP.V5.Task2.CriticalReviewFixes
