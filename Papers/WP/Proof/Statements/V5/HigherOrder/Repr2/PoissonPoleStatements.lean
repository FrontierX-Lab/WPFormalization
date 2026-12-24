import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.PoissonPoleDefinitions
import Papers.WP.Proof.HigherOrder.V5LegacyPoleCancellationComplete
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
import Papers.WP.Proof.Volumes.LocalComparisonModel

/-! Uncorrected Gaussian coefficients and their actual Poisson formal quotient
are kept separate from the marked extraction coefficients. The local model in
the integral is produced with its exact real trace, not assumed as an interface. -/
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Repr2
open WP WP.HigherOrder

/-- All clauses of the first three pole cancellations, including the actual
central model integral, the fixed-j principal pole and the final h inverse scale. -/
theorem poisson_pole_cancellation_complete (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (∃ A₀ C H : ℝ, 1 ≤ A₀ ∧ 0 < C ∧ 1 < H ∧
      ∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          let h : ℝ := complexity g p
          let M := min h (k:ℝ)
          let T := Real.sqrt (A₀*Real.log h)
          ∃ J : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k 0 x (16*T) J ∧
            ‖(∫ t : ℝ in (-T)..T, J ((t:ℂ)*Complex.I))/(2*Real.pi:ℂ)-
              (((1/Real.sqrt (2*Real.pi))*
                (1+∑ j ∈ Finset.Icc 1 3,
                  WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j):ℝ):ℂ)‖ ≤
                C*(1/M^4+1/h^2)) ∧
    (∀ j : ℕ, 1 ≤ j →
      (fun x : ℝ => WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x-
        PowerSeries.coeff j poissonStirlingSeries*Real.rpow (Psi x) (-(j:ℝ)))
        =O[𝓝[>] (0:ℝ)] (fun x => Real.rpow (Psi x) (1-(j:ℝ)))) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < xCritical ∧
      ∀ x ∈ Ioo (xCritical-η) xCritical,
        |WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x| ≤ C ∧
        |uncorrectedPoissonQuotient p j x| ≤ C) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∃ C : ℝ, 0 < C ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical,
        |uncorrectedPoissonQuotient p j x| ≤ C*(1+Real.rpow (Psi x) (1-(j:ℝ)))) ∧
      (∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
        1 ≤ (complexity g p:ℝ)*Psi x →
          |uncorrectedPoissonQuotient p j x/(complexity g p:ℝ)^j| ≤
            C/(complexity g p:ℝ))) ∧
    (∀ g k : ℕ, Stable g p →
      Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        1/(min (complexity g p:ℝ) (k:ℝ))^4 ≤ 1/(complexity g p:ℝ)) := by
  exact WP.HigherOrder.V5.poisson_pole_cancellation_complete_proved P p hp

end WP.V5.Task2.HigherOrder.Repr2
