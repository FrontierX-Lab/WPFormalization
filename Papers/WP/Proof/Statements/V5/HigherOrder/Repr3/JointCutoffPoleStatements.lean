import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.PoissonPoleDefinitions
import Papers.WP.Proof.HigherOrder.V5JointCutoffPoleComplete

/-! The local-comparison integral and the uncorrected Gaussian model integral
are produced after one common cutoff choice A0. In particular no local-comparison
or model error estimate is assumed as a new hypothesis. The finite central order
Kc and all later constants are chosen only after A0, as in the source. -/
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Repr3
open WP WP.HigherOrder
open WP.V5.Task2.HigherOrder.Repr2

/-- The source local comparison and pole cancellation use the same A0 witness.
The first integral uses the actual fixed-Kc model; the second uses its actual
K=0 leading model. Both are identified by the exact real-trace predicate. -/
theorem poisson_poles_with_joint_local_cutoff (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Kc : ℕ, ∃ C₀ C H : ℝ,
      0 < C₀ ∧ 0 < C ∧ 1 < H ∧
      (∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          C₀*Real.log (complexity g p:ℝ) ≤ min (complexity g p:ℝ) (k:ℝ) →
          let h : ℝ := complexity g p
          let T := Real.sqrt (A₀*Real.log h)
          T^2 = A₀*Real.log h ∧
          ∃ F : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k Kc x (16*T) F ∧
            ‖((Real.sqrt (h*euler Psi x)*cuspMass P g p k x:ℝ):ℂ)-
              (2*Real.pi:ℂ)⁻¹*(∫ t : ℝ in Icc (-T) T, F (Complex.I*(t:ℂ)))‖ ≤ C/h^2) ∧
      (∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          let h : ℝ := complexity g p
          let M := min h (k:ℝ)
          let T := Real.sqrt (A₀*Real.log h)
          T^2 = A₀*Real.log h ∧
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
      (∀ j : ℕ, 1 ≤ j → ∃ Cj η : ℝ, 0 < Cj ∧ 0 < η ∧ η < xCritical ∧
        ∀ x ∈ Ioo (xCritical-η) xCritical,
          |WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x| ≤ Cj ∧
          |uncorrectedPoissonQuotient p j x| ≤ Cj) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∃ Cj : ℝ, 0 < Cj ∧
        (∀ x ∈ Ioo (0:ℝ) xCritical,
          |uncorrectedPoissonQuotient p j x| ≤ Cj*(1+Real.rpow (Psi x) (1-(j:ℝ)))) ∧
        (∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
          1 ≤ (complexity g p:ℝ)*Psi x →
            |uncorrectedPoissonQuotient p j x/(complexity g p:ℝ)^j| ≤
              Cj/(complexity g p:ℝ))) ∧
      (∀ g k : ℕ, Stable g p →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
          1/(min (complexity g p:ℝ) (k:ℝ))^4 ≤ 1/(complexity g p:ℝ)) := by
  exact WP.HigherOrder.V5.poisson_poles_with_joint_local_cutoff_proved P p hp

end WP.V5.Task2.HigherOrder.Repr3
