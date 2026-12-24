import Papers.WP.Proof.HigherOrder.V5StrictStratificationDefinitions
import Papers.WP.Proof.HigherOrder.V5StrictJointStratification
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.FiniteDataEnvironment
import Papers.WP.Proof.HigherOrder.Triangular

/-! Literal v5 threshold strata and a joint certificate for the actual profile,
adjacent source coefficient, cusp coefficient and genus coefficient. Existence
is a paper theorem, not a field or a hypothesis of the coefficient definitions. -/
noncomputable section
open Set
open scoped BigOperators
namespace WP.V5.Task2.HigherOrder.Repr
open WP WP.HigherOrder

/-- The complete strict-threshold statement, with a joint adjacent certificate.
The data bound N and every literal polynomial are chosen before Y and degrees.
All dependence is on existing finite kernel data, so this assertion cannot be
satisfied merely by inserting the desired coefficient as a new data variable. -/
theorem strict_joint_stratification (P : PsiTheory) (p K : ℕ) (hp : 1 ≤ p) :
    ∃ N : ℕ,
    ∃ F : (Fin p → Option (Fin (strictBoundaryThreshold K))) → JointStratumPolynomial p K N,
    ∃ Q : Fin p → (Fin p → Option (Fin (strictBoundaryThreshold K))) →
      JointStratumPolynomial p K N,
    ∃ c g : MvPolynomial (KernelFiniteData.Index K N) ℝ,
      (∀ σ, (F σ).totalDegree ≤ 2*K ∧ UsesOnlyFreeCoordinates σ (F σ)) ∧
      (1 ≤ K → ∀ i σ,
        (Q i σ).totalDegree ≤ 2*K-1 ∧ UsesOnlyFreeCoordinates σ (Q i σ)) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin p → ℕ,
        profileCoefficient P Y (List.ofFn d) K =
          MvPolynomial.eval₂ (MvPolynomial.eval (KernelFiniteData.value K N Y))
            (fun i => (d i:ℝ)) (F (strictThresholdPattern (strictBoundaryThreshold K) d))) ∧
      (1 ≤ K → ∀ Y ∈ Icc (0:ℝ) y₀, ∀ i : Fin p, ∀ d : Fin p → ℕ,
        stratifiedAdjacentSource P Y K i d =
          MvPolynomial.eval₂ (MvPolynomial.eval (KernelFiniteData.value K N Y))
            (fun i => (d i:ℝ)) (Q i (strictThresholdPattern (strictBoundaryThreshold K) d))) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀,
        cuspCoefficient P Y p K = MvPolynomial.eval (KernelFiniteData.value K N Y) c ∧
        genusCoefficient P Y p K = MvPolynomial.eval (KernelFiniteData.value K N Y) g) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin p → ℕ,
        |profileCoefficient P Y (List.ofFn d) K| ≤ C*((∑ i, (d i:ℝ))+1)^(2*K)) := by
  exact WP.HigherOrder.V5.StrictFiniteData.strict_joint_stratification_proved P p K hp

end WP.V5.Task2.HigherOrder.Repr
