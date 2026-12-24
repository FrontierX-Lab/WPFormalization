import Papers.WP.Proof.Statements.V5.HigherOrder.Repr.StrictStratificationStatements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual


/-! Polynomial strata on the realized intersection theory. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open Set
open scoped BigOperators

namespace WP.V5.Task2.HigherOrder.Repr

open WP WP.HigherOrder

theorem joint_strict_joint_stratification :
    ∀ (p K : ℕ) (_hp : 1 ≤ p),
    ∃ N : ℕ,
    ∃ F : (Fin p → Option (Fin (strictBoundaryThreshold K))) → JointStratumPolynomial p K N,
    ∃ Q : Fin p → (Fin p → Option (Fin (strictBoundaryThreshold K))) →
      JointStratumPolynomial p K N,
    ∃ c g : MvPolynomial (KernelFiniteData.Index K N) ℝ,
      (∀ σ, (F σ).totalDegree ≤ 2*K ∧ UsesOnlyFreeCoordinates σ (F σ)) ∧
      (1 ≤ K → ∀ i σ,
        (Q i σ).totalDegree ≤ 2*K-1 ∧ UsesOnlyFreeCoordinates σ (Q i σ)) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin p → ℕ,
        profileCoefficient jointTheory Y (List.ofFn d) K =
          MvPolynomial.eval₂ (MvPolynomial.eval (KernelFiniteData.value K N Y))
            (fun i => (d i:ℝ)) (F (strictThresholdPattern (strictBoundaryThreshold K) d))) ∧
      (1 ≤ K → ∀ Y ∈ Icc (0:ℝ) y₀, ∀ i : Fin p, ∀ d : Fin p → ℕ,
        stratifiedAdjacentSource jointTheory Y K i d =
          MvPolynomial.eval₂ (MvPolynomial.eval (KernelFiniteData.value K N Y))
            (fun i => (d i:ℝ)) (Q i (strictThresholdPattern (strictBoundaryThreshold K) d))) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀,
        cuspCoefficient jointTheory Y p K = MvPolynomial.eval (KernelFiniteData.value K N Y) c ∧
        genusCoefficient jointTheory Y p K = MvPolynomial.eval (KernelFiniteData.value K N Y) g) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin p → ℕ,
        |profileCoefficient jointTheory Y (List.ofFn d) K| ≤ C*((∑ i, (d i:ℝ))+1)^(2*K)) :=
  strict_joint_stratification jointTheory

end WP.V5.Task2.HigherOrder.Repr
