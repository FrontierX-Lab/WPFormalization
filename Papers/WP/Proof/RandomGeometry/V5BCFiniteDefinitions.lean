import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteObjects
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCoefficientRoot
import Papers.WP.Proof.RandomGeometry.V5BrownianAnalyticDefinitions
import Mathlib.Data.Tree.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Minimal actual BC finite objects for Task2. Branch coordinates are actual
Lebesgue angle cells, and fixed-size/critical measures are explicit weighted sums.
No tree model parameter, unspecified label function, or new coupling field is used.
The normalization theorems are temporary Task2 admissions, not Stage1 proofs.
-/
noncomputable section
namespace WP.V5.Brownian.BC
open MeasureTheory Set
open scoped ENNReal

/- EXACT_FINITE_OBJECTS_BLOCK_MOVED -/
/-- Incoming type is part of the event; the admissibility and normalization are
claims about these literal measures, not assumptions packaged into their definition. -/
theorem coefficient_finite_positive (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi)
    (N : ℕ) (hN : 0 < N) :
    0 < treeCoefficient N θ ∧ treeCoefficient N θ < ∞ := by
  exact CriticalNormalization.actual_coefficient_finite_positive θ hθ N hN

theorem critical_series_identification (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi) :
    treeSeries xiCrit θ = ENNReal.ofReal (Fcrit θ) := by
  exact CriticalNormalization.actual_critical_series_identification θ hθ

theorem finite_and_critical_probability (θ : ℝ) (hθ : θ ∈ Ico 0 Real.pi)
    (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (fixedSizeTreeMeasure θ N) ∧
      IsProbabilityMeasure (fixedSizeMarkedTreeMeasure θ N) ∧
      IsProbabilityMeasure (criticalTreeMeasure θ) := by
  exact CriticalNormalization.actual_finite_and_critical_probability θ hθ N hN

/-- The pointwise coefficient asymptotic portion of v5:eq:bp-tree-coefficient.
It does not assume uniform convergence in θ. The uniform size upper bound below
is a separate assertion about the actual ordinary critical law. -/
theorem tree_coefficient_asymptotic_and_uniform_bound :
    (∀ θ ∈ Ico 0 Real.pi,
      Filter.Tendsto (fun N : ℕ =>
        xiCrit ^ N * (treeCoefficient N θ).toReal /
          (H θ * coefficientConstant * (N : ℝ) ^ (-3 / 2 : ℝ)))
        Filter.atTop (nhds 1)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Ico 0 Real.pi, ∀ m : ℕ, 0 < m →
      (criticalTreeMeasure θ).real {t | t.1.numLeaves + 1 = m} ≤
        C * (m : ℝ) ^ (-3 / 2 : ℝ) := by
  exact CoefficientRoot.actual_tree_coefficient_asymptotic_and_uniform_bound

end WP.V5.Brownian.BC
