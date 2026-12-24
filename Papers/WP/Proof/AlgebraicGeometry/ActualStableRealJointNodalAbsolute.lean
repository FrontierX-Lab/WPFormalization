import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNodalRealization
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements

/-! The nodal and measured-period route to the absolute expansion on the physical cusp measure.
Assumptions involve only the local metric, sewing and period conditions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Analysis.DifferentialPolynomials WP.HigherOrder WP.V5.Task2.HigherOrder

theorem NodalComparison.absolute_on_measured_cusps (H : NodalComparison) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c * (2 * (g : ℝ) - 1) → ∀ n : ℕ,
        |measuredCusp g n / leadingVolume g n -
          ∑ j ∈ Finset.range (K + 1),
            absoluteCoefficient topologicalPsiTheory j g n / (2 * (g : ℝ) - 1) ^ j| ≤
            C * B ^ (K + 1) * ((K + 1).factorial : ℝ) / (2 * (g : ℝ) - 1) ^ (K + 1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient topologicalPsiTheory j g n| ≤ C * B ^ j * (j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |measuredCusp g n / leadingVolume g n - 1| ≤ C' / (g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |measuredCusp g n / leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c' * (2 * (g : ℝ) - 1)⌋₊ + 1),
              absoluteCoefficient topologicalPsiTheory j g n / (2 * (g : ℝ) - 1) ^ j| ≤
                C' * Real.exp (-a * (g : ℝ))) := by
  obtain ⟨_,G,_,_,_,hc,_⟩ := H.common
  have h := WP.V5.Task2.HigherOrder.absolute_expansion topologicalPsiTheory G
  rw [hc] at h
  exact h


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
