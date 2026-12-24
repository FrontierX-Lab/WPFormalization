import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedFibreLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Compare the two remaining inputs with the measured expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open WP.HigherOrder WP.V5.Task2.HigherOrder

theorem full_iff_samples :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      Law paired ∧ ∀ g : ℕ, 2 ≤ g →
        ClosedFibre.pointedTotal g = (2 * (g : ℝ) - 2) * ClosedFibre.closedTotal g := by
  rw [full_iff]
  exact and_congr_right fun h => ClosedFibre.pairing_iff (positive_iff_recursion.mpr h)

theorem measured_expansion (h : Law paired) (z : ClosedPairing) :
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
                C' * Real.exp (-a * (g : ℝ))) :=
  (positive_iff_recursion.mpr h).expansion cusps z

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
