import Papers.WP.Proof.Geometry.CuspOpeningLocalCompletion

/-! Literal coordinate statements O.4--O.5. They do not identify the coordinate
map with the global reconstructed BMZ surface and do not postulate an H1
extension, a WP probability law, or a support-area comparison. -/
noncomputable section
namespace WP.V5.DenseGeometry
open WP.V5.CuspOpening

/-- Equation O.4 including the continuous zero-height boundary, with one absolute
constant for every d and y in the specified range. -/
theorem wedge_width_statement :
    ∃ C : ℝ, 0 < C ∧ ∀ d y : ℝ, 0 < d → 0 ≤ y → d * y ≤ 1 / 4 →
      wedgeWidth d y = (1 - Real.sqrt (1 - 4 * d ^ 2 * y ^ 2)) / (2 * d) ∧
      d * y ^ 2 ≤ wedgeWidth d y ∧ wedgeWidth d y ≤ 2 * d * y ^ 2 ∧
      |deriv (wedgeWidth d) y| ≤ C * d * y := by
  exact WP.V5.DenseOpeningLocal.wedge_width_statement_proved

/-- Equation O.5, including the changed height, its relative distortion,
and its derivative. Positive y is necessary for the displayed ratio y'/y. -/
theorem wedge_seam_statement :
    ∃ C : ℝ, 0 < C ∧ ∀ d y : ℝ, 0 < d → 0 < y → d * y ≤ 1 / 4 →
      openingMobius d (-((wedgeWidth d y : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        1 + (seamHeight d y : ℂ) * Complex.I ∧
      seamHeight d y = y / (1 - d * wedgeWidth d y) ∧
      1 ≤ seamHeight d y / y ∧ seamHeight d y / y ≤ 1 + C * d ^ 2 * y ^ 2 ∧
      |deriv (seamHeight d) y| ≤ C := by
  exact WP.V5.DenseOpeningLocal.wedge_seam_statement_proved

end WP.V5.DenseGeometry
