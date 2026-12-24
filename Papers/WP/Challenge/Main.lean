import Mathlib
import Papers.WP.Proof.External.WeilPeterssonGeometry
import Papers.WP.Proof.HigherOrder.Extraction
import Papers.WP.Proof.Statements.Volumes

/-! The independent challenge for v5 Theorem 1.1, using the same published
quantities and the same explicit geometric realization as the G1 statement. -/

namespace Papers.WP.Challenge

open _root_.WP (PsiTheory leadingVolume)
open _root_.WP.External (WeilPeterssonGeometry cuspVolume)
open _root_.WP.HigherOrder (absoluteCoefficient)

/-- Uniform absolute expansion, factorial bounds, and the two error estimates. -/
def absoluteExpansion (P : PsiTheory) (G : WeilPeterssonGeometry P) : Prop :=
  ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
    (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c * (2 * (g : ℝ) - 1) → ∀ n : ℕ,
      |cuspVolume G g n / leadingVolume g n -
        ∑ j ∈ Finset.range (K + 1), absoluteCoefficient P j g n / (2 * (g : ℝ) - 1) ^ j| ≤
          C * B ^ (K + 1) * ((K + 1).factorial : ℝ) / (2 * (g : ℝ) - 1) ^ (K + 1)) ∧
    (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
      |absoluteCoefficient P j g n| ≤ C * B ^ j * (j.factorial : ℝ)) ∧
    (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
      |cuspVolume G g n / leadingVolume g n - 1| ≤ C' / (g : ℝ)) ∧
    (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
      ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |cuspVolume G g n / leadingVolume g n -
          ∑ j ∈ Finset.range (⌊c' * (2 * (g : ℝ) - 1)⌋₊ + 1),
            absoluteCoefficient P j g n / (2 * (g : ℝ) - 1) ^ j| ≤
              C' * Real.exp (-a * (g : ℝ)))

end Papers.WP.Challenge
