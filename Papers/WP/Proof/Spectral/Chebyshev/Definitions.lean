import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set MeasureTheory Polynomial
open scoped Topology

/-- The C^m supremum seminorm on the actual compact interval [0,a]. -/
def compactDerivativeNorm (a : ℝ) (m : ℕ) (ξ : ℝ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ j : ℕ, j ≤ m ∧ ∃ x ∈ Icc 0 a, v = |iteratedDeriv j ξ x|}

/-- Shifted cosine coefficients, with the half factor at index zero retained. -/
def shiftedChebyshevCoefficient (a : ℝ) (ξ : ℝ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 1 / Real.pi else 2 / Real.pi) *
    ∫ θ in (0 : ℝ)..Real.pi,
      ξ (a * (1 + Real.cos θ) / 2) * Real.cos ((j : ℝ) * θ)

/-- Degree at most Q-1 truncation on [0,a], using the actual Chebyshev polynomials. -/
def shiftedChebyshevTruncation (a : ℝ) (ξ : ℝ → ℝ) (Q : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range Q,
    Polynomial.C (shiftedChebyshevCoefficient a ξ j) *
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).comp
        (Polynomial.C (2 / a) * Polynomial.X - Polynomial.C 1)

end WP.V5.Task2.CriticalMoving
