import Mathlib
noncomputable section
namespace WP.Task2.CoefficientsWindows
/-- The real atom mass of an actual probability mass function. -/
def atomMass (p : PMF ℕ) (j : ℕ) : ℝ := (p j).toReal

/-- The first moment; finite second moment is required wherever it is used. -/
def lawMean (p : PMF ℕ) : ℝ := ∑' j : ℕ, atomMass p j * j

/-- The centered second moment of the same law. -/
def lawVariance (p : PMF ℕ) : ℝ :=
  ∑' j : ℕ, atomMass p j * ((j : ℝ) - lawMean p)^2

/-- The actual characteristic function of the law on the integer lattice. -/
def lawCharacteristic (p : PMF ℕ) (θ : ℝ) : ℂ :=
  ∑' j : ℕ, (atomMass p j : ℂ) * Complex.exp (Complex.I * θ * j)

end WP.Task2.CoefficientsWindows
