import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
import Papers.WP.Proof.Volumes.LocalComparisonModel

/-! Uncorrected Gaussian coefficients and their actual Poisson formal quotient
are kept separate from the marked extraction coefficients. The local model in
the integral is produced with its exact real trace, not assumed as an interface. -/
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Repr2
open WP WP.HigherOrder

def uncorrectedGaussianSeries (p : ℕ) (x : ℝ) : Series :=
  PowerSeries.mk (fun j => WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x)

def poissonDensitySeries (x : ℝ) : Series :=
  PowerSeries.mk (fun j => PowerSeries.coeff j poissonStirlingSeries/(Psi x)^j)

/-- The source R_j uses no marked L_{p,s} in its numerator. -/
def uncorrectedPoissonQuotient (p j : ℕ) (x : ℝ) : ℝ :=
  PowerSeries.coeff j (uncorrectedGaussianSeries p x*(poissonDensitySeries x)⁻¹)

end WP.V5.Task2.HigherOrder.Repr2
