import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Definitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- Actual same-G marked boundary coefficient with the source unstable-zero
convention. This is essential for planar p=1,2 before adding cusps. -/
def boundaryCoefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) (j : ℕ) : ℝ :=
  if Stable g (p + j) then
    wpVolume G g (p + j) (extendBoundaryLengths (p + j) L) /
      ((2*Real.pi^2)^(dimension g (p + j)) * (j.factorial : ℝ))
  else 0

def boundarySeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (boundaryCoefficient P G g p L)

def boundaryBudget {p : ℕ} (L : Fin p → ℝ) : ℝ :=
  Real.exp ((∑ i, L i)/2)

/-- Literal numerical Taylor series for comparison, not a supplied sequence. -/
def cuspSeries (P : PsiTheory) (g p : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (realCoeff (iteratedDeriv p (Phi P g)))

def boundaryGraphSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g d : ℕ) : PowerSeries ℝ :=
  ∑ a ∈ genusAllocations b g d, ∏ i, boundarySeries P G (a i).val (p i) (L i)

/-- Evaluate the very same formal graph series; summability is proved separately. -/
def boundaryGraphValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (g d : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, PowerSeries.coeff j (boundaryGraphSeries P G p L g d) * x^j

def graphBoundaryBudget {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) : ℝ :=
  ∏ i, boundaryBudget (L i)

end WP.V5.Stage1.BoundaryGraph
