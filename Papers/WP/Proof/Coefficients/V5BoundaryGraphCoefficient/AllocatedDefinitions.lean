import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.BoundaryGraph
open WP.External WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- A finite collection of literal genus assignments. It may impose the fixed
planar/stable vertex classes of a particular source gluing graph. -/
def allocatedCuspNumerator (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ)
    (A : Finset (Fin b → ℕ)) (z : ℂ) : ℂ :=
  ∑ a ∈ A, exteriorProduct P p a z

def allocatedBoundarySeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (A : Finset (Fin b → ℕ)) : PowerSeries ℝ :=
  ∑ a ∈ A, ∏ i, boundarySeries P G (a i) (p i) (L i)

def allocatedBoundaryValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b : ℕ} (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (A : Finset (Fin b → ℕ)) (x : ℝ) : ℝ :=
  ∑' j : ℕ, PowerSeries.coeff j (allocatedBoundarySeries P G p L A) * x^j

end WP.V5.Stage1.BoundaryGraph
