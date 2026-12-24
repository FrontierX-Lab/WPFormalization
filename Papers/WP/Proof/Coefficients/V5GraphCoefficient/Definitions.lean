import Papers.WP.Proof.Statements.ConvolutionDefinitions

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- Literal exterior marked-free-energy product, including planar p=1,2. -/
def exteriorProduct (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ) (z : ℂ) : ℂ :=
  ∏ i, iteratedDeriv (p i) (Phi P (a i)) z

/-- The original quotients, multiplied over the same exterior vertices. -/
def exteriorResidual (P : PsiTheory) {b : ℕ} (p a : Fin b → ℕ) (z : ℂ) : ℂ :=
  ∏ i, convolutionR P (a i) (p i) z

def exteriorComplexity {b : ℕ} (p a : Fin b → ℕ) : ℕ :=
  ∑ i, complexity (a i) (p i)

/-- Euler allocations for a fixed connected gluing graph: d is its fixed
nonnegative genus deficit. Unstable cusp terms are omitted by Phi itself. -/
def genusAllocations (b g d : ℕ) : Finset (Fin b → Fin (g + 1)) :=
  Finset.univ.filter (fun a => ∑ i, (a i).val = g - d)

/-- The actual finite genus sum, not a supplied analytic function. -/
def graphNumerator (P : PsiTheory) {b : ℕ} (p : Fin b → ℕ) (g d : ℕ) (z : ℂ) : ℂ :=
  ∑ a ∈ genusAllocations b g d, exteriorProduct P p (fun i => (a i).val) z

end WP.V5.Stage1.GraphCoefficient
