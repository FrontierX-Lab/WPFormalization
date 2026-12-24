import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.FiniteDataEnvironment
import Papers.WP.Proof.HigherOrder.Triangular

/-! Literal v5 threshold strata and a joint certificate for the actual profile,
adjacent source coefficient, cusp coefficient and genus coefficient. Existence
is a paper theorem, not a field or a hypothesis of the coefficient definitions. -/
noncomputable section
open Set
open scoped BigOperators
namespace WP.V5.Task2.HigherOrder.Repr
open WP WP.HigherOrder

/-- The source threshold recurrence b0=0, b(K+1)=2*bK+2*(K+1)+4. -/
abbrev strictBoundaryThreshold : ℕ → ℕ := KernelFiniteData.boundaryCutoff

/-- Values strictly below b are fixed. The remaining coordinates are free. -/
def strictThresholdPattern {p : ℕ} (b : ℕ) (d : Fin p → ℕ) : Fin p → Option (Fin b) :=
  fun i => if h : d i < b then some ⟨d i,h⟩ else none

/-- The displayed positive coefficient [t^K](A+N+S), as opposed to its negative
adjacent profile increment. It uses the actual already constructed lower jet. -/
def stratifiedAdjacentSource (P : PsiTheory) (Y : ℝ) (K : ℕ)
    {p : ℕ} (i : Fin p) (d : Fin p → ℕ) : ℝ :=
  -adjacentCoefficient P Y (hierarchyJet P Y (K-1)) K i.val (List.ofFn d)

/-- Degree variables have coefficients in one finite ring of genuine kernel data.
There are no variables for arbitrary profiles, current scalar conclusions or
future stages. Existing theta identities eliminate bounded amplitudes into
this primitive finite ring. -/
abbrev JointStratumPolynomial (p K N : ℕ) :=
  MvPolynomial (Fin p) (MvPolynomial (KernelFiniteData.Index K N) ℝ)

/-- A polynomial on a stratum uses only its free degree variables. -/
def UsesOnlyFreeCoordinates {p b : ℕ} {R : Type*} [CommSemiring R]
    (σ : Fin p → Option (Fin b)) (F : MvPolynomial (Fin p) R) : Prop :=
  ∀ i : Fin p, σ i ≠ none → i ∉ F.vars

end WP.V5.Task2.HigherOrder.Repr
