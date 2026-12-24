import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Lean.Elab.Tactic.Omega

/-! Laurent monomials for the original two affine charts of a short Weierstrass cubic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- A monomial `x^i y^j` with `0 ≤ i ≤ 2` and `y` inverted. -/
abbrev CechLaurentIndex := Fin 3 × ℤ

/-- The finite chart has polynomial coefficients in `y`. -/
def affineCechWeights : Set CechLaurentIndex := {p | 0 ≤ p.2}

/-- The marked chart has monomials `(x/y)^i (1/y)^n` for `n ≥ 0`. -/
def markedCechWeights : Set CechLaurentIndex := {p | p.2 ≤ -((p.1.val : ℕ) : ℤ)}

/-- The Laurent monomial omitted from the two charts is `x²/y`. -/
theorem affine_marked_weights_union :
    affineCechWeights ∪ markedCechWeights = {((2 : Fin 3), (-1 : ℤ))}ᶜ := by
  ext p
  rcases p with ⟨i, n⟩
  fin_cases i <;> simp [affineCechWeights, markedCechWeights] <;> omega

/-- The only common monomial in the two charts is the unit. -/
theorem affine_marked_weights_inter :
    affineCechWeights ∩ markedCechWeights = {((0 : Fin 3), (0 : ℤ))} := by
  ext p
  rcases p with ⟨i, n⟩
  fin_cases i <;> simp [affineCechWeights, markedCechWeights] <;> omega

variable (R : Type*) [CommRing R]

abbrev CechLaurentCoefficients := CechLaurentIndex →₀ R
abbrev affineCechSubmodule := Finsupp.supported R R affineCechWeights
abbrev markedCechSubmodule := Finsupp.supported R R markedCechWeights

/-- The coefficient of the one Laurent monomial missing from both affine charts. -/
def missingCechCoefficient : CechLaurentCoefficients R →ₗ[R] R := Finsupp.lapply (2, -1)

theorem missingCechCoefficient_ker :
    (missingCechCoefficient R).ker = affineCechSubmodule R ⊔ markedCechSubmodule R := by
  rw [← Finsupp.supported_union, affine_marked_weights_union]
  ext p
  rw [LinearMap.mem_ker, Finsupp.mem_supported']
  change p (2, -1) = 0 ↔ ∀ a ∉ {((2 : Fin 3), (-1 : ℤ))}ᶜ, p a = 0
  simp

theorem affine_marked_cechSubmodule_inter : affineCechSubmodule R ⊓ markedCechSubmodule R =
    Finsupp.supported R R {((0 : Fin 3), (0 : ℤ))} := by
  rw [← Finsupp.supported_inter, affine_marked_weights_inter]

private theorem missingCechCoefficient_surjective : Function.Surjective (missingCechCoefficient R) := by
  intro c
  refine ⟨Finsupp.single (2, -1) c, ?_⟩
  exact Finsupp.single_eq_same

/-- The two-chart Laurent quotient is the coefficient line at `x²/y`. -/
def cechLaurentQuotientEquiv :
    (CechLaurentCoefficients R ⧸ (affineCechSubmodule R ⊔ markedCechSubmodule R)) ≃ₗ[R] R := by
  rw [← missingCechCoefficient_ker]
  exact (missingCechCoefficient R).quotKerEquivOfSurjective (missingCechCoefficient_surjective R)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
