import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentResiduePairing
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentModulePositiveDifference

/-! The actual Laurent residue criterion reads membership of genuine
Laurent-linear functionals in both dual coordinate lattices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {R M : Type} [CommRing R] [AddCommGroup M]
  [Module R M] [Module (LaurentPolynomial R) M]
  (ℓ : M →ₗ[LaurentPolynomial R] LaurentPolynomial R)

private theorem stable_pow (P : Submodule R M) (a : LaurentPolynomial R)
    (h : ∀ x ∈ P, a • x ∈ P) (n : ℕ) {x : M} (hx : x ∈ P) : a ^ n • x ∈ P := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_smul]; exact h _ ih

omit [Module R M] in
private theorem pairing_eq (x : M) (i : ℤ) :
    (ℓ ((T i : LaurentPolynomial R) • x)).coeff (-1) = actualLaurentResiduePairing (ℓ x) (T i) := by
  change (ℓ ((T i : LaurentPolynomial R) • x)).coeff (-1) = (ℓ x * T i).coeff (-1)
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Annihilating the actual positive polynomial lattice by the residue is
equivalent to taking it into nonnegative degrees in the original (dt) frame. -/
theorem actualLaurentLinearDual_positiveLattice
    (P : Submodule R M) (stable : ∀ x ∈ P, (T 1 : LaurentPolynomial R) • x ∈ P) :
    (∀ x ∈ P, (ℓ x).coeff (-1) = 0) ↔ ∀ x ∈ P, ∀ k < 0, (ℓ x).coeff k = 0 := by
  constructor
  · intro h x hx
    apply (actualLaurentResiduePairing_annihilator_nonnegative (ℓ x)).mp
    intro n
    have hn := stable_pow P (T 1) stable n hx
    rw [T_pow, mul_one] at hn
    rw [← pairing_eq]
    exact h _ hn
  · intro h x hx
    exact h x hx (-1) (by omega)

/-- Annihilating the actual inverse polynomial lattice by the residue is
equivalent to taking it into degrees at most minus two in the (dt) frame. -/
theorem actualLaurentLinearDual_negativeLattice
    (P : Submodule R M) (stable : ∀ x ∈ P, (T (-1) : LaurentPolynomial R) • x ∈ P) :
    (∀ x ∈ P, (ℓ x).coeff (-1) = 0) ↔ ∀ x ∈ P, ∀ k ≥ -1, (ℓ x).coeff k = 0 := by
  constructor
  · intro h x hx
    apply (actualLaurentResiduePairing_annihilator_nonpositive (ℓ x)).mp
    intro n
    have hn := stable_pow P (T (-1)) stable n hx
    rw [T_pow, mul_neg_one] at hn
    rw [← pairing_eq]
    exact h _ hn
  · intro h x hx
    exact h x hx (-1) le_rfl

end WP.AlgebraicGeometry.ProjectiveH1
