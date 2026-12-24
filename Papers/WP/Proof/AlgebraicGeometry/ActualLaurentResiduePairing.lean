import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeProjectiveLineLaurentCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualNativeAdjunctionLaurentResidue
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! The original Laurent residue and the two coordinate annihilators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {R : Type} [CommRing R]

/-- The residue of the product of two Laurent coefficients of forms,
in the ground-linear coordinate of the original differential (dt). -/
def actualLaurentResiduePairing (a : LaurentPolynomial R) : LaurentPolynomial R →ₗ[R] R :=
  (Finsupp.lapply (-1)).comp ((AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
    (LinearMap.mulLeft R a))

/-- The residue pairing reads the coefficient in the complementary degree. -/
theorem actualLaurentResiduePairing_T (a : LaurentPolynomial R) (j : ℤ) :
    actualLaurentResiduePairing a (T j) = a.coeff (-1 - j) := by
  change (a * T j).coeff (-1) = _
  rw [mul_comm, show (-1 : ℤ) = j + (-1 - j) by omega,
    LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  congr 2
  omega

/-- The annihilator of nonnegative Laurent degrees consists precisely
of the original nonnegative Laurent forms in the (dt) frame. -/
theorem actualLaurentResiduePairing_annihilator_nonnegative (a : LaurentPolynomial R) :
    (∀ n : ℕ, actualLaurentResiduePairing a (T (n : ℤ)) = 0) ↔
      ∀ k < 0, a.coeff k = 0 := by
  constructor
  · intro h k hk
    let n : ℕ := (-1 - k).toNat
    have hn : (n : ℤ) = -1 - k := Int.toNat_of_nonneg (by omega)
    have he := h n
    rwa [actualLaurentResiduePairing_T, hn, show (-1 : ℤ) - (-1 - k) = k by omega] at he
  · intro h n
    rw [actualLaurentResiduePairing_T]
    exact h _ (by omega)

/-- On the inverse chart the residue annihilator has degrees at most
minus two, including the exact shift of the original reciprocal (dt) frame. -/
theorem actualLaurentResiduePairing_annihilator_nonpositive (a : LaurentPolynomial R) :
    (∀ n : ℕ, actualLaurentResiduePairing a (T (-(n : ℤ))) = 0) ↔
      ∀ k ≥ -1, a.coeff k = 0 := by
  constructor
  · intro h k hk
    let n : ℕ := (k + 1).toNat
    have hn : (n : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
    have he := h n
    rwa [actualLaurentResiduePairing_T, hn, show (-1 : ℤ) - -(k + 1) = k by omega] at he
  · intro h n
    rw [actualLaurentResiduePairing_T]
    exact h _ (by omega)

/-- The Laurent residue pairing separates all genuine Laurent coefficients. -/
theorem actualLaurentResiduePairing_injective :
    Function.Injective (actualLaurentResiduePairing (R := R)) := by
  intro a b h
  ext k
  have he := DFunLike.congr_fun h (T (-1 - k))
  rwa [actualLaurentResiduePairing_T, actualLaurentResiduePairing_T,
    show (-1 : ℤ) - (-1 - k) = k by omega] at he


open KaehlerDifferential WP.Geometry.RelativeP1 WP.Geometry.ConicNativeExt

/-- The differential of the actual inverse projective coordinate is expressed
in the original Laurent (dt) frame with reciprocal exponent minus two. -/
theorem actualLaurentReciprocalDifferential :
    D R (LaurentPolynomial R) (T (-1)) =
      -(T (-2) : LaurentPolynomial R) • D R (LaurentPolynomial R) (T 1) := by
  have h : (T (-1) : LaurentPolynomial R) * T 1 = 1 := by rw [← T_add]; rfl
  have h' := (D R (LaurentPolynomial R)).leibniz_of_mul_eq_one h
  rwa [T_pow] at h'

/-- The true relative-line overlap sends the two polynomial differential
generators to (dt) and (-t^{-2}dt), over the actual coefficient ring. -/
theorem actualRelativeLineLaurentDifferentialCoefficient (b : Bool) :
    laurentDifferentialCoordinate R
      (D R (LaurentPolynomial R) (overlapRingMap R b Polynomial.X)) =
      if b then 1 else -(T (-2) : LaurentPolynomial R) := by
  rw [overlapRingMap_X]
  cases b
  · change laurentDifferentialCoordinate R (D R (LaurentPolynomial R) (T (-1))) = _
    rw [actualLaurentReciprocalDifferential, map_smul, laurentDifferentialCoordinate_D_X,
      smul_eq_mul, mul_one]
    rfl
  · exact laurentDifferentialCoordinate_D_X R

end WP.AlgebraicGeometry.ProjectiveH1
