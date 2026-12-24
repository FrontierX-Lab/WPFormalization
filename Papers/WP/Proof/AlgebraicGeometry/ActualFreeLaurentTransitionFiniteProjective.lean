import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentFiniteProjectiveCechModel
import Mathlib.Algebra.Polynomial.Laurent

/-! Free Laurent coordinate transition equivalences supply the two actual
bounded windows and hence the finite projective Čech terms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finsupp LaurentPolynomial

namespace WP.AlgebraicGeometry

variable {R J : Type} [CommRing R]

private abbrev L := J × ℤ →₀ R
private abbrev G := J →₀ LaurentPolynomial R

/-- Ground-linear coefficient extraction from the actual free Laurent module. -/
def actualFreeLaurentCoefficients : G (R := R) (J := J) ≃ₗ[R] L (R := R) (J := J) :=
  (Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv R)).trans
    (Finsupp.curryLinearEquiv R).symm

private theorem coeff_apply (a : J) (m : ℤ) (v : G (R := R) (J := J)) :
    actualFreeLaurentCoefficients v (a, m) = (v a).coeff m := rfl

private theorem coeff_single (a : J) (m : ℤ) :
    (actualFreeLaurentCoefficients (R := R) (J := J)).symm (single (a, m) 1) =
      single a (T m : LaurentPolynomial R) := by
  apply (actualFreeLaurentCoefficients (R := R) (J := J)).injective
  rw [LinearEquiv.apply_symm_apply]
  classical
  ext ⟨b, k⟩
  rw [coeff_apply]
  by_cases h : a = b
  · subst b
    simp [Finsupp.single_apply, LaurentPolynomial.T_apply]
  · simp [h]

variable (g : G (R := R) (J := J) ≃ₗ[LaurentPolynomial R] G (R := R) (J := J))

/-- The original Laurent-linear transition, expressed coefficient by coefficient
without changing its base-ring action. -/
def actualFreeLaurentTransitionInCoefficients :
    L (R := R) (J := J) ≃ₗ[R] L (R := R) (J := J) :=
  actualFreeLaurentCoefficients.symm.trans
    ((g.restrictScalars R).trans actualFreeLaurentCoefficients)

/-- Read a Laurent-linear endomorphism in the actual ground free
coefficient module, with the same signed Laurent exponents. -/
def actualFreeLaurentEndomorphismInCoefficients
    (g : G (R := R) (J := J) →ₗ[LaurentPolynomial R] G (R := R) (J := J)) :
    L (R := R) (J := J) →ₗ[R] L (R := R) (J := J) :=
  actualFreeLaurentCoefficients.toLinearMap.comp
    ((g.restrictScalars R).comp actualFreeLaurentCoefficients.symm.toLinearMap)

private theorem endomorphism_read
    (q : G (R := R) (J := J) →ₗ[LaurentPolynomial R] G (R := R) (J := J))
    (a b : J) (m k : ℤ) :
    actualFreeLaurentEndomorphismInCoefficients q (single (a, m) 1) (b, k) =
      ((q (single a (T m))) b).coeff k := by
  change actualFreeLaurentCoefficients
    (q (actualFreeLaurentCoefficients.symm (single (a, m) 1))) (b, k) = _
  rw [coeff_apply, coeff_single]

/-- The actual coefficient endomorphism commutes with Laurent exponent
translation because the original endomorphism is Laurent-linear. -/
theorem actualFreeLaurentEndomorphismInCoefficients_shift
    (q : G (R := R) (J := J) →ₗ[LaurentPolynomial R] G (R := R) (J := J))
    (a b : J) (m k : ℤ) :
    actualFreeLaurentEndomorphismInCoefficients q (single (a, m) 1) (b, k) =
      actualFreeLaurentEndomorphismInCoefficients q (single (a, 0) 1) (b, k - m) := by
  rw [endomorphism_read, endomorphism_read, T_zero]
  have h : single a (T m : LaurentPolynomial R) =
      (T m : LaurentPolynomial R) • (single a (1 : LaurentPolynomial R)) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul]
  change ((T m : LaurentPolynomial R) * (q (single a 1)) b).coeff k =
    ((q (single a 1)) b).coeff (k - m)
  rw [show k = m + (k - m) by omega, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  congr 2
  omega

/-- Actual free Laurent transitions and their inverses satisfy the coefficient
shift law from their Laurent linearity. -/
theorem actualFreeLaurentTransition_shifts :
    ActualLaurentTransitionShifts (actualFreeLaurentTransitionInCoefficients g) :=
  ⟨actualFreeLaurentEndomorphismInCoefficients_shift g.toLinearMap,
    actualFreeLaurentEndomorphismInCoefficients_shift g.symm.toLinearMap⟩

private abbrev U (J : Type) : Set (J × ℤ) := {i | 0 ≤ i.2}
private abbrev V (J : Type) : Set (J × ℤ) := {i | i.2 ≤ 0}
private abbrev S (D : Set (J × ℤ)) := Finsupp.supported R R D

/-- The original free Laurent overlap transition produces a genuine
two-term finite projective model before changing scalars. -/
theorem actualFreeLaurentTwoOpenDifference_finiteProjectiveModel [Finite J] :
    ∃ (N : Set (J × ℤ)) (A' : Submodule R (S (R := R) (U J) × S (R := R) (V J)))
      (B' : Submodule R (L (R := R) (J := J))),
      Module.Finite R A' ∧ Module.Projective R A' ∧ Module.Finite R B' ∧ Module.Projective R B' ∧
      ∃ (d : A' →ₗ[R] B')
        (e₀ : (S (R := R) (U J) × S (R := R) (V J)) ≃ₗ[R]
          (S (R := R) (U J) × S (R := R) N) × A')
        (e₁ : L (R := R) (J := J) ≃ₗ[R] (S (R := R) (U J) × S (R := R) N) × B'), ∀ s,
          e₁ (actualTwoOpenSupportedDifference (U J) (V J)
            (actualFreeLaurentTransitionInCoefficients g) s) = (LinearMap.id.prodMap d) (e₀ s) :=
  actualLaurentTwoOpenDifference_finiteProjectiveModel _ (actualFreeLaurentTransition_shifts g)

end WP.AlgebraicGeometry
